module

public import Ternary.Transcript
public import Ternary.Estimates

/-!
# The cost of adaptive corrections

A finite-horizon form of (18)--(19). The hypotheses concern only the
one-step coupling and the largest marginal products along realized paths.
All logarithms are natural.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Transcript

open Finset Real

variable {I A S : Type*}

/-- The sum of local observables along the transcript. -/
def accumulated (step : S → A → S) (f : S → A → ℝ) : (n : ℕ) → S → (Fin n → A) → ℝ
  | 0, _, _ => 0
  | n+1, s, w => f s (w 0) + accumulated step f n (step s (w 0)) (Fin.tail w)

variable (step : S → A → S) (g : S → A → ℝ)

theorem path_law [Fintype A] (hg : ∀ s, Law (g s)) (n : ℕ) (s : S) :
    Law (weight step g n s) := by
  refine ⟨nonneg step (fun s => (hg s).nonneg) _ _,?_⟩
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,weight,Fin.cons_zero,Fin.tail_cons,
      ← mul_sum,ih,mul_one]
    exact (hg s).total

theorem accumulated_le [Fintype A] (hg : ∀ s, Law (g s)) (f : S → A → ℝ)
    {e : ℝ} (h : ∀ s, ∑ a, g s a * f s a ≤ e) (n : ℕ) (s : S) :
    ∑ w, weight step g n s w * accumulated step f n s w ≤ n * e := by
  induction n generalizing s with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,weight,accumulated,Fin.cons_zero,Fin.tail_cons]
    calc
      _ = ∑ a, g s a * (f s a + ∑ w, weight step g n (step s a) w *
          accumulated step f n (step s a) w) := by
        apply sum_congr rfl
        intro a _
        simp only [mul_assoc,← mul_sum]
        rw [show (∑ w, weight step g n (step s a) w *
          (f s a + accumulated step f n (step s a) w)) = _ from
          (by simp only [mul_add,sum_add_distrib,← sum_mul,
            (path_law step g hg n (step s a)).total,one_mul] : _ =
            f s a + ∑ w, weight step g n (step s a) w * accumulated step f n (step s a) w)]
      _ ≤ ∑ a, g s a * (f s a + n * e) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (add_le_add_right (ih _) _) ((hg s).nonneg a)
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib,← sum_mul,(hg s).total,one_mul,Nat.cast_succ]
        linarith [h s]

variable [Fintype I] [Nonempty I]

/-- Total variation distance to uniform. -/
def deviation (p : I → ℝ) : ℝ :=
  (∑ x, |p x - (Fintype.card I : ℝ)⁻¹|) / 2

private theorem gap_pos {p : I → ℝ} (hp : Law p) (h : 0 < deviation p) :
    ent p < log (Fintype.card I) := by
  have hc : 0 < (Fintype.card I : ℝ) := by positivity
  let u := fun _ : I => (Fintype.card I : ℝ)⁻¹
  have hu : Law u := ⟨fun _ => (inv_pos.mpr hc).le, by simp [u,hc.ne']⟩
  have hd : Dominated p u := fun _ _ => inv_pos.mpr hc
  obtain ⟨h0,hiff⟩ := kl_bounds hp hu hd
  have h1 : 0 < kl p u := by
    refine lt_of_le_of_ne h0 ?_
    intro he
    rw [hiff.mp he.symm] at h
    simp [deviation,u] at h
  simp only [kl,u,log_inv,mul_sub,sum_sub_distrib,← sum_mul,hp.total,one_mul] at h1
  unfold ent
  linarith

variable (I) in
theorem deviation_control {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : I → ℝ, Law p →
      deviation p ≤ e + D * (log (Fintype.card I) - ent p) := by
  let bad : Set (I → ℝ) := {p | Law p} ∩ {p | e ≤ deviation p}
  have hdev : Continuous (deviation (I := I)) := by
    unfold deviation
    exact (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).abs).div_const _
  have hc : IsCompact bad := (law_compact _).inter_right (isClosed_le continuous_const hdev)
  by_cases hb : bad.Nonempty
  · obtain ⟨p,hp,hmax⟩ := hc.exists_isMaxOn hb continuous_ent.continuousOn
    have hpos := sub_pos.mpr (gap_pos hp.1 (he.trans_le hp.2))
    refine ⟨_, inv_pos.mpr hpos, ?_⟩
    intro q hq
    have h0 := sub_nonneg.mpr (ent_le_card hq)
    by_cases h : e ≤ deviation q
    · have h1 : deviation q ≤ 1 := by
        have h' : ∑ i, |q i - (Fintype.card I : ℝ)⁻¹| ≤
            ∑ i, (q i + (Fintype.card I : ℝ)⁻¹) := by
          refine sum_le_sum fun i _ => ?_
          have hqi := hq.nonneg i
          have hi : 0 ≤ (Fintype.card I : ℝ)⁻¹ := by positivity
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
        simp only [sum_add_distrib, hq.total, sum_const, card_univ,nsmul_eq_mul,mul_inv_cancel₀ hi] at h'
        unfold deviation
        linarith
      have hm : ent q ≤ ent p := hmax (show q ∈ bad from ⟨hq,h⟩)
      have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hm (log (Fintype.card I)))
        (inv_pos.mpr hpos).le
      rw [inv_mul_cancel₀ hpos.ne'] at hh
      linarith
    · exact le_add_of_le_of_nonneg (le_of_not_ge h) (mul_nonneg (inv_pos.mpr hpos).le h0)
  · refine ⟨1,one_pos,fun q hq => ?_⟩
    have h : ¬ e ≤ deviation q := fun h => hb ⟨q,hq,h⟩
    exact le_add_of_le_of_nonneg (le_of_not_ge h)
      (mul_nonneg zero_le_one (sub_nonneg.mpr (ent_le_card hq)))

section Coupling

variable (next : S → I × I → S) (G cost : S → I × I → ℝ)

/-- Log-likelihood relative to two uniform digit laws. -/
def charge (s : S) (a : I × I) : ℝ :=
  2 * log (Fintype.card I) + log (px G s a) + log (py G s a)

omit [Nonempty I] in
theorem mean_charge (hG : ∀ s, Law (G s)) (s : S) :
    ∑ a, G s a * charge G s a =
      2 * log (Fintype.card I) - ent (left (G s)) - ent (right (G s)) := by
  have hx : ∑ a, G s a * log (px G s a) = -ent (left (G s)) := by
    rw [Fintype.sum_prod_type]
    simp only [px, ent, left, neg_neg, ← sum_mul]
  have hy : ∑ a, G s a * log (py G s a) = -ent (right (G s)) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [py, ent, right, neg_neg, ← sum_mul]
  simp only [charge,mul_add,sum_add_distrib]
  rw [hx,hy,← sum_mul,(hG s).total,one_mul]
  ring

omit [Nonempty I] in
theorem accumulated_charge (hG : ∀ s, Law (G s)) (n : ℕ) (s : S) (w : Fin n → I × I)
    (h : 0 < weight next G n s w) :
    accumulated next (charge G) n s w =
      n * (2 * log (Fintype.card I)) +
      log (weight next (px G) n s w) + log (weight next (py G) n s w) := by
  induction n generalizing s with
  | zero => simp [accumulated,weight]
  | succ n ih =>
    have hg := fun s => (hG s).nonneg
    rw [weight] at h
    have h1 := (pos_of_mul_pos_left h (nonneg next hg ..))
    have h2 := (pos_of_mul_pos_right h (hg ..))
    have hx := h1.trans_le (le_first G hg s (w 0))
    have hy := h1.trans_le (le_second G hg s (w 0))
    have hx' := h2.trans_le (monotone next hg (le_first G hg) n _ _)
    have hy' := h2.trans_le (monotone next hg (le_second G hg) n _ _)
    rw [accumulated,ih _ _ h2,weight,weight,log_mul hx.ne' hx'.ne',
      log_mul hy.ne' hy'.ne',charge,Nat.cast_succ]
    ring

omit [Fintype I] [Nonempty I] in
private theorem accumulated_sub (D : ℝ) (f : S → I × I → ℝ)
    (n : ℕ) (s : S) (w : Fin n → I × I) :
    accumulated next (fun s a => cost s a - D * f s a) n s w =
      accumulated next cost n s w - D * accumulated next f n s w := by
  induction n generalizing s with
  | zero => simp [accumulated]
  | succ n ih =>
    rw [accumulated,accumulated,accumulated,ih]
    ring

/-- Finite-horizon version of (18)--(19). Assume the one-step matching
bound and an upper bound on each realized marginal product. If the log of
that bound is `-n log M + o(n)`, the expected number of misses is `o(n)`
by taking `e` arbitrarily small at a fixed alphabet size. -/
theorem correction_bound (hG : ∀ s, Law (G s))
    (hcost : ∀ s, ∑ a, G s a * cost s a ≤ deviation (left (G s)) + deviation (right (G s)))
    {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (s : S) (B : ℝ),
      (∀ w, 0 < weight next G n s w →
        log (weight next (px G) n s w) ≤ B ∧ log (weight next (py G) n s w) ≤ B) →
      ∑ w, weight next G n s w * accumulated next cost n s w ≤
        n * e + 2 * D * (n * log (Fintype.card I) + B) := by
  obtain ⟨D,hD,hdev⟩ := deviation_control I (half_pos he)
  refine ⟨D,hD,?_⟩
  intro n s B hB
  let f := fun s a => cost s a - D * charge G s a
  have hf (s : S) : ∑ a, G s a * f s a ≤ e := by
    simp only [f, mul_sub,sum_sub_distrib,mul_left_comm (G s _) D,← mul_sum]
    rw [mean_charge G hG]
    linarith only [hcost s,hdev _ (hG s).left,hdev _ (hG s).right]
  have ha := accumulated_le next G hG f hf n s
  let K := 2 * D * (n * log (Fintype.card I) + B)
  calc
    _ ≤ ∑ w, (weight next G n s w * accumulated next f n s w +
        weight next G n s w * K) := by
      apply sum_le_sum
      intro w _
      rcases ((path_law next G hG n s).nonneg w).eq_or_lt with h | h
      · simp [← h]
      obtain ⟨hx,hy⟩ := hB w h
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ h.le
      unfold f K
      rw [accumulated_sub, accumulated_charge next G hG _ _ _ h]
      linarith only [mul_le_mul_of_nonneg_left hx hD.le,mul_le_mul_of_nonneg_left hy hD.le]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,(path_law next G hG n s).total,one_mul]
      exact add_le_add_left ha _

end Coupling

end Ternary.Transcript
