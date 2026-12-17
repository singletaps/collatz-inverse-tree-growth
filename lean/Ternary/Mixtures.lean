module

public import Ternary.Tower
public import Mathlib.Analysis.MeanInequalities

/-!
# Mixtures, refinements, and the power cost of recombining groups
-/

@[expose] public section

noncomputable section

namespace Ternary
open Finset Real

variable {ι α : Type*} [Fintype ι] [Fintype α] {q : ℝ}

/-- Any mixture of permutations has power sum at most the original one.
The alphabet of permutations is finite even when the source of randomness
is countably supported. -/
theorem mixture_of_permutations {a : α → ℝ} (ha : Law a) (hq : 1 < q)
    {w : ι → ℝ} (hw : Law w) (e : ι → Equiv.Perm α) :
    moment q (fun x => ∑ i, w i * a (e i x)) ≤ moment q a := by
  have ht (x : α) : (∑ i, w i * a (e i x)) ^ q ≤ ∑ i, w i * a (e i x) ^ q := by
    exact (convexOn_rpow hq.le).map_sum_le (t := univ) (w := w)
      (p := fun i => a (e i x)) (fun i _ => hw.nonneg i) hw.total (fun _ _ => ha.nonneg _)
  refine (sum_le_sum (s := univ) (fun x _ => ht x)).trans_eq ?_
  rw [sum_comm]
  have he (i : ι) : ∑ x, w i * a (e i x) ^ q = w i * moment q a := by
    rw [← mul_sum]
    exact congrArg (w i * ·) (Equiv.sum_comp (e i) (fun x => a x ^ q))
  simp only [he, ← sum_mul, hw.total, one_mul]

/-- Merging atoms increases their q-power sum. -/
theorem moment_le_mass {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hq : 1 < q) :
    moment q w ≤ (∑ i, w i)^q := by
  let S := ∑ i, w i
  have he (x : ℝ) (hx : 0 ≤ x) : x^q = x ^ (q-1) * x := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), mul_zero]
    rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
  have ht (i : ι) : w i ^ q ≤ S ^ (q-1) * w i := by
    rw [he (w i) (hw i)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (hw i)
      (single_le_sum (fun j _ => hw j) (mem_univ i)) (sub_nonneg.mpr hq.le)) (hw i)
  refine (sum_le_sum (s := univ) (fun i _ => ht i)).trans_eq ?_
  rw [← mul_sum]
  exact (he S (sum_nonneg fun i _ => hw i)).symm

theorem moment_push_ge [DecidableEq α] {w : ι → ℝ} (hw : Law w)
    (hq : 1 < q) (f : ι → α) : moment q w ≤ moment q (push f w) := by
  have hpt (x : α) : moment q (fun i => if f i = x then w i else 0) ≤ push f w x ^ q := by
    apply moment_le_mass _ hq
    intro i
    split
    · exact hw.nonneg _
    · exact le_rfl
  refine le_trans ?_ (sum_le_sum (s := univ) (fun x _ => hpt x))
  unfold moment
  rw [sum_comm (f := fun x i => (if f i = x then w i else 0)^q)]
  have he (P : Prop) [Decidable P] (x : ℝ) :
      (if P then x else 0)^q = if P then x^q else 0 := by
    split <;> simp [Real.zero_rpow (by linarith : q ≠ 0)]
  simp [he]

/-- Recombining r unnormalized rows costs at most r^(q-1). -/
theorem moment_recombine {w : ι → ℝ} {P : ι → α → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hP : ∀ i, Law (P i)) (hq : 1 < q) :
    moment q (fun x => ∑ i, w i * P i x) ≤
      (Fintype.card ι : ℝ) ^ (q-1) * ∑ i, w i ^ q * moment q (P i) := by
  have hpt (x : α) : (∑ i, w i * P i x)^q ≤
      (Fintype.card ι : ℝ) ^ (q-1) * ∑ i, w i ^ q * P i x ^ q := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow univ (fun i => w i * P i x) hq.le
    simpa only [abs_of_nonneg (mul_nonneg (hw _) ((hP _).nonneg _)), card_univ,
      Real.mul_rpow (hw _) ((hP _).nonneg _)] using h
  refine (sum_le_sum (s := univ) (fun x _ => hpt x)).trans_eq ?_
  rw [← mul_sum, sum_comm]
  simp only [moment, ← mul_sum]

namespace ModBlock

variable {p : ℕ} [Fact p.Prime] {ν : Family p}

/-- A finite permutation mixture for each positive prefix suffices for (8). -/
theorem tower_of_mixtures (hq : 1 < q) (hlaw : ∀ n, Law (ν n))
    (hc : ∀ {k m : ℕ}, k ≤ m → push (low k) (ν m) = ν k)
    (hmix : ∀ k D : ℕ, ∀ s : ZMod (p^k), 0 < ν k s →
      ∃ w : Equiv.Perm (ZMod (p^D)) → ℝ, Law w ∧
      cond (ν (k+D)) (low k) (block k D) s = fun x => ∑ e, w e * ν D (e x)) :
    Tower ν q := by
  refine ⟨hlaw, hc, ?_⟩
  intro k D s hs
  obtain ⟨w,hw,he⟩ := hmix k D s hs
  rw [he]
  exact mixture_of_permutations (hlaw D) hq hw id

end ModBlock

end Ternary
