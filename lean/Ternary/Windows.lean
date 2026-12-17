module

public import Ternary.Prefix

/-!
# Sliding windows

A linear estimate combines the two score bounds and the rigidity lemma.
It avoids selecting a partition offset. We sum over all starting positions
and use exact finite differences to bound the overlap.
-/

@[expose] public section

noncomputable section

namespace Ternary.ModBlock
open Finset Real

variable {p D m : ℕ} [Fact p.Prime] {q β δ d t : ℝ}

/-- At low information cost, the first digit of the noise forces a gain d
in the normalized exponent over the baseline β. -/
structure Control (p D : ℕ) [Fact p.Prime] (q β δ d t : ℝ) : Prop where
  length : 0 < D
  order : 1 < q
  threshold : 0 < δ
  gain : 0 < d
  penalty : 0 < t
  rigidity : ∀ J : ZMod (p^D) × ZMod (p^D) → ℝ, Law J →
    δ * log p ≤ ent (push (lowDigit length) (right J)) →
    t * (mi J + mi (shear J)) ≤ log p →
    (β+d) * D * log p ≤ (q-1) * ent (left J)

/-- A single penalty constant works simultaneously at every depth. -/
theorem exists_control (hD : 0 < D) (hq : 1 < q) (hδ : 0 < δ) (hd : 0 < d)
    (hgap : β + d < q-1) : ∃ t : ℝ, Control p D q β δ d t := by
  let ξ := 1 - (β+d)/(q-1)
  have hξ : 0 < ξ := sub_pos.mpr ((div_lt_one (sub_pos.mpr hq)).mpr hgap)
  obtain ⟨k, hk, hr⟩ := block_rigidity (p := p) hD hδ hξ
  have hp := log_prime_pos p
  refine ⟨log p / k, hD, hq, hδ, hd, div_pos hp hk, ?_⟩
  intro J hJ he hi
  have hi' : mi J + mi (shear J) ≤ k := by
    apply le_of_mul_le_mul_left _ (div_pos hp hk)
    rw [div_mul_cancel₀ _ hk.ne']
    exact hi
  have h := mul_le_mul_of_nonneg_left (hr J hJ he hi') (sub_nonneg.mpr hq.le)
  have hx : (q-1)*(1-ξ) = β+d := by
    unfold ξ
    rw [sub_sub_cancel, mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  rwa [← mul_assoc, ← mul_assoc, hx] at h

/-- The finite local hypothesis. Only windows contained in depth m and
prefixes of positive reference mass are constrained. -/
def Regular (a : ZMod (p^m) → ℝ) (D : ℕ) (q β : ℝ) : Prop :=
  ∀ k : ℕ, k+D ≤ m → ∀ s : ZMod (p^k), 0 < push (low k) a s →
    log (moment q (cond a (low k) (block k D) s)) ≤ -β * D * log p

theorem Control.point (C : Control p D q β δ d t)
    {J : ZMod (p^D) × ZMod (p^D) → ℝ} {A : ZMod (p^D) → ℝ}
    (hJ : Law J) (hA : Law A) (hs : Dominated (left J) A)
    (hcost : log (moment q A) ≤ -β * D * log p) :
    ent (left J) + q * (∑ x, left J x * log (A x)) ≤
      -(β-δ*d) * D * log p - d * D * ent (push (lowDigit C.length) (right J))
        + d * D * t * (mi J + mi (shear J)) := by
  let e := ent (push (lowDigit C.length) (right J))
  let I := mi J + mi (shear J)
  let S := ent (left J) + q * (∑ x, left J x * log (A x))
  have hp := log_prime_pos p
  have h1 : S ≤ -β * D * log p := (score_le hA hJ.left hs q).trans hcost
  have h2 : S ≤ -(q-1) * ent (left J) :=
    score_le_ent hA hJ.left hs (zero_lt_one.trans C.order).le
  have hu : e ≤ log p := by
    simpa only [ZMod.card] using ent_le_card (hJ.right.push (lowDigit C.length))
  have hv : 0 ≤ t * I :=
    mul_nonneg C.penalty.le (add_nonneg (mi_nonneg hJ) (mi_nonneg hJ.shear))
  have he := mul_pos C.threshold hp
  have h0 := mul_pos C.gain (Nat.cast_pos.mpr C.length : 0 < (D : ℝ))
  change S ≤ -(β-δ*d) * D * log p - d*D*e + d*D*t*I
  by_cases h : e ≤ δ * log p + t * I
  · linarith only [h1, mul_le_mul_of_nonneg_left h h0.le]
  · have h3 := C.rigidity J hJ (by change _ ≤ e; linarith only [h,hv])
      (by change t * I ≤ _; linarith only [h, hu, he])
    linarith only [h2, h3, mul_le_mul_of_nonneg_left hu h0.le,
      mul_nonneg h0.le hv, mul_pos h0 he]

section
variable {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ} {a : ZMod (p^m) → ℝ}
    (X Y : Ω → ZMod (p^m))

/-- Conditional on the joint past, the reference law only uses the X past. -/
theorem Control.step (C : Control p D q β δ d t) (hQ : Law Q) (ha : Law a)
    (hs : Dominated (push X Q) a) (hc : Regular a D q β) {k : ℕ} (hk : k+D ≤ m) :
    potential X Y Q a q (k+D) - potential X Y Q a q k ≤
      -(β-δ*d)*D*log p - d*D*(prefixH Y X Q (k+1) - prefixH Y X Q k) +
      d*D*t*(info X Y Q (k+D) - info X Y Q k) := by
  let w := push (past k X Y) Q
  let S := score X Y Q a q k D
  let e := firstH X Y C.length Q k
  let I := blockInfo X Y Q k D
  let b := -(β-δ*d)*D*log p
  have hw : Law w := hQ.push _
  have hpt (s : ZMod (p^k) × ZMod (p^k)) (hp : 0 < w s) :
      S s ≤ b - d*D*e s + d*D*t*I s := by
    obtain ⟨hz, hs'⟩ := reference_support X Y hQ ha hs k D hp
    have hJ := hQ.cond (past k X Y) (current k D X Y) hp
    have hA := ha.cond (low k) (block k D) hz
    have hs'' : Dominated (left (cond Q (past k X Y) (current k D X Y) s))
        (cond a (low k) (block k D) s.1) := by
      rw [current, left_cond]
      exact hs'
    have he := C.point hJ hA hs'' (hc k hk _ hz)
    simp only [current, left_cond, right_cond] at he
    exact he
  have hsum : (∑ s, w s * S s) ≤
      (∑ s, w s) * b - d*D*(∑ s, w s * e s) + d*D*t*(∑ s, w s * I s) := by
    rw [sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro s _
    rcases (hw.nonneg s).eq_or_lt with hp | hp
    · simp [← hp]
    linarith only [mul_le_mul_of_nonneg_left (hpt s hp) hp.le]
  rw [hw.total, one_mul] at hsum
  have hd : 0 ≤ d*D := mul_nonneg C.gain.le (Nat.cast_nonneg _)
  apply (potential_step X Y hQ ha hs q k D).trans
  refine hsum.trans (add_le_add (sub_le_sub_left ?_ _) ?_)
  · exact mul_le_mul_of_nonneg_left (firstH_step X Y C.length hQ k) hd
  · exact mul_le_mul_of_nonneg_left (info_step X Y hQ hk) (mul_nonneg hd C.penalty.le)

end

/-- A telescoping identity for overlapping windows. -/
theorem sliding_sum (f : ℕ → ℝ) (n D : ℕ) :
    ∑ i ∈ range n, (f (i+D) - f i) =
      ∑ i ∈ range D, (f (n+i) - f i) := by
  have ha := sum_range_add f n D
  have hb := sum_range_add f D n
  rw [Nat.add_comm D n] at hb
  rw [sum_sub_distrib, sum_sub_distrib]
  have he : ∑ i ∈ range n, f (i+D) = ∑ i ∈ range n, f (D+i) :=
    sum_congr rfl (by intro i _; rw [Nat.add_comm])
  linarith only [ha, hb, he]

/-- All length-D windows together use at most D times a monotone budget. -/
theorem sliding_upper (f : ℕ → ℝ) (n D : ℕ) (h : ∀ k ≤ n+D, 0 ≤ f k ∧ f k ≤ f (n+D)) :
    ∑ i ∈ range n, (f (i+D)-f i) ≤ D * f (n+D) := by
  rw [sliding_sum]
  have hh : (∑ i ∈ range D, (f (n+i)-f i)) ≤ ∑ _i ∈ range D, f (n+D) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact (sub_le_self _ (h i (by omega)).1).trans (h (n+i) (by omega)).2
  simpa only [sum_const, card_range, nsmul_eq_mul] using hh

section
variable {Ω : Type*} [Fintype Ω] {Q : Ω → ℝ} {a : ZMod (p^m) → ℝ}
    (X Y : Ω → ZMod (p^m))

/-- Summing all positions, with the final D noise digits charged at full
entropy. One possible final window is intentionally unused. -/
theorem Control.total (C : Control p D q β δ d t) (hQ : Law Q) (ha : Law a)
    (hs : Dominated (push X Q) a) (hc : Regular a D q β) (hm : D ≤ m) :
    potential X Y Q a q m ≤
      -(β-δ*d)*((m : ℝ) - D)*log p -
      d * (prefixH Y X Q m - D*log p) + d*t*D*info X Y Q m := by
  let n := m-D
  have hn : n+D = m := Nat.sub_add_cancel hm
  let F := potential X Y Q a q
  let H := prefixH Y X Q
  let I := info X Y Q
  let b := -(β-δ*d)*D*log p
  have hh : ∑ i ∈ range n, (F (i+D) - F i) ≤
      ∑ i ∈ range n, (b - d*D*(H (i+1) - H i) + d*D*t*(I (i+D) - I i)) := by
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    exact C.step X Y hQ ha hs hc (by omega)
  have h0 : F 0 = 0 := potential_zero X Y hQ ha q
  have h1 : H 0 = 0 := prefixH_zero Y X hQ
  have hf : Antitone F := potential_antitone X Y hQ ha hs C.order
  have hf' := sliding_upper (fun i => -F i) n D (by
    intro i hi
    constructor
    · exact neg_nonneg.mpr ((hf (Nat.zero_le i)).trans_eq h0)
    · exact neg_le_neg (hf hi))
  have hi := sliding_upper I n D (by
    intro i hi
    exact ⟨info_nonneg X Y hQ _, info_le X Y hQ hi hn.le⟩)
  have he : H m - H n ≤ D*log p := by
    have h := (prefixH_step_rev X Y hQ n D).trans
      (condH_le_card hQ (past n X Y) (block n D ∘ Y))
    rw [hn, ZMod.card, Nat.cast_pow, log_pow] at h
    exact h
  rw [sum_add_distrib, sum_sub_distrib (fun _ => b), sum_const, card_range, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, sum_range_sub, h1, sub_zero] at hh
  rw [hn] at hi hf'
  have hf'' : D * F m ≤ ∑ i ∈ range n, (F (i+D)-F i) := by
    simp only [neg_sub_neg, mul_neg] at hf'
    simp only [sum_sub_distrib] at hf' ⊢
    linarith only [hf']
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr C.length
  have hd := mul_pos C.gain hD
  have ht := mul_le_mul_of_nonneg_left hi (mul_pos hd C.penalty).le
  have hu := mul_le_mul_of_nonneg_left he hd.le
  change F m ≤ -(β-δ*d)*((m : ℝ) - D)*log p - d*(H m - D*log p) + d*t*D*I m
  have hc' : (n : ℝ) = m - (D : ℝ) := Nat.cast_sub hm
  rw [← hc']
  apply le_of_mul_le_mul_left _ hD
  unfold b at hh
  linarith only [hh, hf'', ht, hu]

end

end Ternary.ModBlock
