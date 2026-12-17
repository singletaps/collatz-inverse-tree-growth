module

public import Ternary.Rigidity

/-!
# Finite bounds used in the flattening argument

We measure entropy in nats. Averages may include null strata whose conditional
laws need not be specified. No independence of the individual strata is used.
-/

@[expose] public section

noncomputable section

namespace Ternary
open Finset Real

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

theorem ent_nonneg (ha : Law a) : 0 ≤ ent a := by
  exact neg_nonneg.mpr (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (ha.nonneg i)
      (Real.log_nonpos (ha.nonneg i) (ha.le_one i)))

theorem ent_le_card (ha : Law a) : ent a ≤ log (Fintype.card ι) := by
  obtain ⟨i, _⟩ := ha.exists_pos
  let _ : Nonempty ι := ⟨i⟩
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let u := fun _ : ι => (Fintype.card ι : ℝ)⁻¹
  have hu : Law u := by
    refine ⟨fun _ => (inv_pos.mpr hc).le, ?_⟩
    simp only [u, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h := (kl_bounds ha hu (fun _ _ => inv_pos.mpr hc)).1
  simp only [kl, u, log_inv, sub_neg_eq_add, mul_add, sum_add_distrib, ← sum_mul,
    ha.total, one_mul] at h
  unfold ent
  linarith

/-- A bound on the largest reference atom gives a lower bound on cross entropy. -/
theorem cross_ent_lower (ha : Law a) (hs : Dominated a b) {t : ℝ}
    (hb : ∀ i, b i ≤ exp (-t)) : t ≤ ent a + kl a b := by
  have hs' : ∑ i, a i * log (b i) ≤ ∑ i, a i * (-t) := by
    apply sum_le_sum
    intro i _
    rcases (ha.nonneg i).eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hs i h)).mpr (hb i)) h.le
  rw [← sum_mul, ha.total, one_mul] at hs'
  simp only [ent, kl, mul_sub, sum_sub_distrib]
  linarith

section
variable {G : Type*} [Fintype G] [AddCommGroup G] {a b : G → ℝ} {q t : ℝ}

/-- A nonasymptotic form of (10), with an arbitrary bound on the largest atom
of b. Here ent Q - ent (left Q) is H(Y | X). -/
theorem gibbs_estimates (ha : Law a) (hb : Law b) (hq : 1 < q)
    (ht : ∀ y, b y ≤ exp (-t)) :
    let Q := gibbs q a b
    let L := log (moment q a / moment q (convolve a b))
    mi Q + mi (shear Q) ≤ L + L / (q-1) ∧
    kl (left Q) (tilt q a) + kl (right Q) b ≤ L ∧
    t - L ≤ ent Q - ent (left Q) := by
  let Q := gibbs q a b
  let L := log (moment q a / moment q (convolve a b))
  have hQ : Law Q := gibbs_law ha hb hq
  obtain ⟨hl, hr⟩ := gibbs_support ha hb hq
  have hx : 0 ≤ kl (left Q) (tilt q a) := (kl_bounds hQ.left (ha.tilt q) hl).1
  have hy : 0 ≤ kl (right Q) b := (kl_bounds hQ.right hb hr).1
  have he : L = kl (left Q) (tilt q a) + q * kl (right Q) b +
      mi Q + (q-1) * mi (shear Q) := gibbs_identity ha hb hq
  have hm := mi_nonneg hQ
  have ht' := mul_nonneg (sub_pos.mpr hq).le (mi_nonneg hQ.shear)
  have hy' := mul_nonneg (sub_pos.mpr hq).le hy
  have hu : mi Q ≤ L := by linarith only [he, hx, hy, ht', hy']
  have hv : mi (shear Q) ≤ L / (q-1) := by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    linarith only [he, hx, hy, hm, hy']
  refine ⟨add_le_add hu hv, ?_, ?_⟩
  · change kl (left Q) (tilt q a) + kl (right Q) b ≤ L
    linarith only [he, hm, ht', hy']
  · change t - L ≤ ent Q - ent (left Q)
    linarith only [he, hx, ht', hy', mi_ent hQ, cross_ent_lower hQ.right hr ht]

end

section
variable {p D : ℕ} [Fact p.Prime] {ω ξ : ℝ}

/-- Indicator that the X marginal is within the designated entropy window. -/
def fullEntropy (p D : ℕ) [Fact p.Prime] (ξ : ℝ) (Q : ZMod (p^D) × ZMod (p^D) → ℝ) : ℝ :=
  if (1-ξ) * D * log p ≤ ent (left Q) then 1 else 0

/-- Finite form of the passage from the averaged information estimates to
(12). The sampling law w can encode both the block and its pair of pasts. -/
theorem many_full_blocks (hD : 0 < D) (hω : 0 < ω) (hξ : 0 < ξ) :
    ∃ k : ℝ, 0 < k ∧ ∀ (ι : Type*) [Fintype ι] (w : ι → ℝ) (Q : ι → ZMod (p^D) × ZMod (p^D) → ℝ),
      Law w → (∀ i, 0 < w i → Law (Q i)) →
      (3*ω/4) * log p ≤ ∑ i, w i * ent (push (lowDigit hD) (right (Q i))) →
      (∑ i, w i * (mi (Q i) + mi (shear (Q i)))) ≤ (ω/4)*k →
      ω/4 ≤ ∑ i, w i * fullEntropy p D ξ (Q i) := by
  obtain ⟨k, hk, hr⟩ := block_rigidity (p := p) hD (show 0 < ω/4 by linarith) hξ
  refine ⟨k, hk, ?_⟩
  intro ι _ w Q hw hQ he ht
  let e := fun i => ent (push (lowDigit hD) (right (Q i)))
  let t := fun i => mi (Q i) + mi (shear (Q i))
  let g := fun i => fullEntropy p D ξ (Q i)
  have hp := log_prime_pos p
  have hpt (i : ι) (hi : 0 < w i) :
      k * e i ≤ (ω/4*k + k*g i + t i) * log p := by
    have h := hQ i hi
    have hsmall : e i ≤ log p := by
      simpa only [ZMod.card] using ent_le_card (h.right.push (lowDigit hD))
    have ht0 : 0 ≤ t i := add_nonneg (mi_nonneg h) (mi_nonneg h.shear)
    have hg0 : 0 ≤ g i := by unfold g fullEntropy; split <;> simp
    have hg := mul_nonneg hk.le hg0
    have ho : 0 ≤ ω/4*k := mul_nonneg (by linarith) hk.le
    by_cases h1 : ω/4 * log p ≤ e i
    · apply (mul_le_mul_of_nonneg_left hsmall hk.le).trans
      apply mul_le_mul_of_nonneg_right _ hp.le
      by_cases h2 : t i ≤ k
      · have h3 : g i = 1 := by simp [g, fullEntropy, hr _ h h1 h2]
        rw [h3]
        linarith only [ho, ht0]
      · linarith only [ho, hg, h2]
    · have hlt := mul_le_mul_of_nonneg_left (le_of_not_ge h1) hk.le
      linarith only [hlt, mul_nonneg ht0 hp.le, mul_nonneg hg hp.le]
  have hsum : k * (∑ i, w i * e i) ≤
      ((∑ i, w i) * (ω/4*k) + k * (∑ i, w i * g i) + ∑ i, w i * t i) * log p := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    rcases (hw.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    linarith only [mul_le_mul_of_nonneg_left (hpt i hi) hi.le]
  rw [hw.total] at hsum
  change 3*ω/4 * log p ≤ ∑ i, w i * e i at he
  change ∑ i, w i * t i ≤ ω/4 * k at ht
  have hlow := mul_le_mul_of_nonneg_left he hk.le
  have hhigh := mul_le_mul_of_nonneg_right ht hp.le
  change ω/4 ≤ ∑ i, w i * g i
  apply le_of_mul_le_mul_right _ (mul_pos hk hp)
  linarith only [hlow, hhigh, hsum]

end

section
variable {p D : ℕ} [Fact p.Prime] {ω ξ q σ Δ : ℝ}

/-- The two inequalities in (13) give a gain on the high entropy strata.
The bound applies to variable reference laws, and includes null strata. -/
theorem averaged_score_bound (hω : 0 < ω) (hq : 1 < q) (hΔ : 0 < Δ)
    (hgap : σ + Δ/2 ≤ (q-1)*(1-ξ))
    {w : ι → ℝ} {Q : ι → ZMod (p^D) × ZMod (p^D) → ℝ}
    {A : ι → ZMod (p^D) → ℝ} (hw : Law w)
    (hQ : ∀ i, 0 < w i → Law (Q i)) (hA : ∀ i, 0 < w i → Law (A i))
    (hs : ∀ i, 0 < w i → Dominated (left (Q i)) (A i))
    (hcost : ∀ i, 0 < w i → log (moment q (A i)) ≤ -(σ - ω*Δ/64)*D*log p)
    (hfull : ω/4 ≤ ∑ i, w i * fullEntropy p D ξ (Q i)) :
    (∑ i, w i * (ent (left (Q i)) + q * (∑ x, left (Q i) x * log (A i x)))) ≤
      -(σ + 7*ω*Δ/64)*D*log p := by
  let S := fun i => ent (left (Q i)) + q * (∑ x, left (Q i) x * log (A i x))
  let g := fun i => fullEntropy p D ξ (Q i)
  let L := D * log p
  have hL : 0 ≤ L := mul_nonneg (Nat.cast_nonneg D) (log_prime_pos p).le
  have hpt (i : ι) (hi : 0 < w i) :
      S i ≤ -(σ - ω*Δ/64)*L - g i * (Δ/2 * L) := by
    have h1 := (score_le (hA i hi) (hQ i hi).left (hs i hi) q).trans (hcost i hi)
    have h2 := score_le_ent (hA i hi) (hQ i hi).left (hs i hi) (by linarith : 0 ≤ q)
    unfold g fullEntropy S L
    split
    next h =>
      have he := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq.le)
      have hg := mul_le_mul_of_nonneg_right hgap hL
      have hu := mul_nonneg (mul_pos hω hΔ).le hL
      unfold L at hg hu
      linarith only [he, hg, hu, h2]
    next => linarith only [h1]
  have hsum : ∑ i, w i * S i ≤
      (∑ i, w i) * (-(σ - ω*Δ/64)*L) - (∑ i, w i * g i) * (Δ/2 * L) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rcases (hw.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    linarith only [mul_le_mul_of_nonneg_left (hpt i hi) hi.le]
  rw [hw.total] at hsum
  apply hsum.trans
  change ω/4 ≤ ∑ i, w i * g i at hfull
  have he := mul_le_mul_of_nonneg_right hfull
    (mul_nonneg (half_pos hΔ).le hL)
  unfold L at *
  linarith only [he]

end

end Ternary
