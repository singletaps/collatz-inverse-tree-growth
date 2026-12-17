module

public import Ternary.Rectangle

/-!
# Counting the input pairs that need few corrections

The multiplicity of a final rectangle is capped by a uniform estimate
for the two row and column codes. The threshold in the cap is independent
of the label maps selected at earlier nodes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Discount

open Finset

variable {X Y I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

private theorem cancel_powers {M S W : ℝ} (hM : 0 < M) (hS : 0 < S) (r b : ℕ)
    (h : M^r * S^(b+1) ≤ (2*(M^2)^(b+1))^r *
      (1 * (2^r*S^b/((M^2)^r)^b) * W)) :
    S ≤ (4*M)^r * W := by
  have hm := pow_pos hM r
  have hs := pow_pos hS b
  apply le_of_mul_le_mul_left _ (mul_pos hm hs)
  rw [mul_assoc,← pow_succ]
  apply h.trans_eq
  rw [mul_pow, one_mul, ← pow_mul, mul_comm (b+1) r, pow_mul, pow_succ]
  have hc : 0 < ((M^2)^r)^b := by positivity
  rw [mul_assoc (2^r : ℝ), ← mul_assoc (((M^2)^r)^b * (M^2)^r),
    mul_comm (((M^2)^r)^b), mul_assoc ((M^2)^r), mul_div_cancel₀ _ hc.ne']
  rw [mul_pow 4 M, show (4 : ℝ) = 2*2 by norm_num,mul_pow,
    ← pow_mul M, mul_comm 2 r,pow_mul]
  ring

/-- The terminal estimate uses the same fee for every excess correction.
The cardinalities may vanish, and the zero-size case is included. -/
theorem affordable {leaf : ℕ → Finset X → Finset Y → Prop}
    {r E b : ℕ} (hr : 0 < r) {P : Finset X} {Q : Finset Y} (hS : 0 < area P Q)
    (tree : Tree I leaf r 0 P Q) (good : Finset (X × Y)) [DecidableEq X] [DecidableEq Y]
    (hb : ((b+1 : ℕ) : ℝ) = 2 * (((8 * Fintype.card I : ℕ) : ℝ)^E)^2)
    (cap : ∀ k U V, leaf k U V →
      area U V^b ≤ 2^r * area P Q^b / (((Fintype.card I : ℝ)^2)^r)^b)
    (safe : ∀ k U V, leaf k U V → E*k ≤ r → ∀ x ∈ U, ∀ y ∈ V, (x,y) ∈ good) :
    area P Q ≤ 2 * (4 * (Fintype.card I : ℝ))^r * good.card := by
  let M : ℝ := Fintype.card I
  let R := (8 * M)^E
  let D := 2^r * area P Q^b / ((M^2)^r)^b
  let F := fun (x : X) (y : Y) => (if (x,y) ∈ good then (1:ℝ) else 0) + ((8*M)^r)⁻¹
  have hm : 1 ≤ M := by
    unfold M
    exact_mod_cast (show 1 ≤ Fintype.card I from Fintype.card_pos)
  have hm' : 0 < M := by linarith
  have h8 : 1 ≤ 8*M := by linarith
  have hR : 1 ≤ R := one_le_pow₀ h8
  have hb' : ((b+1 : ℕ) : ℝ) = 2 * R^2 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hb
  have hend (k U V) (hl : leaf k U V) : area U V ^ (b+1) ≤ R^k * D * mass F U V := by
    have hh (x) (hx : x ∈ U) (y) (hy : y ∈ V) : 1 ≤ R^k * F x y := by
      by_cases h : E*k ≤ r
      · have hp : 1 ≤ F x y := by
          unfold F
          simp only [safe k U V hl h x hx y hy, ↓reduceIte]
          exact le_add_of_nonneg_right (by positivity)
        exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) hp
      · have ht : (8*M)^r ≤ R^k := by
          unfold R
          rw [← pow_mul]
          exact pow_le_pow_right₀ h8 (by omega)
        have hf : ((8*M)^r)⁻¹ ≤ F x y := le_add_of_nonneg_left (by split <;> simp)
        exact (mul_inv_cancel₀ (show (8*M)^r ≠ 0 by positivity)).symm.le.trans
          (mul_le_mul ht hf (by positivity) ((by positivity : 0 ≤ (8*M)^r).trans ht))
    have harea : area U V ≤ R^k * mass F U V := by
      unfold mass
      simp only [mul_sum]
      have he := sum_le_sum (s := U) (fun x hx => sum_le_sum (s := V) (hh x hx))
      simpa [area] using he
    rw [pow_succ,mul_comm (R^k),mul_assoc]
    exact mul_le_mul (cap k U V hl) harea (by unfold area; positivity)
      (by unfold D; positivity)
  have hi := iterate hR hb' hend tree
  rw [pow_zero] at hi
  have hc : area P Q ≤ (4*M)^r * mass F P Q := cancel_powers hm' hS r b hi
  have hf : mass F P Q ≤ good.card + area P Q * ((8*M)^r)⁻¹ := by
    rw [mass,← sum_product P Q (fun z => F z.1 z.2)]
    simp only [F, Prod.mk.eta, sum_add_distrib, sum_boole,sum_const,card_product,nsmul_eq_mul,
      Nat.cast_mul,area]
    apply add_le_add_left
    exact Nat.cast_le.mpr (card_le_card (by intro z hz; exact (mem_filter.mp hz).2))
  have he : (4*M)^r * 2 ≤ (8*M)^r := by
    rw [show 8*M = 4*M*2 by ring,mul_pow (4*M) 2]
    exact mul_le_mul_of_nonneg_left (by simpa using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)) (by positivity)
  have hh : (4*M)^r * (area P Q * ((8*M)^r)⁻¹) ≤ area P Q / 2 := by
    rw [← mul_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left he hS.le]
  change area P Q ≤ 2 * (4*M)^r * good.card
  have hf' := hc.trans (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [mul_add] at hf'
  linarith only [hf',hh]

end Ternary.Discount
