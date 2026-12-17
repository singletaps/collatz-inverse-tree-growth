module

public import Ternary.Loss

/-!
# A discounted count for a pair of finite partitions

The term with matching labels is free. A mismatch pays the factor `1/R`.
Taking a sufficiently high power makes this true for arbitrary marginals,
without any independence or regularity assumption on the labels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Discount

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Cost for unequal digits. -/
def miss (i j : I) : ℕ := if i = j then 0 else 1

omit [DecidableEq I] in
private theorem above_tangent {u : I → ℝ} (hu : ∀ i, 0 ≤ u i) (a : ℕ) :
    (Fintype.card I : ℝ) + a * (∑ i, u i - (Fintype.card I : ℝ)) ≤ ∑ i, u i ^ a := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    one_add_mul_sub_le_pow (show -1 ≤ u i by linarith [hu i]) a)
  simpa only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one] using h

private theorem normalized {u v : I → ℝ} {R : ℝ} (hR : 1 ≤ R) {a : ℕ}
    (ha : (a : ℝ) = 2 * R^2) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hU : ∑ i, u i = (Fintype.card I : ℝ)) (hV : ∑ i, v i = (Fintype.card I : ℝ)) :
    (Fintype.card I : ℝ) ≤ 2 * ∑ i, ∑ j, (R⁻¹) ^ miss i j * (u i * v j)^a := by
  let M : ℝ := Fintype.card I
  let b : ℝ := 1 / (2*R)
  let f := fun i j => (R⁻¹) ^ miss i j * (u i * v j)^a
  have hr : 0 < R := by linarith
  have hm : 0 ≤ M := by unfold M; positivity
  have hf (i j) : 0 ≤ f i j := by
    have := hu i
    have := hv j
    unfold f
    positivity
  have h₁ : M ≤ ∑ i, u i ^ a := by
    have h := above_tangent hu a
    rwa [hU,sub_self,mul_zero,add_zero] at h
  have h₂ : M ≤ ∑ j, v j ^ a := by
    have h := above_tangent hv a
    rwa [hV,sub_self,mul_zero,add_zero] at h
  have hbig {x : ℝ} (hx : 1 + b < x) : R ≤ x ^ a := by
    have hb : 0 < b := by unfold b; positivity
    have he : (a : ℝ) * b = R := by rw [ha]; unfold b; field_simp
    have hh := one_add_mul_sub_le_pow (show -1 ≤ x by linarith) a
    linarith [mul_le_mul_of_nonneg_left (show b ≤ x-1 by linarith) (Nat.cast_nonneg a : 0 ≤ (a : ℝ))]
  have hall : R⁻¹ * ((∑ i, u i ^ a) * ∑ j, v j ^ a) ≤ ∑ i, ∑ j, f i j := by
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (hu _) (hv _)) _)
    unfold miss
    split
    · rw [pow_zero]
      exact inv_le_one_of_one_le₀ hR
    · exact (pow_one _).symm.le
  have large (h : R*M ≤ (∑ i, u i ^ a) * ∑ j, v j ^ a) : M ≤ 2 * ∑ i, ∑ j, f i j := by
    have hh := (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hr.le)).trans hall
    rw [inv_mul_cancel_left₀ hr.ne'] at hh
    linarith
  change M ≤ 2 * ∑ i, ∑ j, f i j
  by_cases h : ∀ i, u i ≤ 1+b
  case neg =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hh := (hbig (not_le.mp hi)).trans (single_le_sum
      (f := fun i => u i ^ a) (fun i _ => pow_nonneg (hu i) _) (mem_univ i))
    exact large (mul_le_mul hh h₂ hm (hr.le.trans hh))
  by_cases k : ∀ i, v i ≤ 1+b
  case neg =>
    obtain ⟨i,hi⟩ := not_forall.mp k
    have hh := (hbig (not_le.mp hi)).trans (single_le_sum
      (f := fun i => v i ^ a) (fun i _ => pow_nonneg (hv i) _) (mem_univ i))
    exact large (by rw [mul_comm R]; exact mul_le_mul h₁ hh hr.le (hm.trans h₁))
  have hclose : M - b^2 * M ≤ ∑ i, u i * v i := by
    have hl : ∑ i, ((1+b) * u i + (1+b) * v i - (1+b)^2) ≤ ∑ i, u i * v i := by
      refine sum_le_sum fun i _ => ?_
      linarith only [mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (k i))]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hU, hV,
      sum_const, card_univ, nsmul_eq_mul] at hl
    unfold M
    linarith only [hl]
  have hdiag : ∑ i, (u i * v i)^a ≤ ∑ i, ∑ j, f i j := by
    apply sum_le_sum
    intro i _
    have hh := single_le_sum (f := f i) (fun j _ => hf i j) (mem_univ i)
    exact le_trans (by simp [f,miss]) hh
  have he : (a : ℝ) * b^2 = 1/2 := by rw [ha]; unfold b; field_simp
  have ht := (above_tangent (fun i => mul_nonneg (hu i) (hv i)) a).trans hdiag
  change M + (a : ℝ) * ((∑ i, u i * v i) - M) ≤ _ at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hclose (Nat.cast_nonneg a : 0 ≤ (a : ℝ)),
    congrArg (fun z => z * M) he]


/-- One step of the power estimate, for unnormalized row and column sizes. -/
theorem one_step {p q : I → ℝ} {R P Q : ℝ} (hR : 1 ≤ R) {a : ℕ}
    (ha : (a : ℝ) = 2 * R^2) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hp' : ∑ i, p i = P) (hq' : ∑ i, q i = Q) (hP : 0 < P) (hQ : 0 < Q) :
    (Fintype.card I : ℝ) * (P * Q)^a ≤
      2 * ((Fintype.card I : ℝ)^2)^a *
        ∑ i, ∑ j, (R⁻¹) ^ miss i j * (p i * q j)^a := by
  let M : ℝ := Fintype.card I
  let u := fun i => M * p i / P
  let v := fun i => M * q i / Q
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hu (i) : 0 ≤ u i := div_nonneg (mul_nonneg hm (hp i)) hP.le
  have hv (i) : 0 ≤ v i := div_nonneg (mul_nonneg hm (hq i)) hQ.le
  have hU : ∑ i, u i = M := by
    unfold u
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,hp']
    rw [mul_assoc,mul_inv_cancel₀ hP.ne',mul_one]
  have hV : ∑ i, v i = M := by
    unfold v
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,hq']
    rw [mul_assoc,mul_inv_cancel₀ hQ.ne',mul_one]
  have h := normalized hR ha hu hv hU hV
  apply (mul_le_mul_of_nonneg_right h (pow_nonneg (mul_pos hP hQ).le _)).trans_eq
  rw [mul_assoc, mul_assoc 2 ((_ ^ 2 : ℝ)^a)]
  congr 1
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc, ← mul_pow]
  have hstep : u i * v j * (P * Q) = M^2 * (p i * q j) := by
    unfold u v
    field_simp
  rw [hstep,mul_pow,mul_left_comm]

end Ternary.Discount
