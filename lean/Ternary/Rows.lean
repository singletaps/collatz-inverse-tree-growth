module

public import Ternary.Geometric

/-!
# Conditioning and charging a separated row of the prefix law
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Syracuse.Rows

open Finset Real

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] {a : X → ℝ} {q : ℝ}

/-- A genuine law at every index. For an empty event reuse the original
law, since its row will be multiplied by zero. -/
def row (a : X → ℝ) (f : X → Y) (y : Y) (x : X) : ℝ :=
  if 0 < push f a y then (if f x = y then a x else 0) / push f a y else a x

omit [Fintype Y] in
theorem row_law (ha : Law a) (f : X → Y) (y : Y) : Law (row a f y) := by
  by_cases h : 0 < push f a y
  · constructor
    · intro x
      simp only [row,h,ite_true]
      apply div_nonneg _ h.le
      split
      · exact ha.nonneg _
      · exact le_rfl
    · simp only [row, h, ite_true, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ h.ne'
  · have he : row a f y = a := funext (fun _ => by simp [row,h])
    exact he.symm ▸ ha

theorem row_mul (ha : Law a) (f : X → Y) (y : Y) (x : X) :
    push f a y * row a f y x = if f x = y then a x else 0 := by
  rcases ((ha.push f).nonneg y).eq_or_lt with h | h
  · rw [← h, zero_mul]
    split
    next hx =>
      rcases (ha.nonneg x).eq_or_lt with hx0 | hx0
      · exact hx0
      · exact False.elim (((push_pos_iff ha f y).mpr ⟨x,hx,hx0⟩).ne h)
    next => rfl
  · simp only [row,h,ite_true,mul_div_cancel₀ _ h.ne']

omit [Fintype Y] in
theorem row_support (f : X → Y) (y : Y) (h : 0 < push f a y) {x : X}
    (hx : 0 < row a f y x) : f x = y := by
  by_contra hn
  simp [row, h, hn] at hx

private theorem power_split {x : ℝ} (hx : 0 ≤ x) (hq : 1 < q) :
    x ^ q = x * x^(q-1) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
  rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']

/-- An offset map is required to be injective only on the positive
support of its conditional law. -/
theorem moment_injective_support (ha : Law a) (hq : 1 < q) (g : X → Z)
    (hinj : ∀ x x', 0 < a x → 0 < a x' → g x = g x' → x = x') :
    moment q (push g a) = moment q a := by
  have he (x : X) (hx : 0 < a x) : push g a (g x) = a x := by
    unfold push
    rw [sum_eq_single x]
    · simp
    · intro u _ hu
      split
      next h =>
        exact (ha.nonneg u).eq_or_lt.elim Eq.symm
          (fun hp => False.elim (hu (hinj u x hp hx h)))
      next => rfl
    · simp
  have ht : moment q (push g a) =
      ∑ z, push g a z * (push g a z)^(q-1) :=
    sum_congr rfl (fun z _ => power_split ((ha.push g).nonneg z) hq)
  rw [ht, push_sum g a (fun z => (push g a z)^(q-1))]
  apply sum_congr rfl
  intro x _
  rw [power_split (ha.nonneg x) hq]
  rcases (ha.nonneg x).eq_or_lt with h | h
  · simp [← h]
  · rw [he x h]

/-- The charge on a separated row is bounded by its original word moment.
The statement includes null rows. -/
theorem row_charge (ha : Law a) (hq : 1 < q) (f : X → Y) (g : X → Z) (y : Y)
    (hinj : ∀ x x', f x = y → f x' = y → g x = g x' → x = x') :
    (push f a y)^q * moment q (push g (row a f y)) ≤ push f (fun x => a x ^ q) y := by
  rcases ((ha.push f).nonneg y).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
    apply sum_nonneg
    intro x _
    split
    · exact rpow_nonneg (ha.nonneg _) _
    · exact le_rfl
  have hr := row_law ha f y
  have hi (x x' : X) (hx : 0 < row a f y x) (hx' : 0 < row a f y x') :
      g x = g x' → x = x' :=
    hinj x x' (row_support f y h hx) (row_support f y h hx')
  rw [moment_injective_support hr hq g hi, moment, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← Real.mul_rpow h.le (hr.nonneg _), row_mul ha]
  split <;> simp [Real.zero_rpow (by linarith : q ≠ 0)]

section
variable {G : Type*} [Fintype G] [CommRing G] {b : G → ℝ}
    (u : X → Gˣ) (r : X → G)

/-- The high-digit law after mixing affine images of a fresh suffix. -/
def mix (a : X → ℝ) (b : G → ℝ) (z : G) : ℝ :=
  ∑ x, a x * b ((u x).val * (z-r x))

theorem mix_law (ha : Law a) (hb : Law b) : Law (mix u r a b) where
  nonneg _ := sum_nonneg fun x _ => mul_nonneg (ha.nonneg x) (hb.nonneg _)
  total := by
    unfold mix
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans ha.total
    intro x _
    rw [← mul_sum]
    have he : ∑ z, b ((u x).val * (z-r x)) = 1 := by
      simp only [sub_eq_add_neg]
      exact (Equiv.sum_comp ((Equiv.addRight (-r x)).trans (Units.mulLeft (u x))) b).trans
        hb.total
    rw [he, mul_one]

theorem mix_moment (ha : Law a) (hb : Law b) (hq : 1 < q) :
    moment q (mix u r a b) ≤ moment q b := by
  unfold moment mix
  simp only [sub_eq_add_neg]
  exact mixture_of_permutations hb hq ha
    (fun x => (Equiv.addRight (-r x)).trans (Units.mulLeft (u x)))

theorem mix_convolution [DecidableEq G] (ha : Law a) (b : G → ℝ)
    (v : Gˣ) (hv : ∀ x, 0 < a x → u x = v) :
    mix u r a b = convolve (fun z => b (v.val*z)) (push r a) := by
  funext z
  have h := push_sum r a (fun t => b (v.val*(z-t)))
  unfold mix convolve left shear independent
  have he : ∑ x, a x * b ((u x).val * (z-r x)) = ∑ x, a x * b (v.val*(z-r x)) := by
    apply sum_congr rfl
    intro x _
    rcases (ha.nonneg x).eq_or_lt with h | h
    · simp [← h]
    · rw [hv x h]
  rw [he, ← h]
  exact sum_congr rfl (by intro i _; exact mul_comm _ _)

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype G] in
/-- Summing the classes in one low residue reconstructs its joint row. -/
theorem recombine (ha : Law a) (f : X → Y) (label : X → J) (b : G → ℝ)
    (y : Y) (z : G) :
    (∑ j, push (pair f label) a (y,j) *
      mix u r (row a (pair f label) (y,j)) b z) =
    ∑ x, a x * (if f x = y then b ((u x).val * (z-r x)) else 0) := by
  simp only [mix, mul_sum, ← mul_assoc, row_mul ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : f x = y <;> simp [pair, h, ite_mul]

end

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Empty and exceptional rows are charged their full mass to power q.
Other rows are charged by the conditional offset moment. -/
def cost (a : X → ℝ) (f : X → Y) (label : X → J) (g : X → Z)
    (tail : J) (q : ℝ) (y : Y) (i : J) : ℝ :=
  if i = tail ∨ push (pair f label) a (y,i) = 0 then 1
  else moment q (push g (row a (pair f label) (y,i)))

theorem total_charge (ha : Law a) (hq : 1 < q) (f : X → Y) (label : X → J)
    (g : X → Z) (tail : J)
    (hs : ∀ y i, i ≠ tail → ∀ x x',
      pair f label x = (y,i) → pair f label x' = (y,i) → g x = g x' → x = x') :
    (∑ y, ∑ i, (push (pair f label) a (y,i))^q * cost a f label g tail q y i) ≤
      moment q a + (push label a tail)^q := by
  let P := pair f label
  let w := push P a
  let A := push P (fun x => a x^q)
  have hw : Law w := ha.push _
  have hA (s) : 0 ≤ A s := by
    apply sum_nonneg
    intro x _
    split
    · exact rpow_nonneg (ha.nonneg _) _
    · exact le_rfl
  have hpt (y : Y) (i : J) :
      w (y,i)^q * cost a f label g tail q y i ≤ A (y,i) +
      if i = tail then w (y,i)^q else 0 := by
    unfold cost
    by_cases hi : i = tail
    · simp only [hi, true_or, ite_true, mul_one]
      exact le_add_of_nonneg_left (hA _)
    have hi' : ¬i = tail := hi
    simp only [hi',false_or,ite_false,add_zero]
    split
    next hw0 =>
      change w (y,i) = 0 at hw0
      rw [hw0, Real.zero_rpow (by linarith : q ≠ 0), zero_mul]
      exact hA _
    next => exact row_charge ha hq _ g _ (hs y i hi)
  have hsum : ∑ y, ∑ i, A (y,i) = moment q a := by
    rw [← Fintype.sum_prod_type]
    simpa only [mul_one,A,moment] using push_sum P (fun x => a x^q) (fun _ => 1)
  have ht : ∑ y, w (y,tail)^q ≤ (push label a tail)^q := by
    have he : ∑ y, w (y,tail) = push label a tail := congrFun (right_push f label a) tail
    rw [← he]
    exact moment_le_mass (w := fun y => w (y,tail)) (fun y => hw.nonneg _) hq
  have htot := sum_le_sum (s := univ) (fun y _ =>
    sum_le_sum (s := univ) (fun i _ => hpt y i))
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hsum] at htot
  exact htot.trans (add_le_add le_rfl ht)

end Ternary.Syracuse.Rows
