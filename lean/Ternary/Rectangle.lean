module

public import Ternary.Discount

/-!
# Iteration over rectangles of compatible inputs

A node keeps sets of row and column inputs. The two maps used to split a
rectangle can be chosen afresh at each node. Diagonal children are free.
The labels of an empty rectangle never need to be defined.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Discount

open Finset

variable {X Y I : Type*} [DecidableEq I]

def part (P : Finset X) (f : X → I) (i : I) := P.filter fun x => f x = i

/-- An adaptive partition tree with `n` remaining steps and `k` past misses. -/
inductive Tree (I : Type*) [DecidableEq I] (leaf : ℕ → Finset X → Finset Y → Prop) :
    ℕ → ℕ → Finset X → Finset Y → Prop where
  | empty {n k P Q} (h : P = ∅ ∨ Q = ∅) : Tree I leaf n k P Q
  | done {k P Q} (h : leaf k P Q) : Tree I leaf 0 k P Q
  | split {n k P Q} (f : X → I) (g : Y → I)
      (children : ∀ i j, Tree I leaf n (k + miss i j) (part P f i) (part Q g j)) :
      Tree I leaf (n+1) k P Q

def area (P : Finset X) (Q : Finset Y) : ℝ := P.card * (Q.card : ℝ)

def mass (F : X → Y → ℝ) (P : Finset X) (Q : Finset Y) : ℝ :=
  ∑ x ∈ P, ∑ y ∈ Q, F x y

variable [Fintype I]

theorem part_card (P : Finset X) (f : X → I) :
    (∑ i, ((part P f i).card : ℝ)) = P.card := by
  simpa [part] using sum_fiberwise P f (fun _ => (1 : ℝ))

theorem parts (F : X → Y → ℝ) (P : Finset X) (Q : Finset Y) (f : X → I) (g : Y → I) :
    ∑ i, ∑ j, mass F (part P f i) (part Q g j) = mass F P Q := by
  unfold mass part
  refine Eq.trans (sum_congr rfl (g := fun i => ∑ x ∈ P with f x = i, ∑ y ∈ Q, F x y)
    (fun i _ => ?_)) (sum_fiberwise P f _)
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_fiberwise Q g _

theorem iterate {leaf : ℕ → Finset X → Finset Y → Prop} {F : X → Y → ℝ}
    {R D : ℝ} (hR : 1 ≤ R) {a : ℕ} (ha : (a : ℝ) = 2 * R^2)
    (hend : ∀ k P Q, leaf k P Q → area P Q ^ a ≤ R^k * D * mass F P Q)
    {n k : ℕ} {P : Finset X} {Q : Finset Y} (ht : Tree I leaf n k P Q) :
    (Fintype.card I : ℝ)^n * area P Q ^ a ≤
      (2 * ((Fintype.card I : ℝ)^2)^a)^n * (R^k * D * mass F P Q) := by
  let M : ℝ := Fintype.card I
  let B := 2 * (M^2)^a
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hb : 0 ≤ B := by unfold B; positivity
  have hr : 0 < R := by linarith
  have ha0 : a ≠ 0 := by intro h; rw [h,Nat.cast_zero] at ha; nlinarith
  induction ht with
  | empty h => rcases h with h | h <;> simp [h,area,mass,ha0]
  | done h => simpa using hend _ _ _ h
  | @split n k P Q f g _ ih =>
    by_cases hP : P = ∅
    · simp [hP,area,mass,ha0]
    by_cases hQ : Q = ∅
    · simp [hQ,area,mass,ha0]
    have hs := one_step hR ha (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
      (part_card P f) (part_card Q g)
      (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hP)))
      (Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr hQ)))
    let A := fun i j => area (part P f i) (part Q g j)
    let W := fun i j => mass F (part P f i) (part Q g j)
    change M * area P Q ^ a ≤ B * ∑ i, ∑ j, R⁻¹ ^ miss i j * A i j ^ a at hs
    change M^(n+1) * area P Q ^ a ≤ B^(n+1) * (R^k * D * mass F P Q)
    calc
      _ ≤ M^n * (B * ∑ i, ∑ j, R⁻¹ ^ miss i j * A i j ^ a) := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (pow_nonneg hM _)
      _ = B * ∑ i, ∑ j, R⁻¹ ^ miss i j * (M^n * A i j ^ a) := by
        rw [mul_left_comm]
        simp only [mul_sum, mul_left_comm (M^n) (R⁻¹ ^ _)]
      _ ≤ B * ∑ i, ∑ j, B^n * (R^k * D * W i j) := by
        apply mul_le_mul_of_nonneg_left _ hb
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        apply (mul_le_mul_of_nonneg_left (ih i j)
          (pow_nonneg (inv_nonneg.mpr hr.le) (miss i j))).trans_eq
        change R⁻¹ ^ miss i j * (B^n * (R^(k+miss i j) * D * W i j)) = _
        rw [pow_add,inv_pow]
        field_simp
      _ = _ := by
        rw [← parts F P Q f g,pow_succ' B]
        simp only [mul_assoc,mul_sum,W]

end Ternary.Discount
