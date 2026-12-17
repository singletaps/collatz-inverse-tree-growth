module

public import Ternary.Digits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Shortcut paths, including even endpoints

The leading even steps are implicit in the budget. For example at budget
five, `[2,1]` means two initial even steps, an odd and an even one, and
a final odd step. There is no first-visit restriction.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Shortcut

open Words Finset

/-- The shortcut Collatz map, extended by zero at zero. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Forward list of gaps from one odd step to the next odd step or the horizon. -/
def word : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x =>
    let w := word k (T x)
    if x % 2 = 0 then w else (k + 1 - w.sum) :: w

/-- The count of odd inputs during the first `k` time steps. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => oddCount k (T x) + if x % 2 = 0 then 0 else 1

/-- All binary paths of the given length, in gap notation. -/
def codes : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => codes k ∪ (codes k).image (fun w => (k + 1 - w.sum) :: w)

variable {k t x y : ℕ} {w : List ℕ}

theorem mem_codes : w ∈ codes k ↔ Valid w ∧ w.sum ≤ k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp [codes, Valid]
    | cons e w =>
      simp only [codes, mem_singleton, List.cons_ne_nil, valid_cons, List.sum_cons]
      simp only [false_iff]
      rintro ⟨⟨he,_⟩,hs⟩
      omega
  | succ k ih =>
    rw [codes, mem_union, ih, mem_image]
    constructor
    · rintro (⟨hw,hk⟩ | ⟨u,hu,rfl⟩)
      · exact ⟨hw,by omega⟩
      · obtain ⟨h,hk⟩ := ih.mp hu
        rw [valid_cons, List.sum_cons]
        exact ⟨⟨by omega,h⟩,by omega⟩
    · rintro ⟨hw,hk⟩
      by_cases h : w.sum ≤ k
      · exact .inl ⟨hw,h⟩
      right
      cases w with
      | nil => simp at h
      | cons e u =>
        rw [valid_cons] at hw
        rw [List.sum_cons] at hk h
        exact ⟨u,ih.mpr ⟨hw.2,by omega⟩,by rw [show k + 1 - u.sum = e by omega]⟩

theorem word_mem (k x : ℕ) : word k x ∈ codes k := by
  induction k generalizing x with
  | zero => simp [word, codes]
  | succ k ih =>
    rw [codes, word, mem_union]
    split
    · exact .inl (ih _)
    · exact .inr (mem_image_of_mem _ (ih _))

theorem word_length (k x : ℕ) : (word k x).length = oddCount k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases h : x % 2 = 0 <;> simp [word, oddCount, h, ih]

theorem word_affine (k x : ℕ) :
    2 ^ k * T^[k] x =
      3 ^ (word k x).length * x + 2 ^ (k - (word k x).sum) * num (word k x) := by
  induction k generalizing x with
  | zero => simp [word]
  | succ k ih =>
    let w := word k (T x)
    have hs : w.sum ≤ k := (mem_codes.mp (word_mem k (T x))).2
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, ih, word]
    by_cases h : x % 2 = 0
    · have hx : 2 * T x = x := by simp only [T, h, ↓reduceIte]; omega
      simp only [h, ↓reduceIte]
      change 2 * (3 ^ w.length * T x + 2 ^ (k - w.sum) * num w) =
        3 ^ w.length * x + 2 ^ (k + 1 - w.sum) * num w
      rw [show k + 1 - w.sum = k - w.sum + 1 by omega, pow_succ,
        mul_add, mul_left_comm 2, hx]
      ring
    · have hx : 2 * T x = 3 * x + 1 := by simp only [T, h, ↓reduceIte]; omega
      simp only [h, ↓reduceIte]
      change 2 * (3 ^ w.length * T x + 2 ^ (k - w.sum) * num w) =
        3 ^ ((k + 1 - w.sum) :: w).length * x +
          2 ^ (k + 1 - ((k + 1 - w.sum) :: w).sum) * num ((k + 1 - w.sum) :: w)
      rw [List.sum_cons, show k + 1 - w.sum + w.sum = k + 1 by omega,
        Nat.sub_self, pow_zero, one_mul, List.length_cons, num_cons,
        show k + 1 - w.sum = k - w.sum + 1 by omega, pow_succ, pow_succ,
        mul_add, mul_left_comm 2, hx]
      ring

theorem word_residue (k x : ℕ) :
    residue (word k x).length (word k x) = (T^[k] x : ZMod (3 ^ (word k x).length)) := by
  rw [residue_iff]
  let w := word k x
  have hs : w.sum ≤ k := (mem_codes.mp (word_mem k x)).2
  have h : 2 ^ k * T^[k] x ≡ 2 ^ (k - w.sum) * num w [MOD 3 ^ w.length] := by
    rw [word_affine]
    change 3 ^ w.length * x + _ ≡ _ [MOD _]
    simp [Nat.ModEq, mul_comm (3 ^ w.length) x, w]
  have he : 2 ^ (k - w.sum) * 2 ^ w.sum = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [← he, mul_assoc] at h
  exact h.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _)

/-- At a fixed horizon and endpoint the code determines the source. -/
theorem word_inj (ht : T^[k] x = T^[k] y) (hw : word k x = word k y) : x = y := by
  have h := word_affine k x
  rw [ht, hw, word_affine] at h
  exact Nat.mul_left_cancel (by positivity) (Nat.add_right_cancel h.symm)

/-- A finite set of actual integer preimages. -/
def pre (k t : ℕ) : Finset ℕ :=
  (range (2 ^ k * t + 1)).filter fun x => T^[k] x = t

theorem mem_pre : x ∈ pre k t ↔ T^[k] x = t := by
  rw [pre, mem_filter, mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  rw [← h, word_affine]
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (by positivity)).trans
    (Nat.le_add_right _ _))

theorem pre_pos (ht : 0 < t) (hx : x ∈ pre k t) : 0 < x := by
  rw [mem_pre] at hx
  have hz : T^[k] 0 = 0 := Function.iterate_fixed (by decide : T 0 = 0) k
  exact Nat.pos_of_ne_zero (fun he => by rw [he, hz] at hx; omega)

end Ternary.Shortcut
