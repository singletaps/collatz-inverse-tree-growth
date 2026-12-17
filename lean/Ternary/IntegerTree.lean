module

public import Ternary.Pruned
public import Mathlib.Data.Int.Interval

/-!
# The actual inverse tree over all signed integers

A translation of the endpoint by `3^(k+1) h` lifts bijectively to all
sources at depth `k`. The lift preserves the parity history and the
source modulo three. This also covers periodic and negative targets.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.IntegerTree

open Finset

/-- Shortcut map with one time unit for either parity. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- Number of odd inputs in the first `k` steps. -/
def odds : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k+1, x => odds k (T x) + if x % 2 = 0 then 0 else 1

theorem one_bound (x : ℤ) : |x| ≤ 2 * |T x| := by
  apply abs_le.mpr
  have hp := le_abs_self (T x)
  have hn := neg_le_abs (T x)
  unfold T at *
  split <;> split at hp <;> split at hn <;> omega

theorem bound (k : ℕ) (x : ℤ) : |x| ≤ 2^k * |T^[k] x| := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ',mul_assoc]
    exact (one_bound x).trans (mul_le_mul_of_nonneg_left (ih _) (by decide))

/-- The displayed size restriction is proved redundant in `mem_pre`. -/
def pre (k : ℕ) (t : ℤ) : Finset ℤ :=
  (Icc (-(2^k * |t|)) (2^k * |t|)).filter (fun x => T^[k] x = t)

def pruned (k : ℕ) (t : ℤ) : Finset ℤ := (pre k t).filter fun x => ¬3 ∣ x

variable {k : ℕ} {x t : ℤ}

theorem mem_pre : x ∈ pre k t ↔ T^[k] x = t := by
  rw [pre,mem_filter,mem_Icc,← abs_le]
  exact and_iff_right_of_imp fun h => h ▸ bound k x

theorem mem_pruned : x ∈ pruned k t ↔ T^[k] x = t ∧ ¬3 ∣ x := by
  rw [pruned,mem_filter,mem_pre]

theorem odds_le (k : ℕ) (x : ℤ) : odds k x ≤ k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [odds]
    specialize ih (T x)
    split <;> omega

theorem translate (k : ℕ) (x h : ℤ) :
    odds k (x + 2^k*h) = odds k x ∧
    T^[k] (x + 2^k*h) = T^[k] x + 3^(odds k x) * h := by
  induction k generalizing x h with
  | zero => simp [odds]
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,odds,odds,pow_succ',mul_assoc]
    have he : (x+2*(2^k*h))%2 = x%2 := by omega
    have hT : T (x+2*(2^k*h)) = T x + 2^k * ((if x%2 = 0 then 1 else 3)*h) := by
      by_cases hx : x%2 = 0
      · simp only [T,he,hx,↓reduceIte,one_mul]; omega
      · simp only [T,he,hx,↓reduceIte]
        rw [mul_left_comm ((2:ℤ)^k) 3]
        omega
    rw [hT,he]
    obtain ⟨ho,ht⟩ := ih (T x) ((if x%2 = 0 then 1 else 3)*h)
    rw [ho,ht,pow_add]
    split <;> simp [mul_assoc]

def liftSource (k : ℕ) (h x : ℤ) : ℤ :=
  x + 2^k * (3^(k+1-odds k x)*h)

theorem lift_endpoint (k : ℕ) (h x : ℤ) :
    T^[k] (liftSource k h x) = T^[k] x + 3^(k+1)*h := by
  rw [liftSource,(translate k x _).2,← mul_assoc,← pow_add,Nat.add_sub_of_le
    ((odds_le k x).trans (Nat.le_succ k))]

theorem lift_inverse (k : ℕ) (h x : ℤ) : liftSource k (-h) (liftSource k h x) = x := by
  unfold liftSource
  rw [(translate k x _).1]
  ring

theorem lift_unit (k : ℕ) (h x : ℤ) : 3 ∣ liftSource k h x ↔ 3 ∣ x := by
  have hp : k+1-odds k x ≠ 0 := by have := odds_le k x; omega
  exact Int.dvd_add_left (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_pow_self 3 hp) h) _)

theorem periodic (k : ℕ) (t h : ℤ) :
    (pre k t).card = (pre k (t+3^(k+1)*h)).card ∧
    (pruned k t).card = (pruned k (t+3^(k+1)*h)).card := by
  have hi : Function.Injective (liftSource k h) :=
    Function.LeftInverse.injective (lift_inverse k h)
  have inv (x : ℤ) : liftSource k h (liftSource k (-h) x) = x := by
    simpa using lift_inverse k (-h) x
  constructor
  · refine card_bij (fun x _ => liftSource k h x) ?_ (fun _ _ _ _ e => hi e) ?_
    · intro x hx
      rw [mem_pre,lift_endpoint,mem_pre.mp hx]
    · intro x hx
      exact ⟨_,mem_pre.mpr (by rw [lift_endpoint,mem_pre.mp hx]; ring),inv x⟩
  · refine card_bij (fun x _ => liftSource k h x) ?_ (fun _ _ _ _ e => hi e) ?_
    · intro x hx
      obtain ⟨he,hu⟩ := mem_pruned.mp hx
      rw [mem_pruned,lift_endpoint,he,lift_unit]
      exact ⟨rfl,hu⟩
    · intro x hx
      obtain ⟨he,hu⟩ := mem_pruned.mp hx
      refine ⟨_,mem_pruned.mpr ⟨?_,?_⟩,inv x⟩
      · rw [lift_endpoint,he]; ring
      · rwa [lift_unit]

end Ternary.IntegerTree
