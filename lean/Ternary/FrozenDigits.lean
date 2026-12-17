module

public import Ternary.Alternating

/-!
# Freezing a clock along one transcript, equation (17)

A schedule can change the present clock after seeing the present output,
as well as all future clocks. The first i+1 blocks have exactly the same
fibres under that trial as under the eventual schedule. The proof uses
counts of nested finite sets and treats empty rows explicitly.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Alternating

open Finset Words Clock

variable {X : Type*} {m n : ℕ}

/-- The total before the current block, not including its reserved pair. -/
def elapsed (l s : ℕ) (c : ℕ → Bool) (i : ℕ) :=
  ∑ j ∈ range i, (s + clock l (c j))

/-- At an inactive position the input list is empty. The integer `s` still
counts the divisions spent in the other input at that position. -/
def observed (l s : ℕ) (w : ℕ → X → List ℕ) (c : ℕ → Bool) (x : X) (n : ℕ) :
    R (n*(l+2)) :=
  ∑ i ∈ range n, (3 : R (n*(l+2)))^(i*(l+2)+1) *
    dy (n*(l+2)) (elapsed l s c i + clock l (c i)) *
    residue (n*(l+2)) (w i x)

private theorem restrict_dy (h : m ≤ n) (a : ℕ) :
    ZMod.castHom (pow_dvd_pow 3 h) (R m) (dy n a) = dy m a := by
  apply (unit_two m a).mul_right_cancel
  have he := congrArg (ZMod.castHom (pow_dvd_pow 3 h) (R m)) (dy_mul n a)
  rw [map_mul,map_natCast,map_one] at he
  rw [dy_mul]
  exact he

private theorem restrict_residue (h : m ≤ n) (u : List ℕ) :
    ZMod.castHom (pow_dvd_pow 3 h) (R m) (residue n u) = residue m u := by
  change ZMod.castHom (pow_dvd_pow 3 h) (R m) ((↑(num u) : R n) * dy n u.sum) = _
  rw [map_mul,map_natCast,restrict_dy h]
  rfl

theorem previous (l s : ℕ) (w : ℕ → X → List ℕ) (c : ℕ → Bool) (x : X) (n : ℕ) :
    ZMod.castHom (pow_dvd_pow 3 (Nat.mul_le_mul_right (l+2) (Nat.le_succ n)))
      (R (n*(l+2))) (observed l s w c x (n+1)) = observed l s w c x n := by
  have hz : (3 : R (n*(l+2))) ^ (n*(l+2)) = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^(n*(l+2)))
  unfold observed
  rw [sum_range_succ,map_add,map_sum]
  have h := Nat.mul_le_mul_right (l+2) (Nat.le_succ n)
  simp only [map_mul,map_pow,map_ofNat,restrict_dy h,restrict_residue h,
    pow_succ (3 : R (n*(l+2))) (n*(l+2)),hz,zero_mul,add_zero]

private theorem scale_change (l j t : ℕ) (a b : Bool) :
    (3 : R ((j+1)*(l+2)))^(j*(l+2)+1) * dy _ (t + clock l a) =
    3^(j*(l+2)+1) * dy _ (t + clock l b) := by
  let m := (j+1)*(l+2)
  have he (v : Bool) :
      3^(j*(l+2)+1) * 2^(t + clock l v) ≡
        3^(j*(l+2)+1) * 2^(t+8) [MOD 3^m] := by
    cases v with
    | false => rfl
    | true =>
      have h := (same_multiplier (l+2) (t+8)).of_dvd
        (pow_dvd_pow 3 (by omega : l+1 ≤ l+2+1))
      have hh := h.mul_left' (3^(j*(l+2)+1))
      rw [← pow_add 3,show j*(l+2)+1+(l+1) = m by unfold m; ring] at hh
      simpa only [clock,↓reduceIte,add_assoc] using hh
  have hp := (ZMod.natCast_eq_natCast_iff ..).mpr ((he b).trans (he a).symm)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow 3,Nat.cast_ofNat] at hp
  apply (unit_two m (t+clock l a)).mul_right_cancel
  apply (unit_two m (t+clock l b)).mul_right_cancel
  rw [mul_assoc _ (dy _ (t+clock l a)),dy_mul,mul_one,
    mul_right_comm _ (↑(2^(t+clock l a) : ℕ) : R m),mul_assoc _ (dy _ (t+clock l b)),
    dy_mul,mul_one]
  exact hp

theorem trial_same (l s : ℕ) (w : ℕ → X → List ℕ) (c c' : ℕ → Bool) (x : X) (n : ℕ)
    (hc : ∀ j < n, c j = c' j) :
    observed l s w c x (n+1) = observed l s w c' x (n+1) := by
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : elapsed l s c i = elapsed l s c' i := by
    apply sum_congr rfl
    intro j hj
    rw [hc j ((mem_range.mp hj).trans_le hin)]
  rw [he]
  rcases hin.eq_or_lt with h|h
  · subst i
    rw [scale_change l n _ (c n) (c' n)]
  · rw [hc i h]


variable [Fintype X]

/-- Number of hidden assignments producing the specified prefix. -/
def hits (l s : ℕ) (w : ℕ → X → List ℕ) (z : ℕ) (c : ℕ → Bool) (i : ℕ) : ℝ :=
  ((univ.filter fun x => observed l s w c x i = (z : R (i*(l+2)))).card : ℝ)

theorem hits_zero (l s : ℕ) (w : ℕ → X → List ℕ) (z : ℕ) (c : ℕ → Bool) :
    hits l s w z c 0 = Fintype.card X := by
  have he (x : X) : observed l s w c x 0 = (z : R (0*(l+2))) := by
    have : Subsingleton (R (0*(l+2))) := by simp only [R,zero_mul,pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  simp only [hits,he,filter_true,card_univ]

theorem hits_anti (l s : ℕ) (w : ℕ → X → List ℕ) (z : ℕ) (c : ℕ → Bool) (i : ℕ) :
    hits l s w z c (i+1) ≤ hits l s w z c i := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← previous,(mem_filter.mp hx).2,map_natCast]

theorem hits_pair (l s : ℕ) (w : ℕ → X → List ℕ) (z : ℕ) (c c' : ℕ → Bool) (i : ℕ)
    (h : ∀ j < i, c j = c' j) :
    hits l s w z c (i+1) = hits l s w z c' (i+1) ∧
    hits l s w z c i = hits l s w z c' i := by
  constructor
  · simp only [hits,trial_same l s w c c' _ i h]
  · cases i with
    | zero => rw [hits_zero,hits_zero]
    | succ i =>
      have h' : ∀ j < i, c j = c' j := fun j hj => h j (by omega)
      simp only [hits,trial_same l s w c c' _ i h']

/-- Equation (17), separately for each of the two streams. The trial at
stage j need only agree with the frozen schedule strictly before j.
The formula includes empty prefix fibres, using the real-field value 0/0 = 0. -/
theorem frozen_product [Nonempty X] (l s r : ℕ) (w : ℕ → X → List ℕ) (z : ℕ) (c : ℕ → Bool)
    (trial : ℕ → ℕ → Bool) (h : ∀ i < r, ∀ j < i, trial i j = c j) :
    ∏ i ∈ range r, hits l s w z (trial i) (i+1) / hits l s w z (trial i) i =
      hits l s w z c r / (Fintype.card X : ℝ) := by
  have hx : Fintype.card X ≠ 0 := Fintype.card_pos.ne'
  induction r with
  | zero => rw [hits_zero,prod_range_zero,div_self (Nat.cast_ne_zero.mpr hx)]
  | succ r ih =>
    have hp := hits_pair l s w z (trial r) c r (h r (by omega))
    rw [prod_range_succ,ih (fun i hi => h i (by omega)),hp.1,hp.2]
    by_cases he : hits l s w z c r = 0
    · have hn : hits l s w z c (r+1) = 0 :=
        le_antisymm ((hits_anti ..).trans_eq he) (Nat.cast_nonneg _)
      rw [hn,zero_div,mul_zero,zero_div]
    · field_simp

end Ternary.Alternating
