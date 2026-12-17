module

public import Ternary.Rows

/-!
# A fixed linear separation scale works for every truncated alphabet
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Syracuse.Geometric

open Finset Filter Real
open scoped Topology

variable {K n m : ℕ} {q : ℝ}

open Ternary.ModBlock Ternary.Words Ternary.Syracuse.Rows

/-- One exceptional label collects all totals exceeding 20n. -/
def tail (n : ℕ) : Fin (20*n+2) := ⟨20*n+1, by omega⟩

def tag (v : Fin n → Fin K) : Fin (20*n+2) :=
  ⟨min (letters v).sum (20*n+1), by omega⟩

theorem tag_tail (v : Fin n → Fin K) :
    tag v = tail n ↔ 20*n < (letters v).sum := by
  rw [Fin.ext_iff]
  simp only [tag,tail]
  omega

theorem short_tag {v : Fin n → Fin K} {i : Fin (20*n+2)}
    (h : tag v = i) (hi : i ≠ tail n) : (letters v).sum = i.val ∧ (letters v).sum ≤ 20*n := by
  subst i
  rw [ne_eq,tag_tail] at hi
  simp only [tag]
  omega

/-- Inverse slope associated to the full, untruncated prefix sum. -/
def slope (m : ℕ) (v : Fin n → Fin K) : (ZMod (3^m))ˣ :=
  (unit_two m (letters v).sum).unit

/-- Within one ordinary label, equality of the offsets and low residues
forces equality of the entire prefix word. -/
theorem separated_row (y : ZMod (3^n)) (i : Fin (20*n+2)) (hi : i ≠ tail n)
    (u v : Fin n → Fin K)
    (hu : pair ((model K).code n) tag u = (y,i))
    (hv : pair ((model K).code n) tag v = (y,i))
    (hr : (model K).offset n (20*n) u = (model K).offset n (20*n) v) : u = v := by
  have hlow : residue n (letters u) = residue n (letters v) :=
    congrArg Prod.fst (hu.trans hv.symm)
  obtain ⟨hs,hle⟩ := short_tag (v := u) (congrArg Prod.snd hu) hi
  obtain ⟨hs',_⟩ := short_tag (v := v) (congrArg Prod.snd hv) hi
  have hall : residue (n+20*n) (letters u) = residue (n+20*n) (letters v) := by
    rw [← ModBlock.low_self (residue _ (letters u)), ← ModBlock.low_self (residue _ (letters v)),
      ModBlock.low_split n (20*n)]
    refine ⟨?_,hr⟩
    change (↑(Words.low (n+20*n) (letters u)) : ZMod (3^n)) =
      ↑(Words.low (n+20*n) (letters v))
    rw [split_low, split_low n (20*n) (letters v), Words.low, Words.low, hlow]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  exact letters_injective (separation (K := 20) (valid_letters u) (valid_letters v)
    (by simp) (hs.trans hs'.symm) (by simpa using hle) (by simp; omega) hall)

theorem tag_mass (hK : 5 ≤ K) (n : ℕ) :
    push tag (mass K n) (tail n) ≤ (3:ℝ)⁻¹^n := by
  simpa only [push, tag_tail] using tail_mass hK n

theorem tag_charge (hK : 5 ≤ K) (hq : 1 < q) (n : ℕ) :
    (push tag (mass K n) (tail n))^q ≤ (3:ℝ)^(-((q-1)*n)) := by
  have he := Real.rpow_le_rpow (((mass_law hK n).push tag).nonneg _) (tag_mass hK n)
    (zero_lt_one.trans hq).le
  refine he.trans ?_
  rw [inv_pow, Real.inv_rpow (by positivity : 0 ≤ (3:ℝ)^n), ← Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (by linarith only [Nat.cast_nonneg (α := ℝ) n])

theorem component (hK : 5 ≤ K) (hq : 1 < q) (y : ZMod (3^n)) (i : Fin (20*n+2)) :
    Component (mu K) q m
      (mix (slope m) ((model K).offset n m)
        (row (mass K n) (pair ((model K).code n) tag) (y,i)) (mu K m))
      (cost (mass K n) ((model K).code n) tag ((model K).offset n m) (tail n) q y i) := by
  let f := pair ((model K).code n) tag
  let a := row (mass K n) f (y,i)
  have hw := mass_law hK n
  have ha : Law a := row_law hw f _
  unfold cost
  split
  next => exact Or.inl ⟨rfl, mix_moment _ _ ha (mu_law hK _) hq⟩
  next hh =>
    obtain ⟨hi,hp⟩ := not_or.mp hh
    have hw' : 0 < push f (mass K n) (y,i) := lt_of_le_of_ne
      ((hw.push f).nonneg _) (Ne.symm hp)
    let u := (unit_two m i.val).unit
    have he (v : Fin n → Fin K) (hv : 0 < a v) : slope m v = u := by
      have h : tag v = i := congrArg Prod.snd (row_support f _ hw' hv)
      exact congrArg (fun d => (unit_two m d).unit) (short_tag h hi).1
    refine Or.inr ⟨push ((model K).offset n m) a,u,0,ha.push _,?_,rfl⟩
    simp only [add_zero]
    exact mix_convolution _ _ ha _ _ he

/-- Reassemble all prefix classes. The multiplier can vary with the
uncapped total on the exceptional class. -/
theorem joint_recombine (hK : 5 ≤ K) (n m : ℕ) (y : ZMod (3^n)) (z : ZMod (3^m)) :
    push (splitEquiv 3 n m) (mu K (n+m)) (y,z) =
      ∑ i, push (pair ((model K).code n) tag) (mass K n) (y,i) *
        mix (slope m) ((model K).offset n m)
          (row (mass K n) (pair ((model K).code n) tag) (y,i)) (mu K m) z := by
  rw [recombine _ _ (mass_law hK _)]
  refine ((model K).split_distribution (weights K) n m y z).trans ?_
  apply sum_congr rfl
  intro v _
  by_cases h : (model K).code n v = y
  · rw [← h]
    rfl
  · simp only [h,ite_false,mul_zero]

/-- Uniform grouped decomposition at m=20n. The number of groups and
the exponential charge bound are independent of K. -/
theorem grouped (hK : 5 ≤ K) (hq : 1 < q) (n : ℕ) :
    Grouped (mu K) q n (20*n) (20*n+2) (2*(3:ℝ)^(-((q-1)*n))) := by
  let f := (model K).code n
  let g := (model K).offset n (20*n)
  let w := mass K n
  let a := row w (pair f tag)
  have hw : Law w := mass_law hK n
  refine ⟨fun y i => push (pair f tag) w (y,i),
    fun y i => mix (slope (20*n)) g (a (y,i)) (mu K (20*n)),
    cost w f tag g (tail n) q, fun y i => (hw.push _).nonneg _, ?_,
    fun y i => mix_law _ _ (row_law hw _ _) (mu_law hK _),
    fun y i => component hK hq y i, joint_recombine hK _ _, ?_⟩
  · intro y
    exact congrFun (left_push f tag w) y
  · have hc := total_charge hw hq f tag g (tail n) separated_row
    refine hc.trans ?_
    rw [two_mul]
    exact add_le_add (input_moment hK hq n) (tag_charge hK hq n)

end Ternary.Syracuse.Geometric
