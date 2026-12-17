module

public import Ternary.Digits
public import Ternary.AffineCode

/-!
# Explicit finite-alphabet Syracuse law

Index `j : Fin K` represents exponent `j+1`. The law is the pushforward
of the product law under the actual Syracuse offset. Every compatibility,
affine splitting, separation and grouping hypothesis is discharged here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Syracuse

open Words Filter
open scoped Topology

variable {K n m : ℕ}

/-- Convert inverse letters in `{1,...,K}` to forward order. -/
def letters (v : Fin n → Fin K) : List ℕ :=
  (List.ofFn (fun i => (v i).val + 1)).reverse

@[simp] theorem length_letters (v : Fin n → Fin K) : (letters v).length = n := by
  simp [letters]

theorem valid_letters (v : Fin n → Fin K) : Valid (letters v) := by
  intro e he
  simp only [letters,List.mem_reverse,List.mem_ofFn] at he
  obtain ⟨i,rfl⟩ := he
  omega

theorem sum_letters (v : Fin n → Fin K) : (letters v).sum ≤ K * n := by
  have h : ∀ e ∈ letters v, e ≤ K := by
    intro e he
    simp only [letters,List.mem_reverse,List.mem_ofFn] at he
    obtain ⟨i,rfl⟩ := he
    exact (v i).isLt
  simpa [smul_eq_mul, Nat.mul_comm] using (letters v).sum_le_length_nsmul K h

theorem letters_injective : Function.Injective (letters (n := n) (K := K)) := by
  intro u v h
  rw [letters,letters,List.reverse_inj,List.ofFn_inj] at h
  exact funext fun i => Fin.ext (Nat.succ.inj (congrFun h i))

theorem letters_append (v : Fin n → Fin K) (w : Fin m → Fin K) :
    letters (Fin.append v w) = letters w ++ letters v := by
  unfold letters
  rw [List.ofFn_add,List.reverse_append]
  have h (i : Fin n) : Fin.append v w (Fin.castLE (Nat.le_add_right n m) i) = v i :=
    Fin.append_left v w i
  simp only [h,Fin.append_right]

private theorem lower (u v : List ℕ) (hv : v.length = n) :
    ModBlock.low n (residue (n+m) (u ++ v)) = residue n v := by
  subst n
  change (↑(low (v.length + m) (u ++ v)) : ZMod (3 ^ v.length)) = residue v.length v
  rw [split_low, low_append, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    zero_mul,add_zero,low,ZMod.natCast_zmod_val]

private theorem upper (u v : List ℕ) (hv : v.length = n) :
    (↑(2 ^ v.sum : ℕ) : ZMod (3 ^ m)) *
      (ModBlock.block n m (residue (n+m) (u ++ v)) -
        (↑(high n m v) : ZMod (3 ^ m))) = residue m u := by
  subst n
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr (high_congr m u v)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, low, ZMod.natCast_zmod_val] at h
  change _ * ((↑(high v.length m (u ++ v)) : ZMod (3 ^ m)) - _) = _
  rw [mul_sub, h, add_comm, add_sub_cancel_right]

/-- The actual Syracuse word model, with the total as its extra label. -/
def model (K : ℕ) : ModBlock.AffineCode (Fin K) 3 K where
  code n v := residue n (letters v)
  label _ v := ⟨(letters v).sum, by have := sum_letters v; omega⟩
  offset n m v := ↑(high n m (letters v))
  unit _ m z := (unit_two m z.2.val).unit
  low_step := by
    intro n m v w
    rw [letters_append]
    exact lower _ _ (length_letters v)
  high_step := by
    intro n m v w
    rw [letters_append]
    exact upper _ _ (length_letters v)

theorem separated (K : ℕ) : (model K).Separated K := by
  intro n u v he
  have hlow : residue n (letters u) = residue n (letters v) :=
    congrArg (fun z => z.1.1) he
  have hs : (letters u).sum = (letters v).sum :=
    congrArg (fun z => z.1.2.val) he
  have hhigh : (↑(high n (K*n) (letters u)) : ZMod (3 ^ (K*n))) =
      ↑(high n (K*n) (letters v)) := congrArg Prod.snd he
  have hall : residue (n + K*n) (letters u) = residue (n + K*n) (letters v) := by
    rw [← ModBlock.low_self (residue _ (letters u)), ← ModBlock.low_self (residue _ (letters v)),
      ModBlock.low_split n (K*n)]
    refine ⟨?_,hhigh⟩
    change (↑(low (n+K*n) (letters u)) : ZMod (3 ^ n)) = ↑(low (n+K*n) (letters v))
    rw [split_low,split_low n (K*n) (letters v),low,low,hlow]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  exact letters_injective (separation (K := K) (valid_letters u) (valid_letters v)
    (by simp) hs (by simpa using sum_letters u) (by simp [add_mul,add_comm]) hall)

/-- Distribution of the first `n` ternary digits, with a concrete product input. -/
def dist (weights : Fin K → ℝ) (n : ℕ) : ZMod (3 ^ n) → ℝ :=
  push (fun v : Fin n → Fin K => residue n (letters v)) (ModBlock.iid weights n)

/-- Both moment and largest-atom limits for every finite positive alphabet.
The only analytic input required of the weights is that they form a law. -/
theorem limits [NeZero K] {weights : Fin K → ℝ} (hw : Law weights) :
    (∀ q : ℝ, 1 < q →
      Tendsto (fun n : ℕ => moment q (dist weights n) ^ (n : ℝ)⁻¹) atTop
        (𝓝 (max ((3 : ℝ)^(1-q)) (moment q weights)))) ∧
    Tendsto (fun n : ℕ => peak (dist weights n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (3 : ℝ)⁻¹ (peak weights))) := by
  simpa only [Nat.cast_ofNat, dist, ModBlock.AffineCode.dist, model] using
    (model K).limits hw (NeZero.pos K) (separated K)

end Ternary.Syracuse
