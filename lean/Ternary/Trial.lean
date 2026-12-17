module

public import Ternary.Residual

/-!
# The ordinary trial and a correction depending only on its residue

The term `symbol` of a block is separable in its two internal words.
The same repair works for every input with that symbol.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock

open Words Shortcut

variable {I : Type*} {l s : ℕ}

abbrev Digit (l : ℕ) := ZMod (3 ^ width l)

/-- Select the reserved letters by clearing a power of two in the block ring. -/
def repair (s : ℕ) (z : Digit l) : Repair l :=
  let c : Digit l := ↑(2 ^ (s+s+6) : ℕ)
  let v := c⁻¹ * z
  (Equiv.ofBijective (delta (width l)) (delta_bijective (width l))).symm ⟨v.val, ZMod.val_lt _⟩

theorem repair_spec (s : ℕ) (z : Digit l) :
    (↑(2 ^ (s+s+6) : ℕ) : Digit l) * ↑(delta (width l) (repair s z)).val = z := by
  let c : Digit l := ↑(2 ^ (s+s+6) : ℕ)
  let e := Equiv.ofBijective (delta (width l)) (delta_bijective (width l))
  let v := c⁻¹ * z
  change c * (↑(e (e.symm ⟨v.val,ZMod.val_lt _⟩)).val : Digit l) = z
  rw [e.apply_symm_apply]
  change c * (↑v.val : Digit l) = z
  rw [ZMod.natCast_zmod_val,show v = c⁻¹ * z from rfl,← mul_assoc]
  rw [ZMod.mul_inv_of_unit _ (unit_two _ _),one_mul]

@[simp] theorem repair_zero (s l : ℕ) : repair s (0 : Digit l) = 0 := by
  apply (delta_bijective (width l)).injective
  have h := repair_spec s (0 : Digit l)
  rw [← mul_zero (↑(2 ^ (s+s+6) : ℕ) : Digit l)] at h
  have hh := (unit_two _ _).mul_left_cancel h
  have h0 := delta_spec (width l) 0
  simp only [Fin.val_zero,pow_zero,one_mul] at h0
  rw [pow_succ'] at h0
  have h₁ : 1 + 3*(delta (width l) 0).val ≡ 1 + 3*0 [MOD 3*3^width l] := by
    simpa only [mul_zero,add_zero] using h0
  have h₂ := (h₁.add_left_cancel' 1).mul_left_cancel' (by decide : (3:ℕ) ≠ 0)
  have h₃ : (↑(delta (width l) 0).val : Digit l) = 0 := by
    simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff ..).mpr h₂
  apply Fin.ext
  rw [mul_zero] at hh
  exact ((ZMod.natCast_eq_natCast_iff ..).mp (hh.trans h₃.symm)).eq_of_lt_of_lt
    (Fin.isLt _) (Fin.isLt _)

namespace Alphabet

variable (A : Alphabet I l s)

/-- Signed digit deficit of the cheap extension. -/
def symbol (t : ℕ) (w : List ℕ) (x y : I) : Digit l :=
  ↑((2:ℤ)^base s * quotient t w + gap 1 (A.packet 0 x y) / 3)

/-- Any choice of the two reserved letters that cancels this deficit is legal. -/
theorem correct {t : ℕ} {w : List ℕ} (he : extended t w)
    (u : Repair l) (x y : I)
    (hz : (↑(2 ^ (s+s+6) : ℕ) : Digit l) * ↑(delta (width l) u).val = A.symbol t w x y) :
    extended t (A.packet u x y ++ w) := by
  rw [extended_append_iff he,packet_length]
  have hh := A.packet_gap_shift u x y (quotient t w)
  apply hh.dvd_iff.mpr
  let U : ℤ := 2^base s * quotient t w + gap 1 (A.packet 0 x y) / 3
  let V : ℤ := 2^(s+s+6) * (delta (width l) u).val
  have hm : V ≡ U [ZMOD (3:ℤ)^width l] := by
    have hcast : (↑V : Digit l) = ↑U := by
      simp only [V,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
      simpa only [Nat.cast_pow,Nat.cast_ofNat,symbol,U] using hz
    rw [ZMod.intCast_eq_intCast_iff] at hcast
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hcast
  have h₁ := Int.modEq_iff_dvd.mp hm
  have h₂ := mul_dvd_mul_left (3:ℤ) h₁
  have h₃ := Int.mul_ediv_cancel' (A.packet_gap_dvd x y)
  rw [pow_succ']
  apply h₂.trans
  change 3*(U-V) ∣ _
  have eq : 3*(U-V) = 3*2^base s*quotient t w + gap 1 (A.packet 0 x y) -
      3*2^(s+s+6)*(delta (width l) u).val := by
    unfold U V
    rw [mul_sub,mul_add,h₃]
    ring
  exact dvd_of_eq eq

theorem repair_correct {t : ℕ} {w : List ℕ} (he : extended t w) (x y : I) :
    extended t (A.packet (repair s (A.symbol t w x y)) x y ++ w) :=
  A.correct he _ x y (repair_spec _ _)

end Alphabet

end Ternary.Clock
