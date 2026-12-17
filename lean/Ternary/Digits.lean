module

public import Ternary.Paths

/-!
# Exact carries for concatenated words

The low block of `u ++ v` is determined by `v`. Once `v` is fixed, the next
`m` digits are a permutation of the first `m` digits of `u`. The translation
in that permutation includes the carry from `v`, even when `m` is large.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Words

/-- The canonical representative at precision `m`. -/
def low (m : ℕ) (w : List ℕ) : ℕ := (residue m w).val

/-- Read `m` digits starting at place `r`, least significant first. -/
def high (r m : ℕ) (w : List ℕ) : ℕ := low (r + m) w / 3 ^ r

theorem low_spec (w : List ℕ) (m : ℕ) :
    2 ^ w.sum * low m w ≡ num w [MOD 3 ^ m] :=
  (residue_iff ..).mp (ZMod.natCast_zmod_val _).symm

theorem split_low (r m : ℕ) (w : List ℕ) :
    low (r + m) w = low r w + 3 ^ r * high r m w := by
  have h := (low_spec w (r + m)).of_dvd (pow_dvd_pow 3 (Nat.le_add_right r m))
  have h' : low r w = low (r + m) w % 3 ^ r := by
    unfold low
    rw [(residue_iff ..).mpr h, ZMod.val_natCast]
    rfl
  rw [h', high, Nat.mod_add_div]

theorem low_append (u v : List ℕ) : low v.length (u ++ v) = low v.length v := by
  have h : 2 ^ (u ++ v).sum * low v.length v ≡ num (u ++ v) [MOD 3 ^ v.length] := by
    rw [List.sum_append, pow_add, mul_assoc, num_append]
    exact ((low_spec v v.length).mul_left _).trans (by simp [Nat.ModEq])
  unfold low
  rw [(residue_iff ..).mpr h, low, ZMod.natCast_zmod_val]

theorem high_congr (m : ℕ) (u v : List ℕ) :
    2 ^ v.sum * high v.length m (u ++ v) ≡
      2 ^ v.sum * high v.length m v + low m u [MOD 3 ^ m] := by
  have h₁ := low_spec (u ++ v) (v.length + m)
  have h₂ := (low_spec v (v.length + m)).mul_left (2 ^ u.sum)
  have h₃ := (low_spec u m).mul_left' (3 ^ v.length)
  rw [pow_add, num_append, List.sum_append, pow_add, mul_assoc] at h₁
  rw [pow_add] at h₂
  have h := h₁.trans (h₂.add h₃).symm
  rw [mul_left_comm (3 ^ v.length) (2 ^ u.sum), ← mul_add] at h
  replace h := h.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow v.length u.sum).mul_left
      ((by decide : Nat.Coprime 3 2).pow m u.sum))
  rw [split_low, split_low v.length m v, low_append, mul_add, mul_add,
    mul_left_comm (2 ^ v.sum) (3 ^ v.length), mul_left_comm (2 ^ v.sum) (3 ^ v.length),
    add_assoc, ← mul_add] at h
  exact (h.add_left_cancel' _).mul_left_cancel' (by positivity)

/-- The conditional change of coordinates is a genuine permutation. -/
noncomputable def carryPerm (m : ℕ) (v : List ℕ) : Equiv.Perm (ZMod (3 ^ m)) :=
  ((Units.mulRight (unit_two m v.sum).unit).symm).trans
    (Equiv.addLeft (↑(high v.length m v)))

/-- The digit-block version of (14), including the affine translation. -/
theorem high_append (m : ℕ) (u v : List ℕ) :
    (↑(high v.length m (u ++ v)) : ZMod (3 ^ m)) = carryPerm m v (residue m u) := by
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr (high_congr m u v)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, low, ZMod.natCast_zmod_val] at h
  let F := Units.mulRight (unit_two m v.sum).unit
  change _ = (↑(high v.length m v) : ZMod (3 ^ m)) + F.symm (residue m u)
  apply (unit_two m v.sum).mul_right_cancel
  rw [add_mul, mul_comm _ (↑(2 ^ v.sum : ℕ) : ZMod (3 ^ m)), h,
    mul_comm (↑(2 ^ v.sum : ℕ) : ZMod (3 ^ m)) (↑(high v.length m v) : ZMod (3 ^ m))]
  congr 1
  exact (F.apply_symm_apply (residue m u)).symm

/-- Separation can be checked after conditioning on a common low block. -/
theorem high_separation {u v : List ℕ} {K r m : ℕ} (hu : Valid u) (hv : Valid v)
    (hl : u.length = v.length) (hs : u.sum = v.sum) (hK : u.sum ≤ K * u.length)
    (hm : (K + 1) * u.length ≤ r + m) (hr : low r u = low r v)
    (hh : high r m u = high r m v) : u = v := by
  apply separation hu hv hl hs hK hm
  apply ZMod.val_injective
  change low (r + m) u = low (r + m) v
  rw [split_low, split_low r m v, hr, hh]

end Ternary.Words
