module

public import Ternary.Tile
public import Ternary.ScheduledCode

/-!
# Instantiating the scheduled-code hypotheses by positive integer words
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock.Tile

open Words

variable {A I : Type*} {d H n m : ℕ} (T : Tile A I d H)

private theorem low_part (u v : List ℕ) (hv : v.length = n) :
    ModBlock.low n (residue (n+m) (u ++ v)) = residue n v := by
  subst n
  change (↑(low (v.length + m) (u ++ v)) : ZMod (3 ^ v.length)) = residue v.length v
  rw [split_low, low_append, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    zero_mul,add_zero,low,ZMod.natCast_zmod_val]

private theorem high_part (u v : List ℕ) (hv : v.length = n) :
    (↑(2 ^ v.sum : ℕ) : ZMod (3 ^ m)) *
      (ModBlock.block n m (residue (n+m) (u ++ v)) -
        (↑(high n m v) : ZMod (3 ^ m))) = residue m u := by
  subst n
  have h := (ZMod.natCast_eq_natCast_iff ..).mpr (high_congr m u v)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, low, ZMod.natCast_zmod_val] at h
  change _ * ((↑(high v.length m (u ++ v)) : ZMod (3 ^ m)) - _) = _
  rw [mul_sub, h, add_comm, add_sub_cancel_right]

/-- The high offset and the low digits together recover the input. -/
theorem offset_injective (hd : 0 < d) (s : Fin n → A) :
    Function.Injective (fun x : Fin n → I => (residue (d*n) (T.pack s x),
      (↑(high (d*n) (d*(H*n)) (T.pack s x)) : ZMod (3 ^ (d*(H*n)))))) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  apply T.pack_separated hd s
  rw [← ModBlock.low_self (residue _ (T.pack s x)), ← ModBlock.low_self (residue _ (T.pack s y)),
    ModBlock.low_split (d*n) (d*(H*n))]
  refine ⟨?_,h₂⟩
  change (↑(low (d*n+d*(H*n)) (T.pack s x)) : ZMod (3 ^ (d*n))) =
    ↑(low (d*n+d*(H*n)) (T.pack s y))
  rw [split_low,split_low (d*n) (d*(H*n)) (T.pack s y),low,low,h₁]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

/-- Fixed schedules are arbitrary, including schedules with an expensive choice at every step. -/
def scheduled (hd : 0 < d) : ModBlock.ScheduledCode I (fun n => Fin n → A) 3 d H where
  code n s x := residue (d*n) (T.pack s x)
  split := by
    intro n m s
    let u := fun i : Fin n => s (Fin.castAdd m i)
    let v := fun i : Fin m => s (Fin.natAdd n i)
    refine ⟨u,v,(unit_two (d*m) (T.time u)).unit,fun x => ↑(high (d*n) (d*m) (T.pack u x)),
      ?_,?_,?_⟩
    · intro x y
      rw [T.pack_append,Nat.mul_add]
      exact low_part _ _ (T.pack_length u x)
    · intro x y
      rw [T.pack_append,Nat.mul_add]
      have h := high_part (m := d*m) (T.pack v y) (T.pack u x) (T.pack_length u x)
      rw [T.pack_total] at h
      exact h
    · rintro rfl
      exact T.offset_injective hd u

end Ternary.Clock.Tile
