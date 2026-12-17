module

public import Ternary.TileSchedule
public import Ternary.Correction
public import Ternary.Pruned

/-!
# One pair of internal words and one shared correction

Both words have length `l` and total `s`. In inverse time a single pair
of reserved letters precedes the two words. A nonzero correction changes
the total by `2 * 3^(2*l+2)`. The two words can always be recovered, even
if the correction is unknown.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock

open Words

/-- Any collection of distinct compositions with common length and total. -/
structure Alphabet (I : Type*) (l s : ℕ) where
  word : I → List ℕ
  valid : ∀ i, Valid (word i)
  length : ∀ i, (word i).length = l
  total : ∀ i, (word i).sum = s
  inj : Function.Injective word

def width (l : ℕ) := l+l+2

theorem width_pos (l : ℕ) : 0 < width l := by unfold width; omega

abbrev Repair (l : ℕ) := Fin (3 ^ width l)

def extra (l : ℕ) := 2 * 3 ^ width l

def base (s : ℕ) := s+s+8

variable {I : Type*} {l s : ℕ}

def first (u : Repair l) := 2 + 2 * u.val

def second (u : Repair l) := if u = 0 then 6 else 6 + extra l - 2 * u.val

def fee (u : Repair l) := if u = 0 then 0 else extra l

@[simp] theorem zero_fee (l : ℕ) : fee (0 : Repair l) = 0 := by simp [fee]

theorem second_pos (u : Repair l) : 0 < second u := by
  have hu := u.isLt
  unfold second extra
  split <;> omega

theorem second_sum (u : Repair l) : second u + 2 * u.val = 6 + fee u := by
  have hu := u.isLt
  unfold second fee extra
  split
  · subst u; simp
  · omega

theorem fee_le (u : Repair l) : fee u ≤ extra l := by unfold fee; split <;> omega

namespace Alphabet

variable (A : Alphabet I l s)

/-- Lists use forward order, so the reserved inverse letters occur last. -/
def packet (u : Repair l) (x y : I) : List ℕ :=
  (A.word y ++ A.word x) ++ [second u, first u]

theorem packet_valid (u : Repair l) (x y : I) : Valid (A.packet u x y) := by
  refine valid_append (valid_append (A.valid y) (A.valid x)) ?_
  simp [valid_cons,second_pos,first, show Valid [] by simp [Valid]]

@[simp] theorem packet_length (u : Repair l) (x y : I) :
    (A.packet u x y).length = width l := by simp [packet,A.length,width,add_assoc]

theorem packet_total (u : Repair l) (x y : I) :
    (A.packet u x y).sum = base s + fee u := by
  simp only [packet,List.sum_append,List.sum_cons,List.sum_nil,A.total,first,base]
  have := second_sum u
  omega

theorem packet_num (u : Repair l) (x y : I) :
    num (A.packet u x y) = 2^(s+s) * (2 ^ second u + 3) +
      9 * (2^s * num (A.word x) + 3^l * num (A.word y)) := by
  simp only [packet,num_append,List.sum_append,A.total,A.length,num_cons,
    List.length_cons,List.length_nil,num_nil,mul_zero,zero_add,pow_zero,mul_one,pow_one]
  rfl

theorem recover {u v : Repair l} {x y x' y' : I}
    (h : A.packet u x y = A.packet v x' y') : x = x' ∧ y = y' := by
  have he := List.append_inj_left h (by simp [A.length])
  obtain ⟨hy,hx⟩ := List.append_inj he (by simp [A.length])
  exact ⟨A.inj hx, A.inj hy⟩

/-- The whole pair is an input for the deterministic arithmetic. -/
def joint : Tile (Repair l) (I × I) (width l) (base s + extra l) where
  word u z := A.packet u z.1 z.2
  cost u := base s + fee u
  valid _ _ := A.packet_valid _ _ _
  length _ _ := A.packet_length _ _ _
  total _ _ := A.packet_total _ _ _
  bound u := Nat.add_le_add_left (fee_le u) _
  recover _ := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := A.recover h
    exact Prod.ext h₁ h₂

/-- Freeze an arbitrary word in the inactive coordinate. -/
def side (row : Bool) : Tile (Repair l × I) I (width l) (base s + extra l) where
  word z i := if row then A.packet z.1 i z.2 else A.packet z.1 z.2 i
  cost z := base s + fee z.1
  valid z i := by split <;> exact A.packet_valid _ _ _
  length z i := by split <;> exact A.packet_length _ _ _
  total z i := by split <;> exact A.packet_total _ _ _
  bound z := Nat.add_le_add_left (fee_le z.1) _
  recover z := by
    intro i j h
    cases row
    · exact (A.recover h).2
    · exact (A.recover h).1

end Alphabet

end Ternary.Clock
