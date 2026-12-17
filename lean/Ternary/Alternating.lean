module

public import Ternary.Packet
public import Ternary.SchedulePeak

/-!
# The two alternating streams in equations (11) and (12) of Clock.tex

This independent verification of the earlier construction is not needed
for the deterministic rectangle proof. We group successive blocks in
pairs. `row=true` selects positions 0,2,... and `row=false` selects 1,3,...
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Alternating

open Words Clock Finset Filter

abbrev R (m : ℕ) := ZMod (3^m)

def dy (m e : ℕ) : R m := (↑(2^e : ℕ) : R m)⁻¹

theorem dy_mul (m e : ℕ) : dy m e * (↑(2^e : ℕ) : R m) = 1 :=
  ZMod.inv_mul_of_unit _ (unit_two ..)

theorem dy_add (m e f : ℕ) : dy m (e+f) = dy m e * dy m f := by
  apply (unit_two m (e+f)).mul_right_cancel
  rw [dy_mul,pow_add,Nat.cast_mul,mul_mul_mul_comm,dy_mul,dy_mul,one_mul]

theorem concat (m : ℕ) (u v : List ℕ) :
    residue m (u++v) = residue m v + 3^v.length * dy m v.sum * residue m u := by
  change (↑(num (u++v)) : R m)*dy m (u++v).sum =
    (↑(num v))*dy m v.sum + 3^v.length * dy m v.sum * ((↑(num u))*dy m u.sum)
  rw [num_append,List.sum_append,dy_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_pow 3,Nat.cast_ofNat]
  calc
    _ = (dy m u.sum * (↑(2^u.sum : ℕ) : R m))*↑(num v)*dy m v.sum +
        3^v.length * dy m v.sum * ((↑(num u))*dy m u.sum) := by ring
    _ = _ := by rw [dy_mul,one_mul]

variable {I : Type*} {s l n : ℕ} (A : Alphabet I l s)

def clock (l : ℕ) (v : Bool) : ℕ := if v then 8+2*3^(l+2) else 8

def padded (v : Bool) (x : I) : List ℕ :=
  A.word x ++ [clock l v - 1, 1]

theorem padded_valid (v : Bool) (x : I) : Valid (padded A v x) := by
  apply valid_append (A.valid x)
  cases v <;> simp [clock,valid_cons,show Valid [] by simp [Valid]]

@[simp] theorem padded_length (v : Bool) (x : I) : (padded A v x).length = l+2 := by
  simp [padded,A.length]

theorem padded_sum (v : Bool) (x : I) : (padded A v x).sum = s + clock l v := by
  have h : 1 ≤ clock l v := by unfold clock; split <;> omega
  simp only [padded,List.sum_append,List.sum_cons,List.sum_nil,A.total,add_zero]
  omega

def block (l : ℕ) := (l+2)+(l+2)
def ceiling (l s : ℕ) := 2 * (s+8+2*3^(l+2))
abbrev Symbol (I : Type*) := Bool × Bool × I

/-- Fill the inactive block by a predetermined input, chosen by the schedule. -/
def slot (row : Bool) (a : Symbol I) (x : I) :=
  padded A a.2.1 (if row then a.2.2 else x) ++ padded A a.1 (if row then x else a.2.2)

def tiles (row : Bool) : Tile (Symbol I) I (block l) (ceiling l s) where
  word := slot A row
  cost a := (s+clock l a.2.1) + (s+clock l a.1)
  valid a x := valid_append (padded_valid _ _ _) (padded_valid _ _ _)
  length a x := by simp only [slot,List.length_append,padded_length,block]
  total a x := by simp only [slot,List.sum_append,padded_sum]
  bound a := by unfold ceiling clock; split <;> split <;> omega
  recover a := by
    intro x y he
    unfold slot at he
    obtain ⟨h₁,h₂⟩ := List.append_inj he (by simp)
    cases row
    · exact A.inj (List.append_cancel_right h₁)
    · exact A.inj (List.append_cancel_right h₂)


def scale (m l s : ℕ) (v : Bool) : R m :=
  3^(l+2) * dy m (s+clock l v)

def addend (m : ℕ) (v : Bool) (x : I) : R m :=
  3 * dy m (clock l v) * residue m (A.word x)

def term (m : ℕ) (row : Bool) (a : Symbol I) (x : I) : R m :=
  if row then addend A m a.1 x else scale m l s a.1 * addend A m a.2.1 x

/-- Horner evaluation of (11). Each inactive block still contributes its
known multiplier to all later terms. -/
def stream (m : ℕ) (row : Bool) :
    (n : ℕ) → (Fin n → Symbol I) → (Fin n → I) → R m
  | 0, _, _ => 0
  | n+1, c, x =>
    term A m row (c 0) (x 0) + scale m l s (c 0).1 * scale m l s (c 0).2.1 *
      stream m row n (Fin.tail c) (Fin.tail x)

theorem pad_difference (m : ℕ) (v : Bool) (x y : I) :
    residue m (padded A v x) - residue m (padded A v y) =
      3 * (addend A m v x - addend A m v y) := by
  have h : 1 ≤ clock l v := by unfold clock; split <;> omega
  simp only [padded,concat,List.length_cons,List.length_nil,List.sum_cons,
    List.sum_nil,add_zero, Nat.sub_add_cancel h,addend]
  ring

theorem slot_difference (m : ℕ) (row : Bool) (a : Symbol I) (x y : I) :
    residue m (slot A row a x) - residue m (slot A row a y) =
      3 * (term A m row a x - term A m row a y) := by
  simp only [slot,concat,padded_length,padded_sum,term]
  cases row
  · simp only [Bool.false_eq_true,↓reduceIte,scale]
    rw [add_sub_add_left_eq_sub,← mul_sub,pad_difference]
    ring
  · simp only [↓reduceIte]
    rw [add_sub_add_right_eq_sub,pad_difference]

theorem fixed_difference (m : ℕ) (row : Bool) (c : Fin n → Symbol I) (x y : Fin n → I) :
    residue m ((tiles A row).pack c x) - residue m ((tiles A row).pack c y) =
      3 * (stream A m row n c x - stream A m row n c y) := by
  induction n with
  | zero => simp [Tile.pack,stream]
  | succ n ih =>
    rw [Tile.pack_succ,Tile.pack_succ,concat,concat,Tile.length,Tile.length,
      Tile.total,Tile.total,add_sub_add_comm,← mul_sub,ih,stream,stream]
    have h := slot_difference A m row (c 0) (x 0) (y 0)
    change residue m ((tiles A row).word (c 0) (x 0)) -
      residue m ((tiles A row).word (c 0) (y 0)) = _ at h
    rw [h]
    change 3 * _ + 3 ^ block l * dy m ((s+clock l (c 0).2.1)+(s+clock l (c 0).1)) * _ = _
    rw [block,pow_add,dy_add]
    unfold scale
    ring

/-- Formula (12) as a count, uniformly over all choices of division totals.
No randomization of the schedule is required. -/
theorem stream_bound [Fintype I] (row : Bool) (hN : 3^(block l) < Fintype.card I)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (c : Fin n → Symbol I) (z : R (block l*n)),
      ((univ.filter fun x => stream A (block l*n) row n c x = z).card : ℝ) ≤
        (3:ℝ)^(-((1-ε)*(block l*n : ℕ))) * (Fintype.card I : ℝ)^n := by
  have hd : 0 < block l := by unfold block; omega
  have hH : 0 < ceiling l s := by unfold ceiling; omega
  let C := (tiles A row).scheduled hd
  filter_upwards [C.count_bound hd hH hN hε] with n hn
  intro c z
  let V := univ.filter fun x => stream A (block l*n) row n c x = z
  rcases V.eq_empty_or_nonempty with he | ⟨y,hy⟩
  · rw [show (univ.filter fun x => stream A (block l*n) row n c x = z) = ∅ from he,
      card_empty,Nat.cast_zero]
    positivity
  apply le_trans _ (hn c (C.code n c y))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h := fixed_difference A (block l*n) row c x y
  rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,sub_self,mul_zero] at h
  exact sub_eq_zero.mp h

end Ternary.Alternating
