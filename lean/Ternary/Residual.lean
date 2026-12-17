module

public import Ternary.Packet

/-!
# One extra trit and the residual carried to a new packet

All divisions in the residual are exact on the maintained set of inputs.
The last trit of a legal source is fixed to one, which makes the update
independent of the earlier word except through that integer residual.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock

open Words Shortcut

def gap (t : ℕ) (w : List ℕ) : ℤ :=
  2^w.sum * (t : ℤ) - (num w : ℤ) - 3^w.length

def quotient (t : ℕ) (w : List ℕ) : ℤ := gap t w / 3^(w.length + 1)

theorem extended_iff (t : ℕ) (w : List ℕ) :
    extended t w ↔ (3 : ℤ)^(w.length+1) ∣ gap t w := by
  rw [extended, Nat.ModEq.comm, Nat.modEq_iff_dvd, gap, ← sub_add_eq_sub_sub]
  simp

theorem gap_quotient {t : ℕ} {w : List ℕ} (he : extended t w) :
    gap t w = 3^(w.length+1) * quotient t w :=
  (Int.mul_ediv_cancel' ((extended_iff ..).mp he)).symm

theorem gap_append (t : ℕ) (z w : List ℕ) :
    gap t (z ++ w) = 2^z.sum * gap t w + 3^w.length * gap 1 z := by
  simp only [gap, List.sum_append, List.length_append, num_append, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

theorem extended_append_iff {t : ℕ} {w : List ℕ} (he : extended t w) (z : List ℕ) :
    extended t (z ++ w) ↔
      (3 : ℤ)^(z.length+1) ∣ 3 * 2^z.sum * quotient t w + gap 1 z := by
  rw [extended_iff, List.length_append, gap_append, gap_quotient he,
    show z.length + w.length + 1 = w.length + (z.length + 1) by omega,
    pow_add, pow_succ (3 : ℤ) w.length,
    show (2:ℤ)^z.sum * (3^w.length * 3 * quotient t w) =
      3^w.length * (3 * 2^z.sum * quotient t w) by ring,← mul_add]
  exact mul_dvd_mul_iff_left (by positivity : (3 : ℤ)^w.length ≠ 0)

variable {I : Type*} {l s : ℕ}

private theorem boost (l : ℕ) (u : Repair l) (c : ℕ) :
    (2 : ℤ)^(c + fee u) ≡ 2^c [ZMOD 3^(width l+1)] := by
  by_cases h : u = 0
  · simp [h]
  · have he := Int.natCast_modEq_iff.mpr (same_multiplier (width l) c)
    simpa only [fee,h,↓reduceIte,extra,Nat.cast_pow,Nat.cast_ofNat] using he

private theorem second_mod (u : Repair l) :
    (2 : ℤ)^second u ≡ 2^6 * (1+3*(delta (width l) u).val) [ZMOD 3^(width l+1)] := by
  have hc := (by decide : Nat.Coprime 3 4).pow (width l+1) u.val
  have h : (2 : ℕ)^second u ≡ 2^6 * (1+3*(delta (width l) u).val) [MOD 3^(width l+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rw [mul_left_comm (4^_) (2^6), mul_comm (4^_) (2^_), show (4 : ℕ) = 2^2 from rfl,
      ← pow_mul, ← pow_add, second_sum]
    have he : 2 ^ (6 + fee u) ≡ 2 ^ 6 [MOD 3 ^ (width l+1)] := by
      by_cases hu : u = 0
      · rw [hu,zero_fee,add_zero]
      · simpa only [fee,hu,↓reduceIte,extra] using same_multiplier (width l) 6
    apply he.trans
    rw [pow_mul 2 2 u.val, show (2 : ℕ)^2 = 4 from rfl]
    simpa only [mul_one] using ((delta_spec _ u).mul_left (2^6)).symm
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    using Int.natCast_modEq_iff.mpr h

namespace Alphabet

variable (A : Alphabet I l s)

theorem packet_gap_dvd (x y : I) :
    (3 : ℤ) ∣ gap 1 (A.packet 0 x y) := by
  rw [gap, A.packet_total, zero_fee, add_zero, A.packet_length, A.packet_num]
  simp only [Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,mul_one,
    second,↓reduceIte,base,pow_add (2:ℤ) (s+s)]
  have h : (3 : ℤ) ∣ 3^width l := dvd_pow_self _ (width_pos l).ne'
  apply dvd_sub _ h
  refine ⟨(2:ℤ)^(s+s)*63 - 3*(2^s*(num (A.word x) : ℤ) + 3^l*(num (A.word y) : ℤ)),?_⟩
  ring

theorem packet_gap_shift (u : Repair l) (x y : I) (z : ℤ) :
    3 * 2^(A.packet u x y).sum * z + gap 1 (A.packet u x y) ≡
      3 * 2^base s * z + gap 1 (A.packet 0 x y) -
        3 * 2^(s+s+6) * (delta (width l) u).val [ZMOD 3^(width l+1)] := by
  have ht := boost l u (base s)
  have hh := ((ht.mul_left 3).mul_right z).add
    ((ht.sub ((((second_mod u).add_right 3).mul_left (2^(s+s))).add_right
      (9 * (2^s*(num (A.word x) : ℤ) + 3^l*(num (A.word y) : ℤ))))).sub_right (3^width l))
  simp only [gap,A.packet_total,A.packet_length,A.packet_num,zero_fee,add_zero,
    Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,mul_one]
  apply hh.trans
  rw [show second (0 : Repair l) = 6 by simp [second],pow_add (2:ℤ) (s+s) 6]
  apply congrArg (· % ((3:ℤ)^(width l+1)))
  ring

end Alphabet

end Ternary.Clock
