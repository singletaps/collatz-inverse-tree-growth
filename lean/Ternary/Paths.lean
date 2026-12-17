module

public import Ternary.Words

/-!
# Positive odd paths and ternary cylinders

Here `w` lists valuations in forward time. The equation `2^e * y = 3*x+1`
with `y` odd forces the valuation to be exactly `e`, including at the final step.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Words

/-- A genuine odd-to-odd Syracuse path. -/
inductive Path : List ℕ → ℕ → ℕ → Prop where
  | nil {x} (odd : Odd x) : Path [] x x
  | cons {w e x y t} (pos : 0 < e) (odd : Odd x)
      (step : 2 ^ e * y = 3 * x + 1) (tail : Path w y t) :
      Path (e :: w) x t

variable {w u v : List ℕ} {x t y a : ℕ}

theorem Path.odd (h : Path w x t) : Odd x := by
  cases h with
  | nil p => exact p
  | cons _ p _ _ => exact p

theorem Path.valid (h : Path w x t) : Valid w := by
  induction h with
  | nil => simp [Valid]
  | cons p _ _ _ ih => exact valid_cons.mpr ⟨p, ih⟩

theorem Path.append (h : Path u x y) (h' : Path v y t) : Path (u ++ v) x t := by
  induction h with
  | nil => exact h'
  | cons p hx hxy _ ih => exact .cons p hx hxy (ih h')

/-- The affine identity (17) over the naturals. -/
theorem Path.affine (h : Path w x t) :
    2 ^ w.sum * t = 3 ^ w.length * x + num w := by
  induction h with
  | nil => simp
  | @cons w e x y t _ _ hxy _ ih =>
    rw [List.sum_cons, List.length_cons, num_cons, pow_add, mul_assoc, ih, pow_succ]
    calc
      _ = 3 ^ w.length * (2 ^ e * y) + 2 ^ e * num w := by ring
      _ = _ := by rw [hxy]; ring

theorem Path.unique_source (hu : Path w x t) (hv : Path w y t) :
    x = y :=
  Nat.mul_left_cancel (by positivity) (Nat.add_right_cancel (hu.affine.symm.trans hv.affine))

theorem Path.unique_word (hu : Path u x t) {z : ℕ} (hv : Path v x z)
    (hl : u.length = v.length) : u = v ∧ t = z := by
  induction hu generalizing v with
  | nil =>
    cases hv with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp at hl
  | @cons w e x y t _ _ hxy hp ih =>
    cases hv with
    | nil => simp at hl
    | @cons w' e' _ y' _ _ _ hxy' hp' =>
      have he : e = e' := by
        have h₁ : 2 ^ e ∣ 2 ^ e' * y' := by rw [hxy', ← hxy]; exact dvd_mul_right _ _
        have h₂ : 2 ^ e' ∣ 2 ^ e * y := by rw [hxy, ← hxy']; exact dvd_mul_right _ _
        have p := ((Nat.coprime_two_left.mpr hp'.odd).pow_left e).dvd_of_dvd_mul_right h₁
        have q := ((Nat.coprime_two_left.mpr hp.odd).pow_left e').dvd_of_dvd_mul_right h₂
        exact le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp p)
          ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp q)
      subst e'
      have hy : y = y' := Nat.mul_left_cancel (by positivity) (hxy.trans hxy'.symm)
      subst y'
      obtain ⟨hh, ht⟩ := ih hp' (Nat.succ.inj hl)
      exact ⟨congrArg (List.cons e) hh, ht⟩

theorem residue_iff (w : List ℕ) (m t : ℕ) :
    residue m w = (t : ZMod (3 ^ m)) ↔ 2 ^ w.sum * t ≡ num w [MOD 3 ^ m] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  constructor
  · intro e
    rw [← e, mul_comm, residue_clear]
  · intro e
    apply (unit_two m w.sum).mul_right_cancel
    rw [residue_clear, ← e, mul_comm]

theorem Path.residue_eq (h : Path w x t) :
    residue w.length w = (t : ZMod (3 ^ w.length)) := by
  rw [residue_iff, h.affine]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).add_right _ |>.trans
    (by rw [zero_add])

private theorem inverse_exists (ha : 0 < a) (ht : Odd t)
    (hc : 2 ^ a * t ≡ 1 [MOD 3]) :
    ∃ y, Odd y ∧ 2 ^ a * t = 3 * y + 1 := by
  have ht' : t % 2 = 1 := Nat.odd_iff.mp ht
  have he : 2 ∣ 2 ^ a * t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a ≠ 0)) _
  have hp := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n := a)) (show 0 < t by omega)
  change (2 ^ a * t) % 3 = 1 % 3 at hc
  refine ⟨(2 ^ a * t)/3, Nat.odd_iff.mpr ?_, ?_⟩ <;> omega

/-- The target congruence suffices for all the divisions along the actual path. -/
theorem path_of_modEq (hw : Valid w) (ht : Odd t)
    (hc : 2 ^ w.sum * t ≡ num w [MOD 3 ^ w.length]) : ∃ x, Path w x t := by
  induction w using List.reverseRecOn generalizing t with
  | nil => exact ⟨t, .nil ht⟩
  | append_singleton w a ih =>
    have hwa : Valid w ∧ 0 < a :=
      ⟨fun e he => hw e (List.mem_append_left _ he), hw a (by simp)⟩
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, List.length_append,
      List.length_cons, List.length_nil, num_append, num_cons, num_nil, mul_zero,
      pow_zero, zero_add, mul_one, pow_one, pow_add] at hc
    rw [mul_assoc, mul_comm (3 ^ w.length)] at hc
    have h3 := hc.of_mul_right (3 ^ w.length)
    have h4 : 2 ^ w.sum * (2 ^ a * t) ≡ 2 ^ w.sum * 1 [MOD 3] := by
      rw [mul_one]
      exact h3.trans (by simp [Nat.ModEq])
    have cop : Nat.Coprime 3 (2 ^ w.sum) := (by decide : Nat.Coprime 3 2).pow_right _
    obtain ⟨y,hy,eq⟩ := inverse_exists hwa.2 ht (h4.cancel_left_of_coprime cop)
    rw [eq, mul_add, mul_one, add_comm (2 ^ w.sum * _), ← mul_assoc,
      mul_comm (2 ^ w.sum) 3, mul_assoc] at hc
    have h5 := (hc.add_left_cancel' _).mul_left_cancel' (by decide : 3 ≠ 0)
    obtain ⟨x,hx⟩ := ih hwa.1 hy h5
    exact ⟨x,hx.append (.cons hwa.2 hy eq (.nil ht))⟩

/-- Full existence and uniqueness for a positive odd target. -/
theorem path_iff (hw : Valid w) (ht : Odd t) :
    (∃! x, Path w x t) ↔ residue w.length w = (t : ZMod (3 ^ w.length)) := by
  constructor
  · rintro ⟨x,hx,_⟩
    exact hx.residue_eq
  · intro h
    obtain ⟨x,hx⟩ := path_of_modEq hw ht ((residue_iff ..).mp h)
    exact ⟨x,hx,fun _ hy => hy.unique_source hx⟩

end Ternary.Words
