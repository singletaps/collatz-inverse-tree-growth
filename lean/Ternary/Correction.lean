module

public import Ternary.Mean

/-!
# Arithmetic of the two reserved letters

This file proves the order formula and the block correction used in (13)--(15)
of `Clock.tex`. We represent fractions by clearing a common denominator.
No large fixed power of three has to be evaluated.
-/

@[expose] public section

set_option autoImplicit false

namespace Ternary.Clock

private theorem expand_four (e : ℕ) : ∃ k, 4 ^ e = 1 + 3 * k := by
  induction e with
  | zero => exact ⟨0,rfl⟩
  | succ e ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨1 + 4 * k,?_⟩
    rw [pow_succ,h]
    ring

private theorem mod_nine {e : ℕ} (h : 4 ^ e ≡ 1 [MOD 9]) : 3 ∣ e := by
  have h' := (show 4 ^ 3 ≡ 1 [MOD 9] by decide).pow (e / 3)
  rw [← pow_mul, one_pow] at h'
  have he : 4 ^ (e % 3) ≡ 1 [MOD 9] := by
    have ht := h'.mul_left (4 ^ (e % 3))
    rw [← pow_add, Nat.mod_add_div, mul_one] at ht
    exact ht.symm.trans h
  rcases show e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 by omega with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1] at he
    exact False.elim ((by decide : ¬ 4 ^ 1 ≡ 1 [MOD 9]) he)
  · rw [h2] at he
    exact False.elim ((by decide : ¬ 4 ^ 2 ≡ 1 [MOD 9]) he)

private theorem step (L u : ℕ) :
    4 ^ (3 * u) ≡ 1 [MOD 3 ^ (L + 2)] ↔ 4 ^ u ≡ 1 [MOD 3 ^ (L + 1)] := by
  obtain ⟨k,hk⟩ := expand_four u
  have hc : Nat.Coprime (3 ^ (L + 1)) (1 + 3 * k + 3 * k ^ 2) := by
    apply Nat.Coprime.pow_left
    rw [show 1 + 3 * k + 3 * k ^ 2 = (k + k ^ 2) * 3 + 1 by ring]
    simp
  have eq : 4 ^ (3 * u) = 1 + 3 * (3 * k * (1 + 3 * k + 3 * k ^ 2)) := by
    rw [mul_comm 3 u, pow_mul, hk]
    ring
  rw [eq, hk, Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left,
    Nat.ModEq.comm, Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel_left, pow_succ' 3 (L+1),
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
  exact ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-- The exact order of four modulo `3^(L+1)` is `3^L`. -/
theorem order_four (L e : ℕ) :
    4 ^ e ≡ 1 [MOD 3 ^ (L + 1)] ↔ 3 ^ L ∣ e := by
  induction L generalizing e with
  | zero =>
    obtain ⟨k,hk⟩ := expand_four e
    simp [hk, Nat.ModEq]
  | succ L ih =>
    constructor
    · intro h
      have h9 := h.of_dvd (show 9 ∣ 3 ^ (L + 2) from pow_dvd_pow 3 (by omega : 2 ≤ L + 2))
      obtain ⟨u,rfl⟩ := mod_nine h9
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
      exact (ih u).mp ((step L u).mp h)
    · intro h
      obtain ⟨u,rfl⟩ := dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero L)) h
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)] at h
      exact (step L u).mpr ((ih u).mpr h)

theorem same_multiplier (L c : ℕ) :
    2 ^ (c + 2 * 3 ^ L) ≡ 2 ^ c [MOD 3 ^ (L + 1)] := by
  rw [pow_add 2 c, pow_mul 2, show 2 ^ 2 = (4 : ℕ) from rfl]
  simpa only [mul_one] using ((order_four L (3 ^ L)).mpr (dvd_refl _)).mul_left (2 ^ c)

/-- The canonical digit block `(4^(-u)-1)/3` modulo `3^L`. -/
def delta (L : ℕ) (u : Fin (3 ^ L)) : Fin (3 ^ L) :=
  ⟨((4 ^ (3 ^ L - u.val) - 1) / 3) % 3 ^ L, Nat.mod_lt _ (by positivity)⟩

/-- Specification after clearing the denominator in (15). -/
theorem delta_spec (L : ℕ) (u : Fin (3 ^ L)) :
    4 ^ u.val * (1 + 3 * (delta L u).val) ≡ 1 [MOD 3 ^ (L + 1)] := by
  obtain ⟨k,hk⟩ := expand_four (3 ^ L - u.val)
  have hv : (delta L u).val ≡ k [MOD 3 ^ L] := by
    simp [delta,hk,Nat.ModEq]
  have h := ((hv.mul_left' 3).add_left 1).mul_left (4 ^ u.val)
  rw [← hk, ← pow_add, Nat.add_sub_of_le u.isLt.le, ← pow_succ'] at h
  exact h.trans ((order_four L _).mpr (dvd_refl _))

private theorem eq_of_le {L : ℕ} {i j : Fin (3 ^ L)} (hle : i ≤ j)
    (h : delta L i = delta L j) : i = j := by
  have hi := (delta_spec L i).mul_left (4 ^ (j.val - i.val))
  rw [h, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_one] at hi
  have hd := (order_four L _).mp (hi.symm.trans (delta_spec L j))
  have hl : j.val - i.val < 3 ^ L := (Nat.sub_le _ _).trans_lt j.isLt
  have hh : j.val - i.val = 0 := by
    by_contra hn
    exact hl.not_ge (Nat.le_of_dvd (by omega) hd)
  exact Fin.ext (by change i.val ≤ j.val at hle; omega)

/-- Each missed block has exactly one correction. -/
theorem delta_bijective (L : ℕ) : Function.Bijective (delta L) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j h
  rcases le_total i j with h' | h'
  · exact eq_of_le h' h
  · exact (eq_of_le h' h.symm).symm

/-- The actual correction after scaling by a dyadic unit and translating. -/
theorem unique_correction (L s : ℕ) (a b : ZMod (3 ^ L)) :
    ∃! u : Fin (3 ^ L), a + (↑(2 ^ s : ℕ) : ZMod (3 ^ L))⁻¹ * ↑(delta L u).val = b := by
  let c := (↑(2 ^ s : ℕ) : ZMod (3 ^ L))
  have hc : c⁻¹ * c = 1 := ZMod.inv_mul_of_unit _ (Ternary.Words.unit_two _ _)
  have hd : c * c⁻¹ = 1 := by rw [mul_comm, hc]
  let z := c * (b - a)
  obtain ⟨u,hu⟩ := (delta_bijective L).surjective ⟨z.val,ZMod.val_lt z⟩
  have he : (↑(delta L u).val : ZMod (3 ^ L)) = z := by
    rw [hu]
    exact ZMod.natCast_zmod_val _
  refine ⟨u,?_,?_⟩
  · change a + c⁻¹ * _ = b
    rw [he, show z = c * (b-a) from rfl, ← mul_assoc, hc, one_mul]
    rw [add_comm, sub_add_cancel]
  · intro v hv
    change a + c⁻¹ * _ = b at hv
    have ht : c⁻¹ * (↑(delta L v).val : ZMod (3 ^ L)) = b - a := by
      rw [← hv, add_comm a, add_sub_cancel_right]
    have hx := congrArg (fun x => c * x) ht
    simp only [← mul_assoc, hd, one_mul] at hx
    apply (delta_bijective L).injective
    apply Fin.ext
    have hx' : (↑(delta L v).val : ZMod (3 ^ L)) = ↑(delta L u).val := hx.trans he.symm
    exact ((ZMod.natCast_eq_natCast_iff ..).mp hx').eq_of_lt_of_lt
      (delta L v).isLt (delta L u).isLt

end Ternary.Clock
