module

public import Ternary.ScheduleGain

/-!
# Uniform peak estimate for scheduled streams, equation (12) of Clock.tex
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q β ε : ℝ}

/-- Every exponent strictly below q-1 holds simultaneously for all
admissible schedules beyond one common threshold. -/
theorem moment_bound (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hq : 1 < q) (hβ : β < q-1) :
    ∀ᶠ n : ℕ in atTop, ∀ s : S n,
      moment q (C.dist n s) ≤ (p : ℝ)^(-(β*(d*n : ℕ))) := by
  have hg := C.good_of_lt hN hq (by rw [C.exponent_eq hd hH hN hq]; exact hβ)
  obtain ⟨N,h⟩ := hg
  filter_upwards [eventually_ge_atTop N] with n hn
  intro s
  have hp := prime_real_pos p
  rw [← Real.log_le_log_iff (moment_pos (C.law hN _ _) q) (rpow_pos_of_pos hp _),
    Real.log_rpow hp, ← neg_mul]
  exact h n hn s

/-- Equation (12). The schedule and the residue are both quantified
inside the eventual assertion. The threshold depends on neither. -/
theorem peak_bound (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : S n) (z : ZMod (p^(d*n))),
      C.dist n s z ≤ (p : ℝ)^(-((1-ε)*(d*n : ℕ))) := by
  let q := 2 + ε⁻¹
  have hq : 1 < q := by unfold q; linarith only [inv_pos.mpr hε]
  have hqε : q*(1-ε) < q-1 := by
    unfold q
    linarith only [hε, inv_mul_cancel₀ hε.ne']
  filter_upwards [C.moment_bound hd hH hN hq hqε] with n hn
  intro s z
  have ha := C.law hN n s
  have hp := prime_real_pos p
  have hz : C.dist n s z ^ q ≤ moment q (C.dist n s) :=
    single_le_sum (f := fun x => C.dist n s x ^ q)
      (fun x _ => rpow_nonneg (ha.nonneg x) _) (mem_univ z)
  apply (Real.rpow_le_rpow_iff (ha.nonneg z) (rpow_nonneg hp.le _)
    (zero_lt_one.trans hq)).mp
  rw [← Real.rpow_mul hp.le]
  have he : -((1-ε)*(d*n : ℕ))*q = -(q*(1-ε)*(d*n : ℕ)) := by ring
  rw [he]
  exact hz.trans (hn s)

omit [Fact p.Prime] in
/-- Exact atom probability as a count of input words divided by N^n. -/
theorem dist_eq_count (n : ℕ) (s : S n) (z : ZMod (p^(d*n))) :
    C.dist n s z =
      ((univ.filter (fun x => C.code n s x = z)).card : ℝ) /
        (Fintype.card I : ℝ)^n := by
  simp only [dist, push, iid, prod_const, card_univ, Fintype.card_fin,
    ← sum_filter, sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

/-- A version of (12) with no probability definitions on either side. -/
theorem count_bound (hd : 0 < d) (hH : 0 < H) (hN : p^d < Fintype.card I)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : S n) (z : ZMod (p^(d*n))),
      ((univ.filter (fun x => C.code n s x = z)).card : ℝ) ≤
        (p : ℝ)^(-((1-ε)*(d*n : ℕ))) * (Fintype.card I : ℝ)^n := by
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hN)
  filter_upwards [C.peak_bound hd hH hN hε] with n hn
  intro s z
  rw [← div_le_iff₀ (pow_pos hI n), ← C.dist_eq_count]
  exact hn s z

end Ternary.ModBlock.ScheduledCode
