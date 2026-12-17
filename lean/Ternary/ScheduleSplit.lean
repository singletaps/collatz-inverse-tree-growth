module

public import Ternary.ScheduleEnvelope

/-!
# Finite comparison between separated prefix laws and fresh suffixes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q ω A : ℝ}

/-- Injectivity preserves the power sum, even when some inputs have mass zero. -/
theorem injective_moment {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {w : X → ℝ} (hw : Law w) (hq : 1 < q) {f : X → Y} (hf : Function.Injective f) :
    moment q (push f w) = moment q w := by
  have h := separated_charge hw.nonneg hq hf
  simpa only [hw.total, Real.one_rpow, one_mul, div_one] using h

theorem input_moment (hN : p^d < Fintype.card I) (hq : 1 < q) (n : ℕ) :
    moment q (iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n) ≤
      (p : ℝ)^(-((q-1)*(d*n : ℕ))) := by
  let N := (Fintype.card I : ℝ)
  have hn : 0 < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hN)
  have h1 : moment q (fun _ : I => N⁻¹) = N^(1-q) := by
    rw [moment, sum_const, card_univ, nsmul_eq_mul, Real.inv_rpow hn.le,
      Real.rpow_sub hn, Real.rpow_one, div_eq_mul_inv]
  rw [iid_moment (uniform_law hN), h1]
  have hp' := prime_real_pos p
  have hN' : (p : ℝ)^d ≤ N := by unfold N; exact_mod_cast hN.le
  have he := Real.rpow_le_rpow_of_nonpos (pow_pos hp' d) hN' (sub_nonpos.mpr hq.le)
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) he n
  rw [← Real.rpow_natCast_mul hp'.le, ← Real.rpow_mul_natCast hp'.le] at h
  push_cast
  convert h using 2
  ring

/-- Aggregate the suffix law B translated by the conditional offset. -/
def combined {Y G : Type*} [Fintype G] [AddCommGroup G]
    (J : Y × G → ℝ) (B : G → ℝ) (v : Y × G) : ℝ :=
  ∑ t, J (v.1,t) * B (v.2 - t)

/-- Each conditional offset distribution is either flat enough for the
uniform gain A or has a large atom paid for by its own power sum. -/
theorem combined_bound {Y : Type*} [Fintype Y] {k : ℕ}
    {J : Y × ZMod (p^k) → ℝ} {B : ZMod (p^k) → ℝ}
    (hJ : Law J) (hB : Law B) (hq : 1 < q) (hA : 0 ≤ A)
    (hf : ∀ b : ZMod (p^k) → ℝ, Law b → (∀ t, b t ≤ (p : ℝ)^(-(ω*k))) →
      moment q (convolve B b) ≤ A) :
    moment q (combined J B) ≤ A * moment q (left J) +
      moment q B * (p : ℝ)^(q*ω*k) * moment q J := by
  let R := (p : ℝ)^(q*ω*k)
  have hR : 0 ≤ R := rpow_nonneg (prime_real_pos p).le _
  have hZ := moment_pos hB q
  have hpt (y : Y) : ∑ z, combined J B (y,z) ^ q ≤
      A * (left J y)^q + moment q B * R * (∑ t, J (y,t)^q) := by
    let w := left J y
    rcases (hJ.left.nonneg y).eq_or_lt with hw | hw
    · have hz (t) : J (y,t) = 0 := by
        exact (sum_eq_zero_iff_of_nonneg (fun i _ => hJ.nonneg (y,i))).mp
          hw.symm t (mem_univ _)
      simp [combined, hz, ← hw, Real.zero_rpow (by linarith : q ≠ 0)]
    · let b := fun t => J (y,t) / w
      have hb : Law b := by
        refine ⟨fun i => div_nonneg (hJ.nonneg _) hw.le, ?_⟩
        simp only [b, div_eq_mul_inv, ← sum_mul]
        exact mul_inv_cancel₀ hw.ne'
      have hmul (t) : w * b t = J (y,t) := mul_div_cancel₀ _ hw.ne'
      have hc : Law (convolve B b) := hB.convolve hb
      have hrow (z) : combined J B (y,z) = w * convolve B b z := by
        unfold combined convolve left
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        change J (y,t) * B (z-t) = w * (B (z-t) * b t)
        rw [← hmul]
        ring
      have hcharge : w^q * moment q b = ∑ t, J (y,t)^q := by
        rw [moment, mul_sum]
        apply sum_congr rfl
        intro t _
        rw [← Real.mul_rpow hw.le (hb.nonneg t), hmul]
      have hsum : ∑ z, combined J B (y,z)^q = w^q * moment q (convolve B b) := by
        rw [moment, mul_sum]
        apply sum_congr rfl
        intro z _
        rw [hrow, Real.mul_rpow hw.le (hc.nonneg _)]
      rw [hsum, ← hcharge]
      change w^q * _ ≤ A * w^q + _
      have hwq : 0 ≤ w^q := rpow_nonneg hw.le _
      by_cases hcap : ∀ t, b t ≤ (p : ℝ)^(-(ω*k))
      · have h := mul_le_mul_of_nonneg_left (hf b hb hcap) hwq
        rw [mul_comm _ A] at h
        exact h.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hZ.le hR)
          (mul_nonneg hwq (moment_pos hb q).le)))
      · have hh : 1 ≤ R * moment q b := heavy_charge hb hq hcap
        have hg := gibbs_nonneg hB hb hq
        have hc' := moment_pos hc q
        rw [Real.log_div hZ.ne' hc'.ne', sub_nonneg] at hg
        have hl := mul_le_mul_of_nonneg_left ((Real.log_le_log_iff hc' hZ).mp hg) hwq
        have hm := mul_le_mul_of_nonneg_left hh (mul_nonneg hwq hZ.le)
        linarith only [hl, hm, mul_nonneg hA hwq]
  rw [moment, Fintype.sum_prod_type]
  refine (sum_le_sum (s := univ) (fun y _ => hpt y)).trans_eq ?_
  have he : moment q J = ∑ y, ∑ t, J (y,t)^q := Fintype.sum_prod_type _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, he]
  rfl

variable {C} {s : S (n+m)} (R : C.Cut s)

/-- Prefix residue and offset on the same word sample. -/
def Cut.J : ZMod (p^(d*n)) × ZMod (p^(d*m)) → ℝ :=
  push (pair (C.code n R.first) R.offset) (iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n)

/-- The fresh law after the fixed unit change of coordinates. -/
def Cut.B (x : ZMod (p^(d*m))) : ℝ := C.dist m R.last (R.unit.val*x)

theorem Cut.output :
    push (pair (low (d*n)) (block (d*n) (d*m))) (C.dist (n+m) s) =
      combined R.J R.B := by
  funext t
  obtain ⟨y,z⟩ := t
  rw [R.joint le_rfl]
  have he := push_sum (pair (C.code n R.first) R.offset)
    (iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n)
    (fun t => if t.1 = y then R.B (z - t.2) else 0)
  rw [Fintype.sum_prod_type] at he
  simp only [pair, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] at he
  simp only [low_self]
  exact he.symm

/-- Uniform finite comparison at a separating depth. -/
theorem Cut.moment_estimate (hN : p^d < Fintype.card I) (hq : 1 < q) (hm : m = H*n)
    (hA : 0 ≤ A) (hf : ∀ b : ZMod (p^(d*m)) → ℝ, Law b →
      (∀ t, b t ≤ (p : ℝ)^(-(ω*(d*m : ℕ)))) → moment q (convolve R.B b) ≤ A) :
    moment q (C.dist (n+m) s) ≤ A * moment q (C.dist n R.first) +
      moment q (C.dist m R.last) * (p : ℝ)^(q*ω*(d*m : ℕ)) *
        (p : ℝ)^(-((q-1)*(d*n : ℕ))) := by
  have hJ : Law R.J := (iid_law (uniform_law hN) n).push _
  have hB : Law R.B :=
    ⟨fun _ => (C.law hN m R.last).nonneg _,
      (Equiv.sum_comp (Units.mulLeft R.unit) _).trans (C.law hN m R.last).total⟩
  have hl : left R.J = C.dist n R.first := left_push _ _ _
  have he : moment q R.B = moment q (C.dist m R.last) :=
    Equiv.sum_comp (Units.mulLeft R.unit) (fun x => C.dist m R.last x ^ q)
  have hI : Function.Injective
      (pair (low (d*n)) (block (d*n) (d*m)) : ZMod (p^(d*(n+m))) → _) := by
    intro x y h
    have hu := (low_split (d*n) (d*m) x y).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    rw [← Nat.mul_add, low_self, low_self] at hu
    exact hu
  have hj : moment q R.J ≤ (p : ℝ)^(-((q-1)*(d*n : ℕ))) :=
    (injective_moment (iid_law (uniform_law hN) n) hq (R.separated hm)).le.trans
      (input_moment hN hq n)
  rw [← injective_moment (C.law hN (n+m) s) hq hI, R.output]
  have hu := combined_bound hJ hB hq hA hf
  rw [hl, he] at hu
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hj
    (mul_nonneg (moment_pos (C.law hN m R.last) q).le (rpow_nonneg (prime_real_pos p).le _))))

end Ternary.ModBlock.ScheduledCode
