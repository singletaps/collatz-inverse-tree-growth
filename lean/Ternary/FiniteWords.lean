module

public import Ternary.Peak

/-!
# A finite-alphabet interface for the word argument

A prefix gives its low residue, a label, an offset in the high ring, and
a unit shared by that label and residue. The iid word probabilities are
constructed here. The affine identity and separation remain hypotheses.
-/

@[expose] public section

noncomputable section

namespace Ternary.ModBlock
open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {weights : I → ℝ} {q : ℝ}
  {p n m r K L : ℕ} [Fact p.Prime] {ν : Family p}

/-- Probability mass for a length-n word. -/
def iid (weights : I → ℝ) (n : ℕ) (v : Fin n → I) : ℝ :=
  ∏ j, weights (v j)

theorem iid_law (hw : Law weights) (n : ℕ) : Law (iid weights n) where
  nonneg _ := prod_nonneg fun _ _ => hw.nonneg _
  total := by
    unfold iid
    rw [← Fintype.prod_sum (fun _ : Fin n => weights)]
    simp [hw.total]

theorem iid_moment (hw : Law weights) (n : ℕ) (q : ℝ) :
    moment q (iid weights n) = moment q weights ^ n := by
  have he (v : Fin n → I) : iid weights n v ^ q = ∏ j, weights (v j)^q :=
    (Real.finsetProd_rpow univ _ (fun _ _ => hw.nonneg _) q).symm
  simp only [moment, he]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun i => weights i ^ q)]
  simp

/-- The label can encode the total exponent of the prefix. -/
structure AffineStep (weights : I → ℝ) (ν : Family p) (n m r : ℕ) where
  y : (Fin n → I) → ZMod (p^n)
  label : (Fin n → I) → Fin r
  offset : (Fin n → I) → ZMod (p^m)
  unit : ZMod (p^n) × Fin r → (ZMod (p^m))ˣ
  low_law : push y (iid weights n) = ν n
  high_law : ∀ a z, push (splitEquiv p n m) (ν (n+m)) (a,z) =
    ∑ i, ∑ x, push (pair (pair y label) offset) (iid weights n) ((a,i),x) *
      ν m ((unit (a,i)).val * (z-x))

namespace AffineStep

variable (S : AffineStep weights ν n m r)

/-- Joint distribution of the prefix class and its high offset. -/
def J := push (pair (pair S.y S.label) S.offset) (iid weights n)

/-- Mass of a single class. -/
def mass := push (pair S.y S.label) (iid weights n)

theorem joint_law (hw : Law weights) : Law S.J := (iid_law hw n).push _

theorem mass_law (hw : Law weights) : Law S.mass := (iid_law hw n).push _

theorem mass_sum (a : ZMod (p^n)) : ∑ i, S.mass (a,i) = ν n a := by
  change left (push (pair S.y S.label) (iid weights n)) a = _
  rw [left_push, S.low_law]

theorem joint_sum (s : ZMod (p^n) × Fin r) : ∑ x, S.J (s,x) = S.mass s := by
  change left (push (pair (pair S.y S.label) S.offset) (iid weights n)) s = _
  rw [left_push]
  rfl

include S in
theorem local_bound (hw : Law weights) (ha : Law (ν m)) (hq : 1 < q)
    (hc : push (low n) (ν (n+m)) = ν n) (a : ZMod (p^n)) (h : 0 < ν n a) :
    moment q (cond (ν (n+m)) (low n) (block n m) a) ≤ moment q (ν m) := by
  let w := fun i : Fin r × ZMod (p^m) => S.J ((a,i.1),i.2) / ν n a
  let e := fun i : Fin r × ZMod (p^m) =>
    (Equiv.addRight (-i.2)).trans (Units.mulLeft (S.unit (a,i.1)))
  have ht : Law w := by
    refine ⟨fun i => div_nonneg ((S.joint_law hw).nonneg _) h.le, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [w, div_eq_mul_inv, ← sum_mul, S.joint_sum, S.mass_sum,
      mul_inv_cancel₀ h.ne']
  have he : cond (ν (n+m)) (low n) (block n m) a =
      fun z => ∑ i, w i * ν m (e i z) := by
    funext z
    rw [cond, hc, Fintype.sum_prod_type]
    change push (splitEquiv p n m) (ν (n+m)) (a,z) / ν n a = _
    rw [S.high_law]
    simp only [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    change S.J ((a,i),x) * ν m ((S.unit (a,i)).val * (z-x)) * (ν n a)⁻¹ =
      (S.J ((a,i),x) / ν n a) * ν m ((S.unit (a,i)).val * (z + -x))
    rw [sub_eq_add_neg]
    ring
  rw [he]
  exact mixture_of_permutations ha hq ht e

/-- Conditional offset law. The fallback on empty groups has no effect
on either the recombined distribution or the q-power charge. -/
def noise (s : ZMod (p^n) × Fin r) (x : ZMod (p^m)) : ℝ :=
  if 0 < S.mass s then S.J (s,x) / S.mass s else ν m x

theorem noise_law (hw : Law weights) (ha : Law (ν m)) (s : ZMod (p^n) × Fin r) :
    Law (S.noise s) := by
  by_cases h : 0 < S.mass s
  · have he : S.noise s =
        cond (iid weights n) (pair S.y S.label) S.offset s := by
      funext x
      simp only [noise, h, ite_true]
      rfl
    rw [he]
    exact (iid_law hw n).cond _ _ h
  · simpa only [show S.noise s = ν m by funext x; simp [noise, h]] using ha

theorem mass_noise (hw : Law weights) (s : ZMod (p^n) × Fin r) (x : ZMod (p^m)) :
    S.mass s * S.noise s x = S.J (s,x) := by
  rcases ((S.mass_law hw).nonneg s).eq_or_lt with hs | hs
  · have hz := S.joint_sum s
    rw [← hs] at hz
    rw [← hs, zero_mul]
    exact ((sum_eq_zero_iff_of_nonneg (fun i _ =>
      (S.joint_law hw).nonneg (s,i))).mp hz x (mem_univ _)).symm
  · simp only [noise, hs, ite_true, mul_div_cancel₀ _ hs.ne']

/-- Injectivity of the triple (residue, label, offset) preserves precisely
the unmerged iid power sum, irrespective of zero-probability words. -/
theorem joint_moment (hw : Law weights) (hq : 1 < q)
    (hinj : Function.Injective (pair (pair S.y S.label) S.offset)) :
    moment q S.J = moment q weights ^ n := by
  have h := separated_charge (iid_law hw n).nonneg hq hinj
  rw [(iid_law hw n).total, Real.one_rpow, one_mul, iid_moment hw] at h
  simpa only [div_one, J] using h

theorem grouped (hw : Law weights) (ha : Law (ν m)) (hq : 1 < q)
    (hinj : Function.Injective (pair (pair S.y S.label) S.offset)) :
    Grouped ν q n m r (2 * moment q weights ^ n) := by
  let f := fun (s : ZMod (p^n) × Fin r) (x : ZMod (p^m)) => ν m ((S.unit s).val*x)
  let P := fun s => convolve (f s) (S.noise s)
  have hf (s) : Law (f s) :=
    ⟨fun _ => ha.nonneg _, (Equiv.sum_comp (Units.mulLeft (S.unit s)) (ν m)).trans ha.total⟩
  refine ⟨fun a i => S.mass (a,i), fun a i => P (a,i),
    fun a i => moment q (S.noise (a,i)), fun _ _ => (S.mass_law hw).nonneg _,
    S.mass_sum, fun _ _ => (hf _).convolve (S.noise_law hw ha _), ?_, ?_, ?_⟩
  · intro a i
    right
    refine ⟨S.noise (a,i), S.unit (a,i), 0, S.noise_law hw ha _, ?_, rfl⟩
    simp only [add_zero]
    rfl
  · intro a z
    rw [S.high_law]
    apply sum_congr rfl
    intro i _
    unfold P convolve left
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    change S.J ((a,i),x) * f (a,i) (z-x) =
      S.mass (a,i) * (f (a,i) (z-x) * S.noise (a,i) x)
    rw [← S.mass_noise hw]
    ring
  · have hpt (s : ZMod (p^n) × Fin r) :
        S.mass s ^ q * moment q (S.noise s) = ∑ x, S.J (s,x) ^ q := by
      rw [moment, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← S.mass_noise hw, Real.mul_rpow ((S.mass_law hw).nonneg _)
        ((S.noise_law hw ha _).nonneg _)]
    have h := S.joint_moment hw hq hinj
    rw [moment, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simp only [hpt]
    exact h.le.trans (le_mul_of_one_le_left (pow_nonneg (moment_pos hw q).le _) (by norm_num))

end AffineStep

end Ternary.ModBlock
