module

public import Ternary.Mixtures

/-!
# Grouped convolution estimates

These statements concern a finite decomposition, the probabilistic input
to Theorem 5. They do not assume any particular realization of the groups.
-/

@[expose] public section

noncomputable section

namespace Ternary.ModBlock
open Finset Real

variable {p n m r : ℕ} [Fact p.Prime] {ν : Family p} {q ω F R : ℝ}

/-- Either a general tail group, charged its full weight, or an affine
convolution group charged the power sum of its conditional offsets. -/
def Component (ν : Family p) (q : ℝ) (m : ℕ) (P : ZMod (p^m) → ℝ) (E : ℝ) : Prop :=
  (E = 1 ∧ moment q P ≤ moment q (ν m)) ∨
    ∃ (ρ : ZMod (p^m) → ℝ) (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
    Law ρ ∧ P = convolve (fun x => ν m (u.val*x + v)) ρ ∧ E = moment q ρ

/-- The depth n+m law split into rows by its first n digits and then into
r groups per row. The number R bounds the q-power mass of offsets before
normalization, charging a tail group by the q-power of its entire mass. -/
def Grouped (ν : Family p) (q : ℝ) (n m r : ℕ) (R : ℝ) : Prop :=
  ∃ (w : ZMod (p^n) → Fin r → ℝ) (P : ZMod (p^n) → Fin r → ZMod (p^m) → ℝ)
    (E : ZMod (p^n) → Fin r → ℝ),
    (∀ y i, 0 ≤ w y i) ∧ (∀ y, ∑ i, w y i = ν n y) ∧
    (∀ y i, Law (P y i)) ∧
    (∀ y i, Component ν q m (P y i) (E y i)) ∧
    (∀ y z, push (splitEquiv p n m) (ν (n+m)) (y,z) = ∑ i, w y i * P y i z) ∧
    (∑ y, ∑ i, (w y i)^q * E y i) ≤ R

/-- A large atom forces a matching lower bound on the q-power sum.
This gives the heavy-group charge in (15) without choosing maximizers. -/
theorem heavy_charge {ρ : ZMod (p^m) → ℝ} (hρ : Law ρ) (hq : 1 < q)
    (h : ¬∀ y, ρ y ≤ (p : ℝ) ^ (-(ω*m))) :
    1 ≤ (p : ℝ) ^ (q*ω*m) * moment q ρ := by
  push Not at h
  obtain ⟨y,hy⟩ := h
  have hp := prime_real_pos p
  have hl : ((p : ℝ) ^ (-(ω*m))) ^ q ≤ moment q ρ :=
    (rpow_le_rpow (rpow_nonneg hp.le _) hy.le (zero_lt_one.trans hq).le).trans
      (single_le_sum (f := fun x => ρ x ^ q)
        (fun x _ => rpow_nonneg (hρ.nonneg x) _) (mem_univ y))
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (rpow_nonneg hp.le (q*ω*m)))
  rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp,
    show q*ω*m + -(ω*m)*q = 0 by ring, Real.rpow_zero]

/-- A uniform flattening factor at one specified depth. -/
def FlatAt (ν : Family p) (q ω F : ℝ) (m : ℕ) : Prop :=
  ∀ (b : ZMod (p^m) → ℝ) (u : (ZMod (p^m))ˣ) (v : ZMod (p^m)),
    Law b → (∀ y, b y ≤ (p : ℝ) ^ (-(ω*m))) →
    moment q (convolve (fun x => ν m (u.val*x+v)) b) ≤ F * moment q (ν m)

theorem Component.bound (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω) (hF : 0 ≤ F)
    (hf : FlatAt ν q ω F m) {P : ZMod (p^m) → ℝ} {E : ℝ} (h : Component ν q m P E) :
    moment q P ≤ (F + (p : ℝ) ^ (q*ω*m) * E) * moment q (ν m) := by
  have hz := moment_pos (T.law m) q
  have hp := prime_real_pos p
  rcases h with ⟨rfl, ht⟩ | ⟨ρ,u,v,hρ,rfl,rfl⟩
  · rw [mul_one]
    have h1 : 1 ≤ (p : ℝ) ^ (q*ω*m) :=
      one_le_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
        (mul_nonneg (mul_pos (zero_lt_one.trans hq) hω).le (Nat.cast_nonneg m))
    exact ht.trans (le_mul_of_one_le_left hz.le (h1.trans (le_add_of_nonneg_left hF)))
  · by_cases hc : ∀ y, ρ y ≤ (p : ℝ) ^ (-(ω*m))
    · exact (hf ρ u v hρ hc).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (rpow_nonneg hp.le _) (moment_pos hρ q).le)) hz.le)
    · have hb := heavy_charge hρ hq hc
      refine le_trans ?_ (le_mul_of_one_le_left hz.le
        (hb.trans (le_add_of_nonneg_left hF)))
      rw [affine_moment]
      let b := ρ ∘ (Units.mulLeft u).symm
      have hB : Law b := ⟨fun _ => hρ.nonneg _, (Equiv.sum_comp _ ρ).trans hρ.total⟩
      have hg := gibbs_nonneg (T.law m) hB hq
      have hc' := moment_pos ((T.law m).convolve hB) q
      rw [Real.log_div hz.ne' hc'.ne', sub_nonneg] at hg
      exact (Real.log_le_log_iff hc' hz).mp hg

/-- Quantitative recombination, including the possible tail groups. -/
theorem Grouped.bound (T : Tower ν q) (hq : 1 < q) (hω : 0 < ω) (hF : 0 ≤ F)
    (hf : FlatAt ν q ω F m) (h : Grouped ν q n m r R) :
    moment q (ν (n+m)) ≤
      (r : ℝ)^(q-1) * ((F * moment q (ν n) + (p : ℝ)^(q*ω*m) * R) * moment q (ν m)) := by
  obtain ⟨w,P,E,hw,hs,hP,hcomp,he,hR⟩ := h
  let B := (p : ℝ)^(q*ω*m)
  let Z := moment q (ν m)
  have hB : 0 ≤ B := rpow_nonneg (prime_real_pos p).le _
  have hZ : 0 ≤ Z := (moment_pos (T.law m) q).le
  have hmass : ∑ y, ∑ i, (w y i)^q ≤ moment q (ν n) := by
    apply sum_le_sum
    intro y _
    rw [← hs]
    exact moment_le_mass (hw y) hq
  have hc : ∑ y, ∑ i, w y i ^ q * moment q (P y i) ≤
      (F * (∑ y, ∑ i, w y i ^ q) + B * (∑ y, ∑ i, w y i ^ q * E y i)) * Z := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro y _
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
    apply sum_le_sum
    intro i _
    have hb : moment q (P y i) ≤ (F + B * E y i) * Z :=
      (hcomp y i).bound T hq hω hF hf
    linarith only [mul_le_mul_of_nonneg_left hb (rpow_nonneg (hw y i) q)]
  have hu := hc.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hmass hF)
      (mul_le_mul_of_nonneg_left hR hB)) hZ)
  rw [← moment_equiv (splitEquiv p n m), moment, Fintype.sum_prod_type]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (rpow_nonneg (Nat.cast_nonneg r) (q-1)))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  simp only [he]
  simpa only [moment, Fintype.card_fin] using moment_recombine (hw y) (hP y) hq

/-- If possible prefix positions have distinct offsets inside each group,
the offset charge is the sum of the individual word charges. -/
theorem separated_charge {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hq : 1 < q)
    {f : ι → α} (hf : Function.Injective f) :
    (∑ i, w i)^q * moment q (fun x => push f w x / ∑ i, w i) = moment q w := by
  classical
  let S := ∑ i, w i
  have hn : 0 ≤ S := sum_nonneg fun i _ => hw i
  have hsingle (i : ι) : push f w (f i) = w i := by simp [push, hf.eq_iff]
  have he : moment q (push f w) = moment q w := by
    classical
    let A := univ.image f
    have hz (x : α) (h : x ∉ A) : push f w x = 0 := by
      apply sum_eq_zero
      intro i _
      exact ite_eq_right (fun he => h (mem_image.mpr ⟨i, mem_univ _, he⟩))
    unfold moment
    rw [← sum_subset (subset_univ A) (fun x _ hx => by
      rw [hz x hx, Real.zero_rpow (by linarith : q ≠ 0)])]
    rw [sum_image hf.injOn]
    simp only [hsingle]
  rw [← he, moment, moment, mul_sum]
  apply sum_congr rfl
  intro x _
  have hx : 0 ≤ push f w x := by
    apply sum_nonneg
    intro i _
    split
    · exact hw _
    · exact le_rfl
  change S^q * (push f w x / S)^q = _
  rcases hn.eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hw i)).mp h.symm
    have hz' : push f w x = 0 := by simp [push, fun i => hz i (mem_univ _)]
    simp [hz', Real.zero_rpow (by linarith : q ≠ 0)]
  · rw [← Real.mul_rpow h.le (div_nonneg hx h.le), mul_div_cancel₀ _ h.ne']

end Ternary.ModBlock
