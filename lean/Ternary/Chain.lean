module

public import Ternary.Conditioning

/-!
# Information increments when a block is revealed

The pair of pasts P has the same information as the pair of marginal pasts
(A,B). Revealing U to the first marginal is equivalent to revealing X once
the joint past is known. This permits translations depending on both pasts.
-/

@[expose] public section

noncomputable section

namespace Ternary

open Finset Real

variable {Ω α β γ α' β' τ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype α'] [Fintype β'] [Fintype τ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq α'] [DecidableEq β'] [DecidableEq τ] {Q : Ω → ℝ}

theorem mi_step (hQ : Law Q) {P : Ω → γ} {A : Ω → α} {B : Ω → β}
    {A' : Ω → α'} {B' : Ω → β'} {U X Y : Ω → τ}
    (hp : SameInfo P (pair A B))
    (ha : SameInfo A' (pair A U)) (hb : SameInfo B' (pair B Y))
    (hu : SameInfo (pair P U) (pair P X)) :
    ∑ p, push P Q p * mi (cond Q P (pair X Y) p) ≤
      mi (push (pair A' B') Q) - mi (push (pair A B) Q) := by
  have h1 := cond_mono hQ U (P := P) (A := A)
    (fun u v h => congrArg Prod.fst ((hp u v).mp h))
  have h2 := cond_mono hQ Y (P := P) (A := B)
    (fun u v h => congrArg Prod.snd ((hp u v).mp h))
  have he : SameInfo (pair A' B') (pair P (pair X Y)) := by
    intro u v
    have hp' := hp u v
    have ha' := ha u v
    have hb' := hb u v
    have hu' := hu u v
    simp only [pair, Prod.mk.injEq] at hp' ha' hb' hu' ⊢
    rw [ha', hb']
    constructor
    · rintro ⟨⟨hA,hU⟩,⟨hB,hY⟩⟩
      have h := hp'.mpr ⟨hA,hB⟩
      exact ⟨h, (hu'.mp ⟨h,hU⟩).2, hY⟩
    · rintro ⟨h, hX, hY⟩
      exact ⟨⟨(hp'.mp h).1, (hu'.mpr ⟨h,hX⟩).2⟩, (hp'.mp h).2, hY⟩
  rw [condH_eq hQ, condH_eq hQ, hu.H_eq, ← ha.H_eq] at h1
  rw [condH_eq hQ, condH_eq hQ, ← hb.H_eq] at h2
  rw [cond_mi_eq hQ, condH_eq hQ, condH_eq hQ, condH_eq hQ,
      mi_push hQ, mi_push hQ, he.H_eq, ← hp.H_eq]
  linarith only [h1, h2]

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

omit [Fintype γ] in
theorem cond_shear (P : Ω → γ) (X Y : Ω → G) (Q : Ω → ℝ) (p : γ) :
    shear (cond Q P (pair X Y) p) = cond Q P (pair (fun v => X v + Y v) Y) p := by
  funext z
  obtain ⟨x, y⟩ := z
  simp only [shear, cond]
  congr 1
  apply sum_congr rfl
  intro v _
  by_cases h : Y v = y <;> simp [pair, h, eq_sub_iff_add_eq]

omit [Fintype γ] [DecidableEq γ] [DecidableEq G] [Fintype Ω] in
theorem SameInfo.translate (P : Ω → γ) (X : Ω → G) (c : γ → G) :
    SameInfo (pair P (fun v => X v + c (P v))) (pair P X) := by
  intro u v
  by_cases h : P u = P v <;> simp [pair, h]

theorem sum_steps {f g : ℕ → ℝ} {n : ℕ} (h0 : 0 ≤ g 0)
    (h : ∀ i < n, f i ≤ g (i+1) - g i) :
    ∑ i ∈ range n, f i ≤ g n := by
  apply (sum_le_sum (s := range n) (fun i hi => h i (mem_range.mp hi))).trans
  rw [sum_range_sub]
  exact sub_le_self _ h0

end Ternary
