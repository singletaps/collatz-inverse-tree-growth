module

public import Ternary.FiniteWords

/-!
# From deterministic concatenation and separation to both root limits

For finite alphabets this module leaves only deterministic identities to the
word model. There is no assumed probability decomposition or entropy bound.
-/

@[expose] public section

noncomputable section

namespace Ternary.ModBlock
open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {weights : I → ℝ} {q : ℝ}
  {p n m K L : ℕ} [Fact p.Prime]

omit [Fintype I] in
theorem iid_append (weights : I → ℝ) (v : Fin n → I) (w : Fin m → I) :
    iid weights (n+m) (Fin.append v w) = iid weights n v * iid weights m w := by
  rw [iid, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

/-- The inverse slope of the high digits is a unit determined by a low
residue and a label. There are at most K*n+2 labels at depth n. -/
structure AffineCode (I : Type*) (p K : ℕ) where
  code : ∀ n, (Fin n → I) → ZMod (p^n)
  label : ∀ n, (Fin n → I) → Fin (K*n+2)
  offset : ∀ n m, (Fin n → I) → ZMod (p^m)
  unit : ∀ n m, ZMod (p^n) × Fin (K*n+2) → (ZMod (p^m))ˣ
  low_step : ∀ n m (v : Fin n → I) (w : Fin m → I),
    low n (code (n+m) (Fin.append v w)) = code n v
  high_step : ∀ n m (v : Fin n → I) (w : Fin m → I),
    (unit n m (code n v, label n v)).val *
      (block n m (code (n+m) (Fin.append v w)) - offset n m v) = code m w

namespace AffineCode

variable (C : AffineCode I p K)

/-- Pushforward of the actual iid law on words. -/
def dist (weights : I → ℝ) : Family p := fun n => push (C.code n) (iid weights n)

theorem dist_law (hw : Law weights) (n : ℕ) : Law (C.dist weights n) :=
  (iid_law hw n).push _

theorem compatible (hw : Law weights) {n m : ℕ} (h : n ≤ m) :
    push (low n) (C.dist weights m) = C.dist weights n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dist, push_push]
  funext a
  unfold push
  rw [← Equiv.sum_comp (Fin.appendEquiv n d (α := I)), Fintype.sum_prod_type]
  change _ = ∑ v, if C.code n v = a then iid weights n v else 0
  apply sum_congr rfl
  intro v _
  change (∑ w, if low n (C.code (n+d) (Fin.append v w)) = a then
    iid weights (n+d) (Fin.append v w) else 0) = _
  by_cases hv : C.code n v = a <;> simp [C.low_step, hv, iid_append, ← mul_sum,
    (iid_law hw d).total]

theorem split_distribution (weights : I → ℝ) (n m : ℕ)
    (a : ZMod (p^n)) (z : ZMod (p^m)) :
    push (splitEquiv p n m) (C.dist weights (n+m)) (a,z) =
      ∑ v, iid weights n v * (if C.code n v = a then
        C.dist weights m ((C.unit n m (a,C.label n v)).val * (z-C.offset n m v)) else 0) := by
  rw [dist, push_push, push, ← Equiv.sum_comp (Fin.appendEquiv n m (α := I)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  change (∑ w, if (low n (C.code (n+m) (Fin.append v w)),
    block n m (C.code (n+m) (Fin.append v w))) = (a,z) then
    iid weights (n+m) (Fin.append v w) else 0) = _
  by_cases hv : C.code n v = a
  · rw [← hv]
    simp only [C.low_step, Prod.mk.injEq, true_and, ite_true, iid_append]
    rw [dist, push, mul_sum]
    apply sum_congr rfl
    intro w _
    have he : block n m (C.code (n+m) (Fin.append v w)) = z ↔
        C.code m w = (C.unit n m (C.code n v,C.label n v)).val * (z-C.offset n m v) := by
      rw [← C.high_step n m v w]
      exact ⟨fun h => by rw [h], fun h =>
        sub_left_inj.mp ((C.unit n m (C.code n v,C.label n v)).isUnit.mul_left_cancel h)⟩
    simp only [he, mul_ite, mul_zero]
  · simp [hv, C.low_step]

/-- Derive the required joint law by a finite regrouping of the word sum. -/
def step (weights : I → ℝ) (n m : ℕ) :
    AffineStep weights (C.dist weights) n m (K*n+2) where
  y := C.code n
  label := C.label n
  offset := C.offset n m
  unit := C.unit n m
  low_law := rfl
  high_law := by
    intro a z
    rw [C.split_distribution]
    let g := fun b : (ZMod (p^n) × Fin (K*n+2)) × ZMod (p^m) =>
      if b.1.1 = a then C.dist weights m
        ((C.unit n m (a,b.1.2)).val * (z-b.2)) else 0
    have he := push_sum (pair (pair (C.code n) (C.label n)) (C.offset n m)) (iid weights n) g
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
    simp only [g, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] at he
    simp only [pair, mul_ite, mul_zero] at he ⊢
    exact he.symm

/-- All compatible and local conditional laws follow from concatenation. -/
theorem tower (hw : Law weights) (hq : 1 < q) : Tower (C.dist weights) q := by
  refine ⟨C.dist_law hw, C.compatible hw, ?_⟩
  intro k D
  exact (C.step weights k D).local_bound hw (C.dist_law hw D) hq
    (C.compatible hw (Nat.le_add_right k D))

/-- The deterministic separation hypothesis at a linear depth. -/
def Separated (L : ℕ) : Prop := ∀ n : ℕ, Function.Injective
  (pair (pair (C.code n) (C.label n)) (C.offset n (L*n)))

theorem grouped_model (hw : Law weights) (hL : 0 < L) (hs : C.Separated L) :
    GroupedModel weights (C.dist weights) := by
  refine ⟨hw.nonneg, ?_, fun _ hq => C.tower hw hq, ?_, ?_⟩
  · rw [← hw.total]
    exact hasSum_fintype weights
  · intro q hq n
    rw [tsum_fintype]
    change moment q weights ^ n ≤ _
    rw [← iid_moment hw]
    exact moment_push_ge (iid_law hw n) hq (C.code n)
  · intro q hq
    refine ⟨K,L,hL,Eventually.of_forall ?_⟩
    intro n
    rw [tsum_fintype]
    exact (C.step weights n (L*n)).grouped hw (C.dist_law hw _) hq (hs n)

/-- Both limits in (4) for every finite alphabet with a deterministic
affine concatenation rule and linear separation. -/
theorem limits [Nonempty I] (hw : Law weights) (hL : 0 < L) (hs : C.Separated L) :
    (∀ q : ℝ, 1 < q →
      Tendsto (fun n : ℕ => moment q (C.dist weights n) ^ (n : ℝ)⁻¹) atTop
        (𝓝 (max ((p : ℝ)^(1-q)) (moment q weights)))) ∧
    Tendsto (fun n : ℕ => peak (C.dist weights n) ^ (n : ℝ)⁻¹) atTop
      (𝓝 (max (p : ℝ)⁻¹ (peak weights))) := by
  have hm : IsGreatest (Set.range weights) (peak weights) := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty weights
    refine ⟨⟨i,hi.symm⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact le_sup' _ (mem_univ j)
  simpa only [tsum_fintype, moment] using (C.grouped_model hw hL hs).limits hm

end AffineCode

end Ternary.ModBlock
