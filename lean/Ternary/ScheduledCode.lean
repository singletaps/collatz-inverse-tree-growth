module

public import Ternary.Envelope
public import Ternary.AffineCode

/-!
# Scheduled affine codes with uniform input letters

The schedule is fixed before taking the law. No probability measure,
independence assumption or cardinality bound is imposed on schedules.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.ModBlock

open Finset Real Filter
open scoped Topology

/-- Each step consumes one letter and produces d digits. For any cut, the
suffix law is subject to an inverse unit slope determined by the schedule
alone and a translation determined by the prefix input. At m=H*n, the
low part together with this translation must separate all prefixes. -/
structure ScheduledCode (I : Type*) (S : ℕ → Type*) (p d H : ℕ) where
  code : ∀ n : ℕ, S n → (Fin n → I) → ZMod (p^(d*n))
  split : ∀ n m : ℕ, ∀ s : S (n+m),
    ∃ (u : S n) (v : S m) (a : (ZMod (p^(d*m)))ˣ)
      (b : (Fin n → I) → ZMod (p^(d*m))),
      (∀ x y, low (d*n) (code (n+m) s (Fin.append x y)) = code n u x) ∧
      (∀ x y, a.val * (block (d*n) (d*m) (code (n+m) s (Fin.append x y)) - b x) =
        code m v y) ∧
      (m = H*n → Function.Injective (pair (code n u) b))

namespace ScheduledCode

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

/-- The law on output residues under independent uniform letters. -/
def dist (n : ℕ) (s : S n) : ZMod (p^(d*n)) → ℝ :=
  push (C.code n s) (iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n)

omit [Fact p.Prime] in
theorem uniform_law (hN : p^d < Fintype.card I) :
    Law (fun _ : I => (Fintype.card I : ℝ)⁻¹) := by
  have h : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hN)
  exact ⟨fun _ => (inv_pos.mpr h).le, by
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h.ne']⟩

theorem law (hN : p^d < Fintype.card I) (n : ℕ) (s : S n) : Law (C.dist n s) :=
  (iid_law (uniform_law hN) n).push _

/-- Prefix and suffix schedules witnessing the cut. -/
structure Cut (s : S (n+m)) where
  first : S n
  last : S m
  unit : (ZMod (p^(d*m)))ˣ
  offset : (Fin n → I) → ZMod (p^(d*m))
  low_eq : ∀ x y, low (d*n) (C.code (n+m) s (Fin.append x y)) = C.code n first x
  high_eq : ∀ x y,
    unit.val * (block (d*n) (d*m) (C.code (n+m) s (Fin.append x y)) - offset x) =
      C.code m last y
  separated : m = H*n → Function.Injective (pair (C.code n first) offset)

def cut (n m : ℕ) (s : S (n+m)) : C.Cut s := Classical.choice (by
  obtain ⟨u,v,a,b,hl,hh,hi⟩ := C.split n m s
  exact ⟨⟨u,v,a,b,hl,hh,hi⟩⟩)

omit [Fact p.Prime] in
theorem low_low {i k r : ℕ} (h : i ≤ k) (x : ZMod (p^r)) :
    low i (low k x) = low i x := by
  rw [low, low, low, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h)

variable {C} {s : S (n+m)} (R : C.Cut s)

omit [Fintype I] [Fact p.Prime] in
/-- Prefixes of arbitrary digit lengths up to the given cut depend only
on the first inputs, even when they stop partway through a step. -/
theorem Cut.prefix_eq {i : ℕ} (hi : i ≤ d*n) (x : Fin n → I) (y : Fin m → I) :
    low i (C.code (n+m) s (Fin.append x y)) = low i (C.code n R.first x) := by
  rw [← R.low_eq x y, low_low hi]

/-- Aligned prefixes have exactly the distribution of the first schedule. -/
theorem Cut.marginal (hN : p^d < Fintype.card I) :
    push (low (d*n)) (C.dist (n+m) s) = C.dist n R.first := by
  let w := fun _ : I => (Fintype.card I : ℝ)⁻¹
  rw [dist, push_push, dist]
  funext z
  unfold push
  rw [← Equiv.sum_comp (Fin.appendEquiv n m (α := I)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ y, if low (d*n) (C.code (n+m) s (Fin.append x y)) = z then
    iid w (n+m) (Fin.append x y) else 0) = _
  by_cases hx : C.code n R.first x = z <;> simp [R.low_eq, hx, iid_append,
    ← mul_sum, (iid_law (uniform_law hN) m).total, w]

/-- Joint law of an arbitrary earlier prefix and the entire fresh suffix. -/
theorem Cut.joint {i : ℕ} (hi : i ≤ d*n) (y : ZMod (p^i)) (z : ZMod (p^(d*m))) :
    push (pair (low i) (block (d*n) (d*m))) (C.dist (n+m) s) (y,z) =
    ∑ x, iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n x *
      (if low i (C.code n R.first x) = y then
        C.dist m R.last (R.unit.val * (z-R.offset x)) else 0) := by
  let w := fun _ : I => (Fintype.card I : ℝ)⁻¹
  rw [dist, push_push, push, ← Equiv.sum_comp (Fin.appendEquiv n m (α := I)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change (∑ v, if (low i (C.code (n+m) s (Fin.append x v)),
    block (d*n) (d*m) (C.code (n+m) s (Fin.append x v))) = (y,z) then
    iid w (n+m) (Fin.append x v) else 0) = _
  by_cases hx : low i (C.code n R.first x) = y
  · simp only [R.prefix_eq hi, hx, Prod.mk.injEq, true_and, ite_true, iid_append]
    rw [dist, push, mul_sum]
    apply sum_congr rfl
    intro v _
    have he : block (d*n) (d*m) (C.code (n+m) s (Fin.append x v)) = z ↔
        C.code m R.last v = R.unit.val * (z-R.offset x) := by
      rw [← R.high_eq x v]
      exact ⟨fun h => by rw [h], fun h => sub_left_inj.mp (R.unit.isUnit.mul_left_cancel h)⟩
    simp only [he, mul_ite, mul_zero]
    rfl
  · simp [hx, R.prefix_eq hi]

/-- Given an earlier prefix, the fresh suffix is a mixture of permutations
of its unconditioned law. -/
theorem Cut.conditional_moment (hN : p^d < Fintype.card I) {q : ℝ} (hq : 1 < q)
    {i : ℕ} (hi : i ≤ d*n) {y : ZMod (p^i)}
    (hy : 0 < push (low i) (C.dist (n+m) s) y) :
    moment q (cond (C.dist (n+m) s) (low i) (block (d*n) (d*m)) y) ≤
      moment q (C.dist m R.last) := by
  let w := iid (fun _ : I => (Fintype.card I : ℝ)⁻¹) n
  let P := low i ∘ C.code n R.first
  let M := push (low i) (C.dist (n+m) s) y
  let W := fun x => (if P x = y then w x else 0) / M
  let e := fun x => (Equiv.addRight (-R.offset x)).trans (Units.mulLeft R.unit)
  have hM : M = push P w y := by
    have hp : push (low i) (C.dist n R.first) = push (low i) (C.dist (n+m) s) := by
      rw [← R.marginal hN, push_push]
      have he : (low i ∘ low (d*n) : ZMod (p^(d*(n+m))) → _) = low i :=
        funext (low_low hi)
      rw [he]
    unfold M
    rw [← hp, dist, push_push]
  have hw : Law W := by
    constructor
    · intro x
      apply div_nonneg _ hy.le
      split
      · exact (iid_law (uniform_law hN) n).nonneg _
      · exact le_rfl
    · simp only [W, div_eq_mul_inv, ← sum_mul]
      change push P w y * M⁻¹ = 1
      rw [← hM, mul_inv_cancel₀ hy.ne']
  have he : cond (C.dist (n+m) s) (low i) (block (d*n) (d*m)) y =
      fun z => ∑ x, W x * C.dist m R.last (e x z) := by
    funext z
    rw [cond, R.joint hi, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro x _
    change w x * (if P x = y then C.dist m R.last (R.unit.val * (z-R.offset x))
      else 0) * M⁻¹ = W x * C.dist m R.last (R.unit.val * (z + -R.offset x))
    by_cases hx : P x = y
    · simp only [W, hx, ite_true, sub_eq_add_neg]
      ring
    · simp [W, hx]
  rw [he]
  exact mixture_of_permutations (C.law hN _ _) hq hw e

variable (C)

/-- A longer schedule projects to a shorter admissible schedule. -/
theorem project (hN : p^d < Fintype.card I) {r k : ℕ} (h : k ≤ r) (s : S r) :
    ∃ v : S k, push (low (d*k)) (C.dist r s) = C.dist k v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, (C.cut k m s).marginal hN⟩

end ScheduledCode

end Ternary.ModBlock
