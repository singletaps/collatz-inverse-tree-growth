module

public import Ternary.ScheduledCode

/-!
# All digit windows under a fixed schedule
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.ModBlock.ScheduledCode

open Finset Real Filter
open scoped Topology

variable {I : Type*} [Fintype I] {S : ℕ → Type*} {p d H n m : ℕ} [Fact p.Prime]
    (C : ScheduledCode I S p d H)

variable {q : ℝ}

omit [Fact p.Prime] in
theorem block_in_block {i D u b r : ℕ} (hi : i ≤ u) (hu : u+b ≤ i+D)
    (x : ZMod (p^r)) :
    block (u-i) b (block i D x) = block u b x := by
  have h : u-i+b ≤ D := by omega
  rw [block, block, block, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [← Nat.mod_mul_right_div_self, ← pow_add, Nat.mod_mod_of_dvd _
      (Nat.pow_dvd_pow p h), pow_add, Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hi]

omit [Fact p.Prime] in
theorem block_low {u b r : ℕ} (x : ZMod (p^r)) :
    block u b (low (u+b) x) = block u b x := by
  simp only [low, block, ZMod.val_natCast, pow_add, Nat.mod_mul_right_div_self,
    ZMod.natCast_mod]

/-- Conditioning on an initial segment and observing the block ending at
a cut only depends on the distribution up to that cut. -/
theorem cond_project {i u b r t : ℕ} (hi : i ≤ u) (ht : t = u+b)
    (a : ZMod (p^r) → ℝ) :
    cond (push (low t) a) (low i) (block u b) =
      cond a (low i) (block u b) := by
  subst t
  have h1 : (low i ∘ low (u+b) : ZMod (p^r) → _) = low i :=
    funext (low_low (by omega))
  have h2 : (pair (low i) (block u b) ∘ low (u+b) : ZMod (p^r) → _) =
      pair (low i) (block u b) := by
    funext x
    simp only [pair, Function.comp_apply, low_low (show i ≤ u+b by omega), block_low]
  funext y z
  rw [cond, cond, push_push, push_push, h1, h2]

/-- In a window of d*(B+1) digits, discard the two partial ends. The
remaining B full steps have moment at most that of a fresh B-step law,
uniformly in the schedule and the positive conditioning prefix. -/
theorem window (hd : 0 < d) (hN : p^d < Fintype.card I) (hq : 1 < q)
    {i B : ℕ} {s : S n} (h : i + d*(B+1) ≤ d*n) {y : ZMod (p^i)}
    (hy : 0 < push (low i) (C.dist n s) y) :
    ∃ v : S B, moment q (cond (C.dist n s) (low i) (block i (d*(B+1))) y) ≤
      moment q (C.dist B v) := by
  let k := i/d+1
  have hi : i ≤ d*k := (Nat.lt_mul_div_succ i hd).le
  have hu : d*k + d*B ≤ i + d*(B+1) := by
    unfold k
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hdiv := Nat.mul_div_le i d
    omega
  have hk : k+B ≤ n := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_add]; exact hu.trans h) hd
  obtain ⟨v,hv⟩ := C.project hN hk s
  let R := C.cut k B v
  have hlow : push (low i) (C.dist (k+B) v) = push (low i) (C.dist n s) := by
    rw [← hv, push_push]
    have he : (low i ∘ low (d*(k+B)) : ZMod (p^(d*n)) → _) = low i :=
      funext (low_low (by rw [Nat.mul_add]; omega))
    rw [he]
  have hy' : 0 < push (low i) (C.dist (k+B) v) y := by rwa [hlow]
  refine ⟨R.last, ?_⟩
  have hm := R.conditional_moment hN hq hi hy'
  rw [← hv, cond_project hi (Nat.mul_add _ _ _)] at hm
  have hp := moment_push_ge ((C.law hN n s).cond (low i) (block i (d*(B+1))) hy)
    hq (block (d*k-i) (d*B))
  rw [push_cond] at hp
  have hb : (block (d*k-i) (d*B) ∘ block i (d*(B+1)) : ZMod (p^(d*n)) → _) =
      block (d*k) (d*B) := funext (block_in_block hi hu)
  rw [hb] at hp
  exact hp.trans hm

end Ternary.ModBlock.ScheduledCode
