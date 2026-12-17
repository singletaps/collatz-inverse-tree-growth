module

public import Ternary.Chain

/-!
# Low-to-high blocks of a residue

A block of D digits starting at k is an element of ZMod (p^D). The carry
into the block is an explicit function of the two pasts.
-/

@[expose] public section

noncomputable section

namespace Ternary.ModBlock

open Finset Real

variable {p m : ℕ} [NeZero p]

/-- The first k digits in increasing order of significance. -/
def low (k : ℕ) (x : ZMod (p^m)) : ZMod (p^k) := x.val

/-- The block of length D immediately following the first k digits. -/
def block (k D : ℕ) (x : ZMod (p^m)) : ZMod (p^D) := ↑(x.val / p^k)

/-- The carry into the block, computed from the past. -/
def carry {k : ℕ} (D : ℕ) (s : ZMod (p^k) × ZMod (p^k)) : ZMod (p^D) :=
  if p^k ≤ s.1.val + s.2.val then 1 else 0

theorem low_self (x : ZMod (p^m)) : low m x = x := ZMod.natCast_zmod_val x

theorem low_add {k : ℕ} (hk : k ≤ m) (x y : ZMod (p^m)) :
    low k (x+y) = low k x + low k y := by
  unfold low
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hk)

theorem block_add {k D : ℕ} (h : k + D ≤ m) (x y : ZMod (p^m)) :
    block k D (x+y) = block k D x + block k D y + carry D (low k x, low k y) := by
  have hk : 0 < p^k := pow_pos (NeZero.pos p) _
  have hmod (a : ℕ) : a % p^m / p^k % p^D = a / p^k % p^D := by
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self a, ← pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h)]
  have he : block k D (x+y) = (↑((x.val + y.val) / p^k) : ZMod (p^D)) := by
    unfold block
    rw [ZMod.natCast_eq_natCast_iff, ZMod.val_add]
    exact hmod _
  rw [he, Nat.add_div hk]
  simp only [block, carry, low, ZMod.val_natCast, Nat.cast_add]
  split <;> simp

omit [NeZero p] in
theorem low_split (k D : ℕ) (x y : ZMod (p^m)) :
    low (k+D) x = low (k+D) y ↔ low k x = low k y ∧ block k D x = block k D y := by
  simp only [low, block, ZMod.natCast_eq_natCast_iff, Nat.ModEq, pow_add]
  constructor
  · intro h
    have h1 := congrArg (fun a : ℕ => a % p^k) h
    have h2 := congrArg (fun a : ℕ => a / p^k) h
    simp only [Nat.mod_mul_right_mod] at h1
    simp only [Nat.mod_mul_right_div_self] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    rw [Nat.mod_mul, Nat.mod_mul (x := y.val), h1, h2]

variable {Ω : Type*}

omit [NeZero p] in
theorem low_decompose (X : Ω → ZMod (p^m)) {k l : ℕ} (hk : k ≤ l) :
    SameInfo (low l ∘ X) (pair (low k ∘ X) (block k (l-k) ∘ X)) := by
  intro u v
  simp only [Function.comp_apply, pair, Prod.mk.injEq]
  have hh := low_split k (l-k) (X u) (X v)
  rw [Nat.add_sub_of_le hk] at hh
  exact hh

theorem low_joint (X Y : Ω → ZMod (p^m)) {k : ℕ} (hk : k ≤ m) :
    SameInfo (pair (low k ∘ X) (low k ∘ Y))
      (pair (low k ∘ (fun v => X v + Y v)) (low k ∘ Y)) := by
  intro u v
  simp only [pair, Prod.mk.injEq, Function.comp_apply, low_add hk]
  by_cases h : low k (Y u) = low k (Y v) <;> simp [h]

/-- Pair of pasts at a specified digit. -/
def past (k : ℕ) (X Y : Ω → ZMod (p^m)) := pair (low k ∘ X) (low k ∘ Y)

/-- Pair of current blocks. -/
def current (k D : ℕ) (X Y : Ω → ZMod (p^m)) := pair (block k D ∘ X) (block k D ∘ Y)

variable [Fintype Ω] {Q : Ω → ℝ}

theorem first_step (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {k l : ℕ} (hk : k ≤ l) :
    ∑ s, push (past k X Y) Q s *
        mi (cond Q (past k X Y) (current k (l-k) X Y) s) ≤
      mi (push (past l X Y) Q) - mi (push (past k X Y) Q) :=
  mi_step hQ (fun _ _ => Iff.rfl) (low_decompose X hk)
    (low_decompose Y hk) (fun _ _ => Iff.rfl)

theorem sum_step (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {k l : ℕ}
    (hk : k ≤ l) (hl : l ≤ m) :
    ∑ s, push (past k X Y) Q s *
        mi (shear (cond Q (past k X Y) (current k (l-k) X Y) s)) ≤
      mi (push (past l (fun v => X v + Y v) Y) Q) -
      mi (push (past k (fun v => X v + Y v) Y) Q) := by
  let Z := fun v => X v + Y v
  let Xb := block k (l-k) ∘ X
  let Yb := block k (l-k) ∘ Y
  have he : block k (l-k) ∘ Z =
      fun v => Xb v + Yb v + carry (l-k) (past k X Y v) := by
    funext v
    exact block_add (by omega) _ _
  have hu : SameInfo (pair (past k X Y) (block k (l-k) ∘ Z))
      (pair (past k X Y) (fun v => Xb v + Yb v)) := by
    rw [he]
    exact SameInfo.translate (past k X Y) _ (carry _)
  simp only [current, cond_shear]
  exact mi_step hQ (low_joint X Y (hk.trans hl)) (low_decompose Z hk)
    (low_decompose Y hk) hu

/-- Both inequalities (7) for arbitrary consecutive blocks, including
unequal lengths. The first endpoint may be nonzero. -/
theorem two_chains (hQ : Law Q) (X Y : Ω → ZMod (p^m)) {r : ℕ → ℕ} {n : ℕ}
    (hr : ∀ i < n, r i ≤ r (i+1) ∧ r (i+1) ≤ m) (hend : r n = m) :
    let P := fun i => past (r i) X Y
    let J := fun i => cond Q (P i) (current (r i) (r (i+1)-r i) X Y)
    (∑ i ∈ range n, ∑ s, push (P i) Q s * mi (J i s)) ≤ mi (push (pair X Y) Q) ∧
    (∑ i ∈ range n, ∑ s, push (P i) Q s * mi (shear (J i s))) ≤
      mi (push (pair (fun v => X v + Y v) Y) Q) := by
  have he (A : Ω → ZMod (p^m)) : mi (push (past (r n) A Y) Q) =
      mi (push (pair A Y) Q) := by
    rw [hend]
    have hh : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
    simp only [past, hh, Function.id_comp]
  constructor
  · rw [← he]
    exact sum_steps (g := fun i => mi (push (past (r i) X Y) Q))
      (mi_nonneg (hQ.push _)) (fun i hi => first_step hQ X Y (hr i hi).1)
  · rw [← he]
    exact sum_steps (g := fun i => mi (push (past (r i) (fun v => X v + Y v) Y) Q))
      (mi_nonneg (hQ.push _))
      (fun i hi => sum_step hQ X Y (hr i hi).1 (hr i hi).2)

end Ternary.ModBlock
