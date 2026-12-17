module

public import Ternary.IntegerTree
public import Ternary.UniformLower

/-!
# Transferring both exponential inequalities to signed integers

The representative may be chosen after fixing the horizon. This is why
the order of the two quantifiers in the natural-number estimate matters.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.IntegerTree

open Finset Filter

theorem cast_iterate (k x : ℕ) : T^[k] (↑x : ℤ) = (Shortcut.T^[k] x : ℤ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have h : T (↑x : ℤ) = (Shortcut.T x : ℤ) := by
      unfold T Shortcut.T
      split <;> split <;> omega
    rw [Function.iterate_succ_apply,h,ih,Function.iterate_succ_apply]

theorem nonneg_source {x : ℤ} {k : ℕ} (h : 0 ≤ T^[k] x) : 0 ≤ x := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have he := ih h
    unfold T at he
    split at he <;> omega

theorem cast_count (k t : ℕ) :
    (Shortcut.pre k t).card = (pre k (↑t : ℤ)).card ∧
    (Shortcut.pruned k t).card = (pruned k (↑t : ℤ)).card := by
  constructor
  · refine card_bij (fun x _ => (↑x : ℤ)) ?_ (fun _ _ _ _ h => Int.natCast_inj.mp h) ?_
    · intro x hx
      rw [mem_pre,cast_iterate,Shortcut.mem_pre.mp hx]
    · intro x hx
      have he := mem_pre.mp hx
      have hn : 0 ≤ x := nonneg_source (k := k) (by rw [he]; omega)
      refine ⟨x.toNat,Shortcut.mem_pre.mpr (Int.natCast_inj.mp ?_),Int.toNat_of_nonneg hn⟩
      rw [← cast_iterate, Int.toNat_of_nonneg hn,he]
  · refine card_bij (fun x _ => (↑x : ℤ)) ?_ (fun _ _ _ _ h => Int.natCast_inj.mp h) ?_
    · intro x hx
      obtain ⟨he,hu⟩ := mem_filter.mp hx
      rw [mem_pruned,cast_iterate,Shortcut.mem_pre.mp he]
      exact ⟨rfl,by omega⟩
    · intro x hx
      obtain ⟨he,hu⟩ := mem_pruned.mp hx
      have hn : 0 ≤ x := nonneg_source (k := k) (by rw [he]; omega)
      refine ⟨x.toNat,mem_filter.mpr ⟨Shortcut.mem_pre.mpr (Int.natCast_inj.mp ?_),
        by omega⟩,Int.toNat_of_nonneg hn⟩
      rw [← cast_iterate,Int.toNat_of_nonneg hn,he]

theorem representative (k : ℕ) (t : ℤ) :
    ∃ n : ℕ, n < 3^(k+1) ∧ ((3:ℕ) ∣ n ↔ (3:ℤ) ∣ t) ∧
      (Shortcut.pre k n).card = (pre k t).card ∧
      (Shortcut.pruned k n).card = (pruned k t).card := by
  let M := (3:ℤ)^(k+1)
  have hp : 0 < M := by unfold M; positivity
  let n := (t % M).toNat
  have he : (↑n : ℤ) = t % M := Int.toNat_of_nonneg (Int.emod_nonneg t hp.ne')
  have ht : (↑n : ℤ) + M * (t/M) = t := by rw [he,Int.emod_add_mul_ediv]
  have hd : (3:ℤ) ∣ M := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hn : (↑n : ℤ) < (3:ℤ)^(k+1) := he.trans_lt (Int.emod_lt_of_pos t hp)
  have hu : (3 : ℤ) ∣ (n : ℤ) ↔ (3 : ℤ) ∣ t :=
    (Int.dvd_add_left (dvd_mul_of_dvd_left hd (t/M))).symm.trans (by rw [ht])
  obtain ⟨ha,hb⟩ := periodic k (↑n : ℤ) (t/M)
  change (↑n : ℤ) + 3^(k+1) * (t/M) = t at ht
  rw [ht] at ha hb
  exact ⟨n,by exact_mod_cast hn,by omega,(cast_count k n).1.trans ha,
    (cast_count k n).2.trans hb⟩

theorem uniform_lower (b : ℝ) (hb : 0 < b) (h : b < 4/3) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℤ, ¬3 ∣ t → b^k ≤ ((pruned k t).card : ℝ) := by
  filter_upwards [Shortcut.uniform_pruned_lower b hb h] with k hk
  intro t ht
  obtain ⟨n,_,hu,_,he⟩ := representative k t
  rw [← he]
  exact hk _ (mt hu.mp ht)

theorem pruned_le (k : ℕ) (t : ℤ) : (pruned k t).card ≤ (pre k t).card :=
  card_le_card (filter_subset _ _)

end Ternary.IntegerTree
