module

public import Ternary.Syracuse

/-!
# Concatenating fixed-length words with a prescribed schedule

Each schedule symbol sets a total division count. The choice of internal
input changes the word but never this total. No uniformity across different
schedule symbols is assumed except for a fixed upper bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock

open Words

theorem valid_append {u v : List ℕ} (hu : Valid u) (hv : Valid v) : Valid (u ++ v) := by
  intro a h
  exact (List.mem_append.mp h).elim (hu a) (hv a)

/-- A fixed number of letters, with division count prescribed by a symbol. -/
structure Tile (A I : Type*) (d H : ℕ) where
  word : A → I → List ℕ
  cost : A → ℕ
  valid : ∀ a i, Valid (word a i)
  length : ∀ a i, (word a i).length = d
  total : ∀ a i, (word a i).sum = cost a
  bound : ∀ a, cost a ≤ H
  recover : ∀ a, Function.Injective (word a)

namespace Tile

variable {A I : Type*} {d H n m : ℕ} (T : Tile A I d H)

/-- Schedule and inputs run in inverse order, word lists in forward order. -/
def pack (s : Fin n → A) (x : Fin n → I) : List ℕ :=
  (List.ofFn fun i => T.word (s i) (x i)).reverse.flatten

def time (s : Fin n → A) : ℕ := (List.ofFn fun i => T.cost (s i)).sum

theorem pack_succ (s : Fin (n + 1) → A) (x : Fin (n + 1) → I) :
    T.pack s x = T.pack (Fin.tail s) (Fin.tail x) ++ T.word (s 0) (x 0) := by
  rw [pack, List.ofFn_succ, List.reverse_cons, List.flatten_append]
  simp [pack, Fin.tail]

theorem pack_append (s : Fin (n + m) → A) (x : Fin n → I) (y : Fin m → I) :
    T.pack s (Fin.append x y) =
      T.pack (fun i => s (Fin.natAdd n i)) y ++ T.pack (fun i => s (Fin.castAdd m i)) x := by
  unfold pack
  rw [List.ofFn_add, List.reverse_append, List.flatten_append]
  have h (i : Fin n) : Fin.append x y (Fin.castLE (Nat.le_add_right n m) i) = x i :=
    Fin.append_left x y i
  simp only [h, Fin.append_right]
  rfl

theorem pack_valid (s : Fin n → A) (x : Fin n → I) : Valid (T.pack s x) := by
  induction n with
  | zero => simp [pack,Valid]
  | succ n ih =>
    rw [pack_succ]
    exact valid_append (ih _ _) (T.valid _ _)

@[simp] theorem pack_length (s : Fin n → A) (x : Fin n → I) :
    (T.pack s x).length = d * n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack_succ,List.length_append,ih,T.length,Nat.mul_succ]

theorem pack_total (s : Fin n → A) (x : Fin n → I) :
    (T.pack s x).sum = T.time s := by
  rw [pack,List.sum_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn,time]
  simp only [Function.comp_def,T.total]

theorem time_bound (s : Fin n → A) : T.time s ≤ H * n := by
  have h : ∀ a ∈ List.ofFn (fun i => T.cost (s i)), a ≤ H := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact T.bound _
  simpa [time, smul_eq_mul, Nat.mul_comm] using List.sum_le_length_nsmul _ H h

theorem pack_injective (s : Fin n → A) : Function.Injective (T.pack s) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y he
    rw [pack_succ,pack_succ] at he
    obtain ⟨ht,hh⟩ := List.append_inj he (by simp)
    have h0 := T.recover _ hh
    have h1 := ih _ ht
    exact (Fin.cons_self_tail x).symm.trans (by rw [h0,h1,Fin.cons_self_tail])

/-- A cast-free statement of linear separation. -/
theorem pack_separated (hd : 0 < d) (s : Fin n → A) {x y : Fin n → I}
    (he : residue (d*n+d*(H*n)) (T.pack s x) = residue (d*n+d*(H*n)) (T.pack s y)) :
    x = y := by
  have h₂ : n ≤ d*n := Nat.le_mul_of_pos_left _ hd
  apply T.pack_injective s
  refine separation (K := H) (T.pack_valid s x) (T.pack_valid s y) (by simp)
    (by rw [pack_total,pack_total]) ?_ ?_ he
  · rw [pack_total,pack_length]
    exact (T.time_bound s).trans (Nat.mul_le_mul_left _ h₂)
  · rw [pack_length,add_mul,one_mul,mul_left_comm H d,add_comm]

end Tile

end Ternary.Clock
