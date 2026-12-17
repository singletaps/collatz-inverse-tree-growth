module

public import Ternary.Trial

/-!
# Concatenation of corrected packets

The cleared numerator is a sum of a row term, a column term and a
schedule-dependent constant. We express this without division by a
four-point identity. The schedule need not be recovered for the inputs
to be determined by the full word.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut

variable {I : Type*} {n l s : ℕ} (A : Alphabet I l s)

def build (c : Fin n → Repair l) (x y : Fin n → I) : List ℕ :=
  A.joint.pack c fun i => (x i,y i)

theorem build_valid (c : Fin n → Repair l) (x y : Fin n → I) : Valid (A.build c x y) :=
  A.joint.pack_valid _ _

@[simp] theorem build_length (c : Fin n → Repair l) (x y : Fin n → I) :
    (A.build c x y).length = width l * n := A.joint.pack_length _ _

theorem build_sum (c : Fin n → Repair l) (x y : Fin n → I) :
    (A.build c x y).sum = A.joint.time c := A.joint.pack_total _ _

@[simp] theorem build_zero (c : Fin 0 → Repair l) (x y : Fin 0 → I) :
    A.build c x y = [] := by simp [build,Tile.pack]

theorem build_push (c : Fin n → Repair l) (x y : Fin n → I) (u : Repair l) (i j : I) :
    A.build (Fin.snoc c u) (Fin.snoc x i) (Fin.snoc y j) =
      A.packet u i j ++ A.build c x y := by
  simp only [build,Tile.pack,List.ofFn_succ',List.concat_eq_append,Fin.snoc_castSucc,
    Fin.snoc_last,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.flatten_cons]
  rfl

theorem build_head (c : Fin (n+1) → Repair l) (x y : Fin (n+1) → I) :
    A.build c x y = A.build (Fin.tail c) (Fin.tail x) (Fin.tail y) ++
      A.packet (c 0) (x 0) (y 0) := by
  rw [build,Tile.pack_succ]
  rfl

theorem recover_inputs {c c' : Fin n → Repair l} {x y x' y' : Fin n → I}
    (h : A.build c x y = A.build c' x' y') : x = x' ∧ y = y' := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ n ih =>
    rw [build_head,build_head] at h
    obtain ⟨ht,hh⟩ := List.append_inj h (by simp)
    obtain ⟨hx,hy⟩ := ih ht
    obtain ⟨hi,hj⟩ := A.recover hh
    exact ⟨(Fin.cons_self_tail x).symm.trans (by rw [hi,hx,Fin.cons_self_tail]),
      (Fin.cons_self_tail y).symm.trans (by rw [hj,hy,Fin.cons_self_tail])⟩

theorem build_row (c : Fin n → Repair l) (x y : Fin n → I) :
    A.build c x y = (A.side true).pack (fun i => (c i,y i)) x := rfl

theorem build_column (c : Fin n → Repair l) (x y : Fin n → I) :
    A.build c x y = (A.side false).pack (fun i => (c i,x i)) y := rfl

theorem packet_add (u : Repair l) (x y X Y : I) :
    num (A.packet u x y) + num (A.packet u X Y) =
    num (A.packet u x Y) + num (A.packet u X y) := by
  simp only [packet_num]
  ring

theorem build_add (c : Fin n → Repair l) (x y X Y : Fin n → I) :
    num (A.build c x y) + num (A.build c X Y) =
    num (A.build c x Y) + num (A.build c X y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [build_head,num_append,A.packet_length,A.build_sum]
    have hp := A.packet_add (c 0) (x 0) (y 0) (X 0) (Y 0)
    have ht := ih (Fin.tail c) (Fin.tail x) (Fin.tail y) (Fin.tail X) (Fin.tail Y)
    linarith only [congrArg (fun z => 2^(A.joint.time (Fin.tail c)) * z) hp,
      congrArg (fun z => 3^width l * z) ht]

theorem quotient_add (t : ℕ) (c : Fin n → Repair l) (x y X Y : Fin n → I)
    (h : extended t (A.build c x y)) (h' : extended t (A.build c X Y))
    (hr : extended t (A.build c x Y)) (hc : extended t (A.build c X y)) :
    quotient t (A.build c x y) + quotient t (A.build c X Y) =
      quotient t (A.build c x Y) + quotient t (A.build c X y) := by
  have he : gap t (A.build c x y) + gap t (A.build c X Y) =
      gap t (A.build c x Y) + gap t (A.build c X y) := by
    simp only [gap,build_sum,build_length]
    have hh := congrArg (Nat.cast : ℕ → ℤ) (A.build_add c x y X Y)
    simp only [Nat.cast_add] at hh
    linarith only [hh]
  rw [gap_quotient h,gap_quotient h',gap_quotient hr,gap_quotient hc] at he
  simp only [build_length,← mul_add] at he
  exact mul_left_cancel₀ (by positivity) he

end Ternary.Clock.Alphabet
