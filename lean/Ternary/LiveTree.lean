module

public import Ternary.Labels
public import Ternary.Affordable

/-!
# A deterministic tree for each unit target with lowest trit one
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Ternary.Clock.Alphabet

open Words Shortcut Discount Finset

variable {I : Type*} {n r l s : ℕ} (A : Alphabet I l s)

/-- At each leaf the whole rectangle passes a common schedule.
The label `k` charges only the mismatched pairs. -/
def leaf (t : ℕ) (k : ℕ) (P Q : Finset (Fin r → I)) : Prop :=
  ∃ c : Fin r → Repair l, A.joint.time c ≤ base s * r + extra l * k ∧
    ∀ x ∈ P, ∀ y ∈ Q, extended t (A.build c x y)

theorem fee_miss (s : ℕ) (i j : Digit l) :
    fee (repair s (i-j)) ≤ extra l * miss i j := by
  by_cases h : i = j
  · simp [h]
  · simpa [miss,h] using fee_le (repair s (i-j))

theorem time_snoc (c : Fin n → Repair l) (u : Repair l) :
    A.joint.time (Fin.snoc c u) = A.joint.time c + (base s + fee u) := by
  unfold Tile.time
  rw [List.ofFn_succ',List.concat_eq_append,List.sum_append]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,List.sum_singleton]
  rfl

theorem split_tree (t : ℕ) {k : ℕ} {P Q : Finset (Fin r → I)}
    {j : ℕ} {c : Fin j → Repair l} (hjr : j ≤ r) (he : A.live t hjr c P Q)
    (hb : A.joint.time c ≤ base s * j + extra l * k) (hn : j+n = r) :
    Tree (Digit l) (A.leaf t) n k P Q := by
  induction n generalizing j k P Q with
  | zero =>
    rw [Nat.add_zero] at hn
    subst j
    exact .done ⟨c,hb,he⟩
  | succ n ih =>
    by_cases hp : P = ∅
    · exact .empty (.inl hp)
    by_cases hq : Q = ∅
    · exact .empty (.inr hq)
    have hj : j < r := by omega
    obtain ⟨f,g,hfg⟩ := A.label_split (h := hj) he (nonempty_iff_ne_empty.mpr hp)
      (nonempty_iff_ne_empty.mpr hq)
    refine .split f g fun i j' => ?_
    have he' : A.live t hjr c (part P f i) (part Q g j') :=
      fun x hx y hy => he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have hh := A.live_next (h := hj) he' (i-j') (by
      intro x hx y hy
      obtain ⟨hp',hi⟩ := mem_filter.mp hx
      obtain ⟨hq',hj'⟩ := mem_filter.mp hy
      rw [hfg x hp' y hq', hi, hj'])
    refine ih hj hh ?_ (by omega)
    rw [time_snoc,Nat.mul_succ,Nat.mul_add (extra l)]
    have hf := fee_miss s i j'
    omega

theorem unit_tree [Fintype I] {t : ℕ} (ht : t % 3 = 1) (r : ℕ) :
    Tree (Digit l) (A.leaf t) r 0 (univ : Finset (Fin r → I)) univ := by
  refine A.split_tree (j := 0) (c := Fin.elim0) t (Nat.zero_le _) ?_ ?_ (Nat.zero_add _)
  · intro x _ y _
    simp [build_zero,extended, Nat.ModEq,ht]
  · simp [Tile.time]

end Ternary.Clock.Alphabet
