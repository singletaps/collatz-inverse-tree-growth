module

public import Ternary.ModBlock

/-!
# Prefix entropy and reference scores

A conditional block score gives an upper bound for the increment of a
prefix potential. Its logarithmic term is an exact telescoping difference.
-/

@[expose] public section

noncomputable section

namespace Ternary

open Finset Real

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {Q : Ω → ℝ}

omit [Fintype α] in
theorem push_pos_iff (hQ : Law Q) (A : Ω → α) (x : α) :
    0 < push A Q x ↔ ∃ v, A v = x ∧ 0 < Q v := by
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases he : A v = x
    · simp only [he, ite_true] at hv
      exact ⟨v, he, lt_of_le_of_ne (hQ.nonneg _) hv.symm⟩
    · simp [he] at hv
  · rintro ⟨v,rfl,hv⟩
    exact push_pos hQ A hv

omit [Fintype β] in
theorem cond_pos_iff (hQ : Law Q) (P : Ω → α) (X : Ω → β) (s : α) (x : β) :
    0 < cond Q P X s x ↔ ∃ v, P v = s ∧ X v = x ∧ 0 < Q v := by
  constructor
  · intro h
    have hx : 0 < push (pair P X) Q (s,x) := by
      by_contra! hn
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn ((hQ.push _).nonneg _)) h
    obtain ⟨v,hv,hv'⟩ := (push_pos_iff hQ _ _).mp hx
    exact ⟨v,congrArg Prod.fst hv,congrArg Prod.snd hv,hv'⟩
  · rintro ⟨v,rfl,rfl,hv⟩
    exact cond_pos hQ P X hv

theorem condH_le_card (hQ : Law Q) (P : Ω → α) (X : Ω → β) :
    condH Q P X ≤ log (Fintype.card β) := by
  have he : condH Q P X ≤ ∑ s, push P Q s * log (Fintype.card β) := by
    apply sum_le_sum
    intro s _
    rcases ((hQ.push P).nonneg s).eq_or_lt with hs | hs
    · simp [← hs]
    exact mul_le_mul_of_nonneg_left (ent_le_card (hQ.cond P X hs)) hs.le
  rwa [← sum_mul, (hQ.push P).total, one_mul] at he


variable {γ : Type*} [Fintype γ] [DecidableEq γ]

omit [Fintype α] [Fintype γ] in
theorem push_cond (P : Ω → α) (X : Ω → β) (f : β → γ) (s : α) (Q : Ω → ℝ) :
    push f (cond Q P X s) = cond Q P (f ∘ X) s := by
  funext y
  have hi (P : Prop) [Decidable P] (x z : ℝ) :
      (if P then x * z else 0) = (if P then x else 0) * z := by split <;> simp
  simp only [push, cond, div_eq_mul_inv, hi, ← sum_mul]
  congr 1
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (X v)]
  · by_cases h : P v = s <;> simp [pair, h]
  · intro x _ hx
    simp [pair, Ne.symm hx]
  · simp

theorem push_id [DecidableEq Ω] (Q : Ω → ℝ) : push id Q = Q := by
  funext v
  simp [push]

omit [Fintype α] in
theorem push_subsingleton [Subsingleton α] (hQ : Law Q) (P : Ω → α) (x : α) :
    push P Q x = 1 := by
  simp [push, Subsingleton.elim (P _) x, hQ.total]

theorem H_subsingleton [Subsingleton α] (hQ : Law Q) (P : Ω → α) :
    H Q P = 0 := by
  simp [H_eq, push_subsingleton hQ]

namespace ModBlock

variable {p m : ℕ} [NeZero p] {a : ZMod (p^m) → ℝ}
  (X Y : Ω → ZMod (p^m))

/-- Conditional prefix entropy of X given the equally long prefix of Y. -/
def prefixH (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  H Q (past k X Y) - H Q (low k ∘ Y)

/-- The entropy of a new X block given the joint past bounds the increment
of the conditional prefix entropy. -/
theorem prefixH_step (hQ : Law Q) (k D : ℕ) :
    prefixH X Y Q (k+D) - prefixH X Y Q k ≤
      condH Q (past k X Y) (block k D ∘ X) := by
  let P := past k X Y
  let A := block k D ∘ X
  let B := block k D ∘ Y
  have h1 : SameInfo (past (k+D) X Y) (pair P (pair A B)) := by
    intro u v
    simp only [P, A, B, past, pair, Prod.mk.injEq, Function.comp_apply, low_split]
    exact and_and_and_comm
  have h2 : SameInfo (low (k+D) ∘ Y) (pair (low k ∘ Y) B) :=
    fun u v => by simp only [pair, Function.comp_apply, Prod.mk.injEq, low_split, B]
  have he := cond_mono hQ B (P := P) (A := low k ∘ Y)
    (fun u v h => congrArg Prod.snd h)
  rw [condH_eq hQ (low k ∘ Y) B, ← h2.H_eq] at he
  have ht := cond_subadditive hQ P A B
  rw [condH_eq hQ P (pair A B), ← h1.H_eq] at ht
  unfold prefixH
  change _ ≤ condH Q P A
  change H Q (past (k+D) X Y) - H Q (low (k+D) ∘ Y) -
    (H Q P - H Q (low k ∘ Y)) ≤ _
  linarith only [he, ht]

theorem prefixH_step_rev (hQ : Law Q) (k D : ℕ) :
    prefixH Y X Q (k+D) - prefixH Y X Q k ≤
      condH Q (past k X Y) (block k D ∘ Y) := by
  refine (prefixH_step Y X hQ k D).trans (cond_mono hQ _ ?_)
  intro u v h
  simp only [past, pair, Prod.mk.injEq] at h ⊢
  exact h.symm

/-- Log-likelihood of the observed X prefix under a reference distribution. -/
def logMass (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (k : ℕ) : ℝ :=
  ∑ v, Q v * log (push (low k) a (low k (X v)))

theorem logMass_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a) (k D : ℕ) :
    (∑ s, push (past k X Y) Q s * ∑ x, cond Q (past k X Y) (block k D ∘ X) s x *
        log (cond a (low k) (block k D) s.1 x)) =
      logMass X Q a (k+D) - logMass X Q a k := by
  rw [cond_sum hQ (past k X Y) (block k D ∘ X) (fun s x => log (cond a (low k) (block k D) s.1 x)),
      logMass, logMass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  have hx := hs _ (push_pos hQ X hv)
  have he : SameInfo (low (k+D) : ZMod (p^m) → _) (pair (low k) (block k D)) :=
    fun u w => by simp only [pair, Prod.mk.injEq, low_split]
  change Q v * log (push (pair (low k) (block k D)) a (pair (low k) (block k D) (X v))
      / push (low k) a (low k (X v))) = _
  rw [Real.log_div (push_pos ha _ hx).ne' (push_pos ha _ hx).ne', mul_sub, he.mass]

theorem reference_support (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (k D : ℕ) {s : ZMod (p^k) × ZMod (p^k)} (h : 0 < push (past k X Y) Q s) :
    0 < push (low k) a s.1 ∧ Dominated (cond Q (past k X Y) (block k D ∘ X) s)
      (cond a (low k) (block k D) s.1) := by
  constructor
  · obtain ⟨v,rfl,hv⟩ := (push_pos_iff hQ _ _).mp h
    exact push_pos ha _ (hs _ (push_pos hQ X hv))
  · intro x hx
    obtain ⟨v,rfl,rfl,hv⟩ := (cond_pos_iff hQ _ _ _ _).mp hx
    exact cond_pos ha _ _ (hs _ (push_pos hQ X hv))

/-- Prefix score H(X past | Y past) plus q times mean log-reference mass. -/
def potential (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (q : ℝ) (k : ℕ) : ℝ :=
  prefixH X Y Q k + q * logMass X Q a k

/-- Block score using a reference conditioned on X past alone. -/
def score (Q : Ω → ℝ) (a : ZMod (p^m) → ℝ) (q : ℝ) (k D : ℕ)
    (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  let b := cond Q (past k X Y) (block k D ∘ X) s
  ent b + q * ∑ x, b x * log (cond a (low k) (block k D) s.1 x)

theorem potential_step (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    (q : ℝ) (k D : ℕ) :
    potential X Y Q a q (k+D) - potential X Y Q a q k ≤
      ∑ s, push (past k X Y) Q s * score X Y Q a q k D s := by
  have h1 := prefixH_step X Y hQ k D
  have h2 := logMass_step X Y hQ ha hs k D
  unfold condH at h1
  simp only [potential, score, mul_add, sum_add_distrib]
  have hr (u v : ℝ) : u * (q * v) = q * (u * v) := mul_left_comm _ _ _
  simp only [hr, ← mul_sum]
  linarith only [h1, congrArg (fun r : ℝ => q * r) h2]

theorem potential_antitone (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a)
    {q : ℝ} (hq : 1 < q) : Antitone (potential X Y Q a q) := by
  intro k l hkl
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [← sub_nonpos]
  refine (potential_step X Y hQ ha hs q k D).trans (sum_nonpos ?_)
  intro s _
  rcases ((hQ.push (past k X Y)).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  obtain ⟨hp',hs'⟩ := reference_support X Y hQ ha hs k D hp
  have hb := hQ.cond (past k X Y) (block k D ∘ X) hp
  exact mul_nonpos_of_nonneg_of_nonpos hp.le
    ((score_le_ent (ha.cond _ _ hp') hb hs' (by linarith : 0 ≤ q)).trans
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ent_nonneg hb)))

/-- The two prefix mutual informations. -/
def info (Q : Ω → ℝ) (k : ℕ) : ℝ :=
  mi (push (past k X Y) Q) + mi (push (past k (fun v => X v + Y v) Y) Q)

/-- The two mutual informations in a single conditional block law. -/
def blockInfo (Q : Ω → ℝ) (k D : ℕ) (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  let J := cond Q (past k X Y) (current k D X Y) s
  mi J + mi (shear J)

theorem info_step (hQ : Law Q) {k D : ℕ} (h : k+D ≤ m) :
    (∑ s, push (past k X Y) Q s * blockInfo X Y Q k D s) ≤
      info X Y Q (k+D) - info X Y Q k := by
  have h1 := first_step hQ X Y (Nat.le_add_right k D)
  have h2 := sum_step hQ X Y (Nat.le_add_right k D) h
  rw [Nat.add_sub_cancel_left] at h1 h2
  simp only [blockInfo, mul_add, sum_add_distrib, info]
  linarith only [h1, h2]

theorem info_nonneg (hQ : Law Q) (k : ℕ) : 0 ≤ info X Y Q k :=
  add_nonneg (mi_nonneg (hQ.push _)) (mi_nonneg (hQ.push _))

theorem info_le (hQ : Law Q) {k l : ℕ} (hk : k ≤ l) (hl : l ≤ m) :
    info X Y Q k ≤ info X Y Q l := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [← sub_nonneg]
  refine le_trans (sum_nonneg ?_) (info_step X Y hQ hl)
  intro s _
  rcases ((hQ.push (past k X Y)).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  have hj := hQ.cond _ (current k D X Y) hp
  exact mul_nonneg hp.le (add_nonneg (mi_nonneg hj) (mi_nonneg hj.shear))

/-- Entropy of the first digit in a given noise block conditional law. -/
def firstH {D : ℕ} (hD : 0 < D) (Q : Ω → ℝ) (k : ℕ)
    (s : ZMod (p^k) × ZMod (p^k)) : ℝ :=
  ent (push (lowDigit hD) (cond Q (past k X Y) (block k D ∘ Y) s))

theorem firstH_step {D : ℕ} (hD : 0 < D) (hQ : Law Q) (k : ℕ) :
    prefixH Y X Q (k+1) - prefixH Y X Q k ≤
      ∑ s, push (past k X Y) Q s * firstH X Y hD Q k s := by
  refine (prefixH_step_rev X Y hQ k 1).trans_eq ?_
  let P := past k X Y
  have hd : SameInfo (pair P (block k 1 ∘ Y))
      (pair P (lowDigit hD ∘ block k D ∘ Y)) := by
    intro u v
    simp only [pair, Prod.mk.injEq, Function.comp_apply, block, lowDigit,
      map_natCast, ZMod.natCast_eq_natCast_iff, pow_one]
  simp only [firstH, push_cond]
  change condH Q P _ = condH Q P (lowDigit hD ∘ block k D ∘ Y)
  rw [condH_eq hQ, condH_eq hQ, hd.H_eq]

theorem prefixH_zero (hQ : Law Q) : prefixH X Y Q 0 = 0 := by
  have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  rw [prefixH, H_subsingleton hQ, H_subsingleton hQ, sub_zero]

theorem potential_zero (hQ : Law Q) (ha : Law a) (q : ℝ) : potential X Y Q a q 0 = 0 := by
  have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  have he : logMass X Q a 0 = 0 := by
    apply sum_eq_zero
    intro v _
    rw [push_subsingleton ha, log_one, mul_zero]
  rw [potential, prefixH_zero X Y hQ, he, mul_zero, zero_add]

theorem prefixH_end (Q : Ω → ℝ) :
    prefixH X Y Q m = H Q (pair X Y) - H Q Y := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  simp only [prefixH, past, he, Function.id_comp]

theorem info_end (Q : Ω → ℝ) :
    info X Y Q m = mi (push (pair X Y) Q) + mi (push (pair (fun v => X v + Y v) Y) Q) := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  simp only [info, past, he, Function.id_comp]

theorem potential_end (hQ : Law Q) (ha : Law a) (hs : Dominated (push X Q) a) (q : ℝ) :
    potential X Y Q a q m = log (moment q a) - kl (push X Q) (tilt q a) -
      mi (push (pair X Y) Q) := by
  have he : (low m : ZMod (p^m) → ZMod (p^m)) = id := funext low_self
  rw [potential, prefixH_end, mi_push hQ, ← score_identity ha (hQ.push X) hs,
      logMass, he, push_id, push_sum X Q (fun x => log (a x))]
  simp only [id_eq, H]
  ring

end ModBlock

end Ternary
