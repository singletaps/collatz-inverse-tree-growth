module

public import Ternary.Gibbs

/-!
# Rigidity of one block in a prime power ring

The argument uses nonzero probabilities for only two noise atoms. Their
difference is a unit, hence generates the full additive group.
-/

@[expose] public section

noncomputable section

namespace Ternary
open Finset Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Distribution of the discrete statistic f. -/
def push [DecidableEq κ] (f : ι → κ) (a : ι → ℝ) (j : κ) : ℝ :=
  ∑ i, if f i = j then a i else 0

theorem Law.push [DecidableEq κ] {a : ι → ℝ} (ha : Law a) (f : ι → κ) :
    Law (Ternary.push f a) where
  nonneg j := by
    apply sum_nonneg
    intro i _
    split
    · exact ha.nonneg i
    · exact le_rfl
  total := by
    unfold Ternary.push
    rw [sum_comm]
    simpa using ha.total

theorem exists_distinct_of_ent_pos [DecidableEq κ] {a : ι → ℝ} (ha : Law a)
    {f : ι → κ} (h : 0 < ent (push f a)) :
    ∃ u v, 0 < a u ∧ 0 < a v ∧ f u ≠ f v := by
  obtain ⟨u,hu⟩ := ha.exists_pos
  by_contra hn
  have eq (j : κ) : push f a j = if f u = j then 1 else 0 := by
    calc
      push f a j = ∑ i, if f u = j then a i else 0 := by
        apply sum_congr rfl
        intro i _
        rcases (ha.nonneg i).eq_or_lt with hi | hi
        · simp [← hi]
        have hv : f u = f i := by
          by_contra he
          exact hn ⟨u, i, hu, hi, he⟩
        rw [hv]
      _ = _ := by by_cases hj : f u = j <;> simp [hj, ha.total]
  have hz : ent (push f a) = 0 := by
    unfold ent
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro j _
    rw [eq]
    split <;> simp
  exact h.ne' hz

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem mi_rigid_translation {Q : G × G → ℝ} (hQ : Law Q)
    (hzero : mi Q + mi (shear Q) = 0)
    {u v : G} (hu : 0 < right Q u) (hv : 0 < right Q v) (x : G) :
    left Q (x + (u-v)) = left Q x := by
  have h1 := (mi_zero_iff hQ).mp (by linarith [mi_nonneg hQ, mi_nonneg hQ.shear])
  have h2 := (mi_zero_iff hQ.shear).mp (by linarith [mi_nonneg hQ, mi_nonneg hQ.shear])
  have he (w : G) (hw : 0 < right Q w) (a : G) :
      left Q a = left (shear Q) (a+w) := by
    apply mul_right_cancel₀ hw.ne'
    calc
      _ = Q (a,w) := (congrFun h1 (a,w)).symm
      _ = shear Q (a+w,w) := by simp [shear]
      _ = _ := by
        have H := congrFun h2 (a+w,w)
        rw [shear_right] at H
        exact H
  rw [he v hv, he u hu]
  simp [add_assoc]

/-- Reduction to the lowest base-p digit. -/
def lowDigit {p D : ℕ} (hD : 0 < D) (x : ZMod (p^D)) : ZMod p :=
  ZMod.castHom (dvd_pow_self p hD.ne') (ZMod p) x

theorem unit_difference {p D : ℕ} [Fact p.Prime] (hD : 0 < D) {u v : ZMod (p^D)}
    (h : lowDigit hD u ≠ lowDigit hD v) : IsUnit (u-v) := by
  let t := u-v
  have ht : lowDigit hD t ≠ 0 := by
    unfold lowDigit t
    rw [map_sub]
    exact sub_ne_zero.mpr h
  have hc : (t.val : ZMod p) ≠ 0 := by
    have he : lowDigit hD t = (t.val : ZMod p) := by
      unfold lowDigit
      have he := congrArg (ZMod.castHom (dvd_pow_self p hD.ne') (ZMod p))
        (ZMod.natCast_zmod_val t)
      rw [map_natCast] at he
      exact he.symm
    exact he ▸ ht
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow (p:=p) (a:=t.val) Fact.out hD).mpr
    (mt (ZMod.natCast_eq_zero_iff _ _).mpr hc)
  rw [ZMod.natCast_zmod_val] at hu
  exact hu

theorem constant_of_unit_period {m : ℕ} [NeZero m] (f : ZMod m → ℝ)
    {a : ZMod m} (ha : IsUnit a) (h : ∀ x, f (x+a) = f x) (z : ZMod m) :
    f z = f 0 := by
  have hn (n : ℕ) : f (n • a) = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, h, ih]
  have hz := hn (z * a⁻¹).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, mul_comm a⁻¹ a,
    ZMod.mul_inv_of_unit a ha, mul_one] at hz
  exact hz

theorem ent_constant {a : ι → ℝ} (ha : Law a) {c : ℝ} (hc : ∀ x, a x = c) :
    ent a = Real.log (Fintype.card ι) := by
  have hm : (Fintype.card ι : ℝ) * c = 1 := by
    simpa only [hc, sum_const, card_univ, nsmul_eq_mul] using ha.total
  have he : ∑ i, a i * log (a i) = (∑ i, a i) * log c := by
    rw [sum_mul]
    exact sum_congr rfl (by intro i _; rw [hc i])
  rw [ent, he, ha.total, one_mul]
  have hi : c = (Fintype.card ι : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hm
  rw [hi, log_inv, neg_neg]

/-- Exact rigidity. Positive entropy of the lowest digit forces the two
independences to make the entire first marginal uniform. -/
theorem exact_rigidity {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {Q : ZMod (p^D) × ZMod (p^D) → ℝ} (hQ : Law Q)
    (h : 0 < ent (push (lowDigit hD) (right Q)))
    (hzero : mi Q + mi (shear Q) = 0) :
    (∀ x, left Q x = left Q 0) ∧ ent (left Q) = (D : ℝ) * log p := by
  obtain ⟨u,v,hu,hv,hd⟩ := exists_distinct_of_ent_pos hQ.right h
  have hm := constant_of_unit_period (left Q) (unit_difference hD hd)
    (mi_rigid_translation hQ hzero hu hv)
  refine ⟨hm, ?_⟩
  rw [ent_constant hQ.left hm, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem law_compact (α : Type*) [Fintype α] : IsCompact {a : α → ℝ | Law a} := by
  have hc : IsClosed {a : α → ℝ | Law a} := by
    have he : {a : α → ℝ | Law a} =
        {a | ∀ i, 0 ≤ a i} ∩ {a | ∑ i, a i = 1} := by
      ext x
      exact ⟨fun h => ⟨h.nonneg, h.total⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [he, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : α → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro a ha
  exact ⟨fun i => ha.nonneg i, fun i => ha.le_one i⟩

theorem continuous_ent : Continuous (ent (ι := ι)) :=
  (continuous_finsetSum _ fun i _ => continuous_mul_log.comp (continuous_apply i)).neg

omit [Fintype ι] in
theorem continuous_left : Continuous (left (ι := ι) (κ := κ)) :=
  continuous_pi fun x => continuous_finsetSum _ fun y _ => continuous_apply (x, y)

omit [Fintype κ] in
theorem continuous_right : Continuous (right (ι := ι) (κ := κ)) :=
  continuous_pi fun y => continuous_finsetSum _ fun x _ => continuous_apply (x, y)

omit [Fintype κ] in
theorem continuous_push [DecidableEq κ] (f : ι → κ) : Continuous (push f) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  by_cases hj : f i = j
  · simp only [hj, ite_true]
    exact continuous_apply i
  · simp only [hj, ite_false]
    exact continuous_const

omit [Fintype G] in
theorem continuous_shear : Continuous (shear (G := G)) :=
  continuous_pi fun z => continuous_apply (z.1 - z.2, z.2)

/-- The entropy formula extends continuously to the ambient vector space. -/
def miExt (Q : ι × κ → ℝ) : ℝ := ent (left Q) + ent (right Q) - ent Q

theorem continuous_miExt : Continuous (miExt (ι := ι) (κ := κ)) :=
  ((continuous_ent.comp continuous_left).add (continuous_ent.comp continuous_right)).sub
    continuous_ent

theorem log_prime_pos (p : ℕ) [hp : Fact p.Prime] : 0 < log p := by
  apply Real.log_pos
  exact_mod_cast hp.out.one_lt

/-- Rigidity on a prime power block, in nats. The threshold is independent
of the joint law, including the choice of its support. -/
theorem block_rigidity {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ k : ℝ, 0 < k ∧ ∀ Q : ZMod (p^D) × ZMod (p^D) → ℝ, Law Q →
      δ * log p ≤ ent (push (lowDigit hD) (right Q)) →
      mi Q + mi (shear Q) ≤ k → (1-ξ) * D * log p ≤ ent (left Q) := by
  let R := ZMod (p^D)
  let bad : Set (R × R → ℝ) :=
    ({Q | Law Q} ∩ {Q | δ * log p ≤ ent (push (lowDigit hD) (right Q))}) ∩
    {Q | ent (left Q) ≤ (1-ξ) * D * log p}
  have hc : IsCompact bad := by
    refine ((law_compact _).inter_right ?_).inter_right ?_
    · exact isClosed_le continuous_const
        (continuous_ent.comp ((continuous_push _).comp continuous_right))
    · exact isClosed_le (continuous_ent.comp continuous_left) continuous_const
  by_cases hb : bad.Nonempty
  · let F := fun Q : R × R → ℝ => miExt Q + miExt (shear Q)
    have hf : Continuous F := continuous_miExt.add (continuous_miExt.comp continuous_shear)
    have he (Q : R × R → ℝ) (h : Law Q) : F Q = mi Q + mi (shear Q) := by
      rw [mi_ent h, mi_ent h.shear]
      rfl
    obtain ⟨Q, hQ, hmin⟩ := hc.exists_isMinOn hb hf.continuousOn
    have h : Law Q := hQ.1.1
    have hp := log_prime_pos p
    have hpos : 0 < F Q := by
      rw [he Q h]
      refine lt_of_le_of_ne (add_nonneg (mi_nonneg h) (mi_nonneg h.shear)) ?_
      intro hz
      have hm := (exact_rigidity hD h ((mul_pos hδ hp).trans_le hQ.1.2) hz.symm).2
      have hlt := mul_pos (mul_pos hξ (Nat.cast_pos.mpr hD : 0 < (D : ℝ))) hp
      linarith [show ent (left Q) ≤ (1-ξ) * D * log p from hQ.2]
    refine ⟨F Q / 2, half_pos hpos, ?_⟩
    intro P hP heP hs
    by_contra! hlt
    have hi := isMinOn_iff.mp hmin P ⟨⟨hP, heP⟩, hlt.le⟩
    rw [he P hP] at hi
    exact (not_le_of_gt (half_lt_self hpos)) (hi.trans hs)
  · refine ⟨1, one_pos, ?_⟩
    intro P hP heP _
    by_contra! hlt
    exact hb ⟨P, ⟨hP, heP⟩, hlt.le⟩

/-- Lemma 2 in the base-p normalization of the manuscript. -/
theorem block_rigidity_base {p D : ℕ} [Fact p.Prime] (hD : 0 < D)
    {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ k : ℝ, 0 < k ∧ ∀ Q : ZMod (p^D) × ZMod (p^D) → ℝ, Law Q →
      δ ≤ ent (push (lowDigit hD) (right Q)) / log p →
      mi Q / log p + mi (shear Q) / log p ≤ k →
      (1-ξ) * D ≤ ent (left Q) / log p := by
  obtain ⟨k, hk, hr⟩ := block_rigidity (p := p) hD hδ hξ
  have hp := log_prime_pos p
  refine ⟨k / log p, div_pos hk hp, ?_⟩
  intro Q hQ h hmi
  rw [← add_div, div_le_div_iff_of_pos_right hp] at hmi
  exact (le_div_iff₀ hp).mpr (hr Q hQ ((le_div_iff₀ hp).mp h) hmi)

end Ternary
