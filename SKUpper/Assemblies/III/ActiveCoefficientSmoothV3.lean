module
public import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import SKUpper.Marked.ParameterIntegral
import SKUpper.Marked.ComparisonJetBound

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SKUpper

private theorem sourceAxis_face_one (a b y : ℝ) :
    sourceAxis (sourceFace a b) 1 y = sourceFace a y := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Function.update, Fin.isValue]

private theorem sourceJet_face_hasDerivWithinAt
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (realized : RealizedSourceChoices D A)
    {factors : List (RawTreeTest D)} (positive : ∀ X ∈ factors, 0 < X.arity)
    {moves : List (Fin 2)} (bound : moves.length < 4) {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivWithinAt (fun t => sourceJet A (sourceFace 0 t) moves factors)
      (sourceJet A (sourceFace 0 x) (moves ++ [1]) factors) (Icc 0 1) x := by
  have h := (jets D K trial domain A realized factors positive moves
      (sourceFace 0 x) 1 bound).2.2
  have hpoint : ((sourceFace 0 x) 1 : ℝ) = x := by
    change (sourceParameter x : ℝ) = x
    simp [sourceParameter, projIcc_of_mem zero_le_one hx]
  simpa only [sourceAxis_face_one, hpoint] using h

private theorem contDiffOn_succ_of_hasDerivWithinAt
    {f g : ℝ → ℝ} {n : ℕ}
    (derivative : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt f (g x) (Icc 0 1) x)
    (regular : ContDiffOn ℝ n g (Icc 0 1)) :
    ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1) := by
  change ContDiffOn ℝ ((n : ℕ∞ω) + 1) f (Icc 0 1)
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
  refine ⟨fun x hx => (derivative x hx).differentiableWithinAt, by simp, ?_⟩
  exact regular.congr fun x hx => (derivative x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)

private theorem sourceJet_face_contDiffOn
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (realized : RealizedSourceChoices D A)
    {factors : List (RawTreeTest D)} (positive : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (n : ℕ) (bound : moves.length + n ≤ 3) :
    ContDiffOn ℝ n (fun x => sourceJet A (sourceFace 0 x) moves factors) (Icc 0 1) := by
  induction n generalizing moves with
  | zero =>
      change ContDiffOn ℝ (0 : ℕ∞ω) _ _
      rw [contDiffOn_zero]
      intro x hx
      exact (sourceJet_face_hasDerivWithinAt jets domain realized positive (by omega) hx).continuousWithinAt
  | succ n ih =>
      have hb : moves.length < 4 := by omega
      exact contDiffOn_succ_of_hasDerivWithinAt
        (fun _ hx => sourceJet_face_hasDerivWithinAt jets domain realized positive hb hx)
        (ih (moves ++ [1]) (by simp; omega))

private theorem originalTestValue_face_contDiffOn
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (realized : RealizedSourceChoices D A) {k : ℕ} (hk : 0 < k)
    (H : HistoryTree k) (P : SourceTest D k) :
    ContDiffOn ℝ (3 : ℕ) (fun x => originalTestValue D (sourceFace 0 x) H.original P) (Icc 0 1) := by
  let X : RawTreeTest D := ⟨k, H, P⟩
  have positive : ∀ Y ∈ [X], 0 < Y.arity := by simpa [X] using hk
  simpa only [sourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    RawTreeTest.value, X] using sourceJet_face_contDiffOn jets domain realized positive [] 3 (by decide)

def ActiveBoundedAxisV3 {Ω : Type*} (n : ℕ) (F : ℕ → ℝ → Ω → ℝ) : Prop :=
  (∀ i ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ z, |F i x z| ≤ C) ∧
  (∀ i < n, ∀ x ∈ Icc (0 : ℝ) 1, ∀ z,
    HasDerivWithinAt (fun t => F i t z) (F (i + 1) x z) (Icc 0 1) x) ∧
  ∀ z, ContinuousOn (fun t => F n t z) (Icc 0 1)

private theorem aestronglyMeasurable_axis_slope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : ℝ → Ω → ℝ} {g : Ω → ℝ} {x : ℝ} (hx : x ∈ Icc 0 1)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (F t) μ)
    (hg : ∀ z, HasDerivWithinAt (fun t => F t z) (g z) (Icc 0 1) x) :
    AEStronglyMeasurable g μ := by
  let L := 𝓝[Icc (0 : ℝ) 1 \ {x}] x
  let Q (t : ℝ) (z : Ω) := slope (fun r => F r z) x (sourceParameter t : ℝ)
  have hQ (t : ℝ) : AEStronglyMeasurable (Q t) μ := by
    simpa only [Q, slope_def_field, div_eq_mul_inv, Pi.sub_apply] using
      ((hF _ (sourceParameter t).2).sub (hF x hx)).mul_const
        ((sourceParameter t : ℝ) - x)⁻¹
  have hQlim (z : Ω) : Tendsto (fun t => Q t z) L (𝓝 (g z)) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp (hg z)).congr'
    filter_upwards [self_mem_nhdsWithin (s := Icc (0 : ℝ) 1 \ {x}) (a := x)] with t ht
    simp [Q, sourceParameter, projIcc_of_mem zero_le_one ht.1]
  have : L.NeBot := by
    dsimp [L]
    rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc_zero_one x hx
  exact aestronglyMeasurable_of_tendsto_ae L hQ (Eventually.of_forall hQlim)

private theorem ActiveBoundedAxisV3.comp {Ω Θ : Type*} {n : ℕ} {F : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 n F) (g : Θ → Ω) : ActiveBoundedAxisV3 n (fun i t z => F i t (g z)) := by
  refine ⟨fun i hi => ?_, fun i hi t ht z => hF.2.1 i hi t ht (g z),
    fun z => hF.2.2 (g z)⟩
  obtain ⟨C, hC, h⟩ := hF.1 i hi
  exact ⟨C, hC, fun t ht z => h t ht (g z)⟩

private theorem ActiveBoundedAxisV3.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {F : ℕ → ℝ → Ω → ℝ} (hF : ActiveBoundedAxisV3 n F)
    (meas : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (F 0 t) μ)
    (i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (F i t) μ := by
  have hm : AEStronglyMeasurable (F i t) μ := by
    induction i generalizing t with
    | zero => exact meas t ht
    | succ i ih =>
        exact aestronglyMeasurable_axis_slope ht
          (fun u hu => ih (by omega) u hu)
          (fun w => hF.2.1 i (by omega) t ht w)
  obtain ⟨C, _, hC⟩ := hF.1 i hi
  exact (integrable_const C).mono' hm (ae_of_all _ fun w => by
    simpa only [Real.norm_eq_abs] using hC t ht w)

private theorem ActiveBoundedAxisV3.integral {Θ : Type*} {Ω : Type} [MeasurableSpace Ω]
    {n : ℕ} {F : ℕ → ℝ → Θ → Ω → ℝ} (hF : ActiveBoundedAxisV3 n fun i t (z : Θ × Ω) =>
      F i t z.1 z.2)
    (μ : Θ → Measure Ω) (finite : ∀ z, IsFiniteMeasure (μ z))
    (mass : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, (μ z).real univ ≤ M)
    (meas : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, AEStronglyMeasurable (F 0 t z) (μ z)) :
    ActiveBoundedAxisV3 n (fun i t z => ∫ w, F i t z w ∂μ z) := by
  have hInt (i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : Θ) :
      Integrable (F i t z) (μ z) := by
    let := finite z
    exact (hF.comp (fun w : Ω => (z, w))).integrable (fun t ht => meas t ht z) i hi t ht
  obtain ⟨M, hM, hmass⟩ := mass
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨C, hC, hbound⟩ := hF.1 i hi
    refine ⟨C * M, mul_nonneg hC hM, fun t ht z => ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := μ z) (C := C)
      (f := F i t z) (ae_of_all _ fun w => by
        simpa only [Real.norm_eq_abs] using hbound t ht (z, w))
    exact (by simpa only [Real.norm_eq_abs] using h : |∫ w, F i t z w ∂μ z| ≤ _).trans
      (mul_le_mul_of_nonneg_left (hmass z) hC)
  · intro i hi t ht z
    let := finite z
    obtain ⟨C, _, hC⟩ := hF.1 (i + 1) (by omega)
    refine Marked.withinIntegral (μ z) (fun s w => F i s z w) (fun s w => F (i + 1) s z w)
      (fun _ => C) (integrable_const C) (fun s hs => hInt i hi.le s hs z) ?_ t ht
    exact ae_of_all _ fun w (s : ℝ) hs => ⟨hF.2.1 i hi s hs (z, w), hC s hs (z, w)⟩
  · intro z t ht
    let := finite z
    obtain ⟨C, _, hC⟩ := hF.1 n le_rfl
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · filter_upwards [self_mem_nhdsWithin (s := Icc (0 : ℝ) 1) (a := t)] with s hs
      exact (hInt n le_rfl s hs z).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin (s := Icc (0 : ℝ) 1) (a := t)] with s hs
      exact ae_of_all _ fun w => by simpa only [Real.norm_eq_abs] using hC s hs (z, w)
    · exact integrable_const C
    · exact ae_of_all _ fun w => hF.2.2 (z, w) t ht

private theorem ActiveBoundedAxisV3.contDiffOn {Ω : Type*} {n : ℕ} {F : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 n F) (z : Ω) : ContDiffOn ℝ n (fun t => F 0 t z) (Icc 0 1) := by
  induction n generalizing F with
  | zero =>
      change ContDiffOn ℝ (0 : ℕ∞ω) _ _
      exact contDiffOn_zero.mpr (hF.2.2 z)
  | succ n ih =>
      apply contDiffOn_succ_of_hasDerivWithinAt (g := fun t => F 1 t z)
        (fun t ht => hF.2.1 0 (by omega) t ht z)
      apply ih (F := fun i t w => F (i + 1) t w)
      exact ⟨fun i hi => hF.1 (i + 1) (by omega),
        fun i hi t ht w => hF.2.1 (i + 1) (by omega) t ht w, hF.2.2⟩

private theorem ActiveBoundedAxisV3.weight {Ω : Type*} {n : ℕ} {F : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 n F) (c : Ω → ℝ) (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |c z| ≤ C) :
    ActiveBoundedAxisV3 n (fun i t z => c z * F i t z) := by
  obtain ⟨C, hC, hb⟩ := hc
  refine ⟨?_, fun i hi t ht z => (hF.2.1 i hi t ht z).const_mul _, fun z => ?_⟩
  · intro i hi
    obtain ⟨B, hB, hbound⟩ := hF.1 i hi
    exact ⟨C * B, mul_nonneg hC hB, fun t ht z => by
      rw [abs_mul]
      exact mul_le_mul (hb z) (hbound t ht z) (abs_nonneg _) hC⟩
  · exact continuousOn_const.mul (hF.2.2 z)

private theorem ActiveBoundedAxisV3.sub {Ω : Type*} {n : ℕ} {F G : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 n F) (hG : ActiveBoundedAxisV3 n G) :
    ActiveBoundedAxisV3 n (fun i t z => F i t z - G i t z) := by
  refine ⟨?_, fun i hi t ht z => (hF.2.1 i hi t ht z).sub (hG.2.1 i hi t ht z),
    fun z => (hF.2.2 z).sub (hG.2.2 z)⟩
  intro i hi
  obtain ⟨C, hC, hf⟩ := hF.1 i hi
  obtain ⟨B, hB, hg⟩ := hG.1 i hi
  exact ⟨C + B, add_nonneg hC hB, fun t ht z =>
    (abs_sub _ _).trans (add_le_add (hf t ht z) (hg t ht z))⟩

private theorem sourceJet_face_boundedAxis {Ω : Type*}
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (realized : RealizedSourceChoices D A)
    {n L : ℕ} (hn : n ≤ 4) {B : ℝ} (hB : 1 ≤ B)
    (factors : Ω → List (RawTreeTest D)) (arity : ∀ z, Marked.rawTestArity (factors z) ≤ L)
    (tests : ∀ z, Marked.rawTestsBounded B (factors z)) :
    ActiveBoundedAxisV3 n (fun i t z => sourceJet A (sourceFace 0 t) (List.replicate i 1) (factors z)) := by
  have positive (z : Ω) (X : RawTreeTest D) (hX : X ∈ factors z) : 0 < X.arity :=
    (tests z X hX).1
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    refine ⟨Marked.sourceJetEnvelope D i L B, Marked.sourceJetEnvelope_nonneg _ _ _ (by linarith),
      fun t _ z => ?_⟩
    have h := Marked.abs_sourceJet_le A (sourceFace 0 t) (List.replicate i 1) (factors z)
      L B hB (arity z) (tests z) fun _ H =>
        (normal D K trial domain.2.1 domain.2.2 (sourceFace 0 t)).2 H.original.depth
          H.original.level H.original.tree H.original.schedule.2.1 H.original.schedule.1
          H.original.schedule.2.2
    simpa only [List.length_replicate] using h
  · intro i hi t ht z
    simpa only [List.replicate_succ', List.replicate_one] using
      sourceJet_face_hasDerivWithinAt jets domain realized (positive z)
        (moves := List.replicate i 1) (by simp; omega) ht
  · cases n with
    | zero =>
        intro z t ht
        exact (sourceJet_face_hasDerivWithinAt jets domain realized (positive z)
          (moves := []) (by decide) ht).continuousWithinAt
    | succ n =>
        intro z
        have h := (jets D K trial domain A realized (factors z) (positive z)
          (List.replicate n 1) (sourceFace 0 0) 1 (by simp; omega)).1
        simpa only [sourceAxis_face_one, List.replicate_succ', List.replicate_one] using h

private theorem SplitRawTreeTest.value_face_contDiffOn
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) {A : SourceChoices D}
    (realized : RealizedSourceChoices D A) (X : SplitRawTreeTest D) (hk : 0 < X.arity) :
    ContDiffOn ℝ (3 : ℕ) X.value (Icc 0 1) :=
  contDiffOn_const.mul (originalTestValue_face_contDiffOn jets domain realized hk X.history X.restTest)

private theorem ActiveBoundedAxisV3.integral_fixed {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {F : ℕ → ℝ → Ω → ℝ} (hF : ActiveBoundedAxisV3 n F)
    (meas : ∀ t ∈ Icc (0 : ℝ) 1, AEStronglyMeasurable (F 0 t) μ) :
    ActiveBoundedAxisV3 n (fun i t (_ : Unit) => ∫ w, F i t w ∂μ) :=
  (hF.comp Prod.snd).integral (fun _ => μ) (fun _ => inferInstance)
    ⟨μ.real univ, measureReal_nonneg, fun _ => le_rfl⟩ (fun t ht _ => meas t ht)

private theorem ActiveBoundedAxisV3.zero {Ω : Type*} (n : ℕ) :
    ActiveBoundedAxisV3 n (fun _ _ (_ : Ω) => 0) :=
  ⟨fun _ _ => ⟨0, le_rfl, by simp⟩,
    fun _ _ t _ _ => hasDerivWithinAt_const t (Icc 0 1) 0, fun _ => continuousOn_const⟩

private theorem ActiveBoundedAxisV3.getD {Ω Θ : Type*} {n : ℕ} {F : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 n F) (g : Θ → Option Ω) :
    ActiveBoundedAxisV3 n (fun i t z => ((g z).map (F i t)).getD 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨C, hC, hb⟩ := hF.1 i hi
    refine ⟨C, hC, fun t ht z => ?_⟩
    cases h : g z with
    | none => simpa [h] using hC
    | some w => simpa [h] using hb t ht w
  · intro i hi t ht z
    cases h : g z with
    | none => simpa [h] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)
    | some w => simpa [h] using hF.2.1 i hi t ht w
  · intro z
    cases h : g z with
    | none => simpa [h] using (continuousOn_const (c := (0 : ℝ)) (s := Icc (0 : ℝ) 1))
    | some w => simpa [h] using hF.2.2 w

private theorem ActiveBoundedAxisV3.add {Ω : Type*} {n : ℕ} {F G : ℕ → ℝ → Ω → ℝ}
    (hF : ActiveBoundedAxisV3 n F) (hG : ActiveBoundedAxisV3 n G) :
    ActiveBoundedAxisV3 n (fun i t z => F i t z + G i t z) := by
  refine ⟨?_, fun i hi t ht z => (hF.2.1 i hi t ht z).add (hG.2.1 i hi t ht z),
    fun z => (hF.2.2 z).add (hG.2.2 z)⟩
  intro i hi
  obtain ⟨C, hC, hf⟩ := hF.1 i hi
  obtain ⟨B, hB, hg⟩ := hG.1 i hi
  exact ⟨C + B, add_nonneg hC hB, fun t ht z =>
    (abs_add_le _ _).trans (add_le_add (hf t ht z) (hg t ht z))⟩

private theorem ActiveBoundedAxisV3.sum {Ω α : Type*} {n : ℕ} {F : α → ℕ → ℝ → Ω → ℝ}
    (s : Finset α) (hF : ∀ a ∈ s, ActiveBoundedAxisV3 n (F a)) :
    ActiveBoundedAxisV3 n (fun i t z => ∑ a ∈ s, F a i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (ActiveBoundedAxisV3.zero n (Ω := Ω))
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

private inductive RankedSlot (v k : ℕ)
  | oldPair (i j : Fin k)
  | oldFresh (i : Fin k) (a : AddressChoice v)
  | separate (a b : AddressChoice v)
  | same (a : AddressChoice v)
  | branch (a : AddressChoice v) (w : ℝ)
  | independent (w : ℝ)

private def RankedSourceTests.read {v k : ℕ} (F : RankedSourceTests v k) : RankedSlot v k → ℝ
  | .oldPair i j => F.oldPair i j
  | .oldFresh i a => F.oldFresh i a
  | .separate a b => F.separate a b
  | .same a => F.same a
  | .branch a w => F.branch a w
  | .independent w => F.independent w

private theorem rankedSourceEvaluation_boundedAxis_fixed {v k n : ℕ}
    (D : Trial) (T : MarkedSkeleton v k) {F : ℕ → ℝ → RankedSourceTests v k}
    (hF : ActiveBoundedAxisV3 n (fun i t s => (F i t).read s))
    (meas : ∀ t ∈ Icc (0 : ℝ) 1, RankedSourceIntegrable D T (F 0 t)) :
    ActiveBoundedAxisV3 n (fun i t (_ : Unit) => rankedSourceEvaluation D T (F i t)) := by
  classical
  let μ := addressRankMeasure D T
  let ν := freeRanks D.s
  let := Marked.finite_addressRankMeasure D T
  let := Marked.freeRanks_finite D
  let c (a : AddressChoice v) := cdf D (choiceAddress D T a).2
  let cutoff (z : AddressChoice v × ℝ) := (choiceAddress D T z.1).2 < freeQuantile D z.2
  let b (z : AddressChoice v × ℝ) : ℝ := if cutoff z then 1 else 0
  have hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, |c a| ≤ C :=
    ⟨1, zero_le_one, fun a => by
      dsimp [c, cdf]
      rw [abs_of_nonneg (Paper.parisiCDF_nonneg _ _)]
      exact Paper.parisiCDF_le_one _ _⟩
  have hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |b z| ≤ C := ⟨1, zero_le_one, fun z => by
    dsimp [b]; split <;> simp⟩
  have hp (a d : Fin k) : ActiveBoundedAxisV3 n (fun i t (_ : Unit) =>
      if a = d then 0 else (F i t).oldPair a d) := by
    by_cases h : a = d
    · simpa only [ite_eq_left h] using (ActiveBoundedAxisV3.zero n (Ω := Unit))
    · simpa only [ite_eq_right h, RankedSourceTests.read] using hF.comp (fun (_ : Unit) => RankedSlot.oldPair a d)
  have hpair := ActiveBoundedAxisV3.sum Finset.univ (fun a _ =>
    ActiveBoundedAxisV3.sum Finset.univ (fun d _ => hp a d))
  have hfresh : ActiveBoundedAxisV3 n (fun i t (_ : Unit) =>
      2 * ∑ l : Fin k, ∫ a, (F i t).oldFresh l a ∂μ) :=
    (ActiveBoundedAxisV3.sum Finset.univ (fun l _ =>
      (hF.comp (RankedSlot.oldFresh l)).integral_fixed
        (fun t ht => ((meas t ht).1 l).aestronglyMeasurable))).weight
          (fun _ => 2) ⟨2, by norm_num, by norm_num⟩
  let g (i : ℕ) (t : ℝ) (z : AddressChoice v × AddressChoice v) :=
    (F i t).separate z.1 z.2
  have hg : ActiveBoundedAxisV3 n g := hF.comp (fun z : AddressChoice v × AddressChoice v => .separate z.1 z.2)
  have hgm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AEStronglyMeasurable (g 0 t) (μ.prod μ) :=
    (meas t ht).2.1.aestronglyMeasurable
  have hsep := hg.integral_fixed hgm
  have hsame : ActiveBoundedAxisV3 n (fun i t (_ : Unit) => ∫ a, c a * (F i t).same a ∂μ) :=
    ((hF.comp RankedSlot.same).weight c hc).integral_fixed
      (fun t ht => (meas t ht).2.2.1.aestronglyMeasurable)
  let f (i : ℕ) (t : ℝ) (z : AddressChoice v × ℝ) :=
    if cutoff z then (F i t).branch z.1 z.2 else 0
  have hbranch_eq (i : ℕ) (t : ℝ) (z : AddressChoice v × ℝ) :
      b z * (F i t).branch z.1 z.2 = f i t z := by
    by_cases h : cutoff z <;> simp [b, f, h]
  have hbr : ActiveBoundedAxisV3 n f := by
    have hweighted := (hF.comp (fun z : AddressChoice v × ℝ =>
      RankedSlot.branch z.1 z.2)).weight b hb
    simpa only [RankedSourceTests.read, hbranch_eq] using hweighted
  have hbMeas (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : AEStronglyMeasurable (f 0 t) (μ.prod ν) :=
    (meas t ht).2.2.2.1.aestronglyMeasurable
  have hindep : ActiveBoundedAxisV3 n (fun i t (_ : Unit) =>
      D.s * ∫ w, (F i t).independent w ∂ν) :=
    ((hF.comp RankedSlot.independent).integral_fixed
      (fun t ht => (meas t ht).2.2.2.2.aestronglyMeasurable)).weight
        (fun _ => D.s) ⟨|D.s|, abs_nonneg _, fun _ => le_rfl⟩
  have htotal := ((((hpair.sub hfresh).add hsep).add hsame).add
    (hbr.integral_fixed hbMeas)).add hindep
  have heq (i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ z, g i t z ∂(μ.prod μ)) = ∫ a, (∫ b, (F i t).separate a b ∂μ) ∂μ :=
    integral_prod _ (hg.integrable hgm i hi t ht)
  have hbrEq (i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ z, f i t z ∂(μ.prod ν)) =
        ∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, (F i t).branch a w ∂ν) ∂μ := by
    rw [integral_prod _ (hbr.integrable hbMeas i hi t ht)]
    congr 1
    funext a
    let s := {w : ℝ | (choiceAddress D T a).2 < freeQuantile D w}
    have hs : MeasurableSet s := measurableSet_lt (measurable_const :
      Measurable fun _ : ℝ => (choiceAddress D T a).2)
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    exact integral_indicator hs
  let rhs (i : ℕ) (t : ℝ) (_ : Unit) :=
    (∑ a : Fin k, ∑ d : Fin k, if a = d then 0 else (F i t).oldPair a d) -
      2 * (∑ l : Fin k, ∫ a, (F i t).oldFresh l a ∂μ) + (∫ z, g i t z ∂(μ.prod μ)) +
      (∫ a, c a * (F i t).same a ∂μ) + (∫ z, f i t z ∂(μ.prod ν)) +
      D.s * (∫ w, (F i t).independent w ∂ν)
  have he (i : ℕ) (hi : i ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      rhs i t () = rankedSourceEvaluation D T (F i t) := by
    unfold rhs
    rw [heq i hi t ht, hbrEq i hi t ht]
    rfl
  change ActiveBoundedAxisV3 n rhs at htotal
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨C, hC, h⟩ := htotal.1 i hi
    refine ⟨C, hC, fun t ht _ => ?_⟩
    change |rankedSourceEvaluation D T (F i t)| ≤ C
    rw [← he i hi t ht]
    exact h t ht ()
  · intro i hi t ht _
    exact ((htotal.2.1 i hi t ht ()).congr_deriv
      (he (i + 1) (by omega) t ht)).congr_of_mem
        (fun u hu => (he i hi.le u hu).symm) ht
  · intro _
    exact (htotal.2.2 ()).congr (fun t ht => (he n le_rfl t ht).symm)

private theorem ActiveBoundedAxisV3.rankedSourceEvaluation {Θ : Type*} {D : Trial} {n L : ℕ}
    {v k : Θ → ℕ} (T : (z : Θ) → MarkedSkeleton (v z) (k z))
    (hk : ∀ z, 0 < k z) (hL : ∀ z, k z ≤ L)
    {F : ℕ → ℝ → (z : Θ) → RankedSourceTests (v z) (k z)}
    (hF : ActiveBoundedAxisV3 n (fun i t (w : (z : Θ) × RankedSlot (v z) (k z)) =>
      (F i t w.1).read w.2))
    (meas : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, RankedSourceIntegrable D (T z) (F 0 t z)) :
    ActiveBoundedAxisV3 n (fun i t z => rankedSourceEvaluation D (T z) (F i t z)) := by
  have hfixed (z : Θ) := rankedSourceEvaluation_boundedAxis_fixed D (T z) (F := fun i t => F i t z)
    (hF.comp (fun s => ⟨z, s⟩)) (fun t ht => meas t ht z)
  refine ⟨?_, fun i hi t ht z => (hfixed z).2.1 i hi t ht (),
    fun z => (hfixed z).2.2 ()⟩
  intro i hi
  obtain ⟨C, hC, hb⟩ := hF.1 i hi
  refine ⟨(4 * (L : ℝ)^2 + 2 * (L : ℝ) + 1) * C, by positivity, fun t ht z => ?_⟩
  have hm := Marked.abs_rankedSourceEvaluation_le D (T z) (hk z) (F i t z) C hC
    (fun a d => hb t ht ⟨z, .oldPair a d⟩) (fun l a => hb t ht ⟨z, .oldFresh l a⟩)
    (fun a b => hb t ht ⟨z, .separate a b⟩) (fun a => hb t ht ⟨z, .same a⟩)
    (fun a w => hb t ht ⟨z, .branch a w⟩) (fun w => hb t ht ⟨z, .independent w⟩)
  have hl : (k z : ℝ) ≤ L := by exact_mod_cast hL z
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ hC)
  gcongr

private def withinTests {v k : ℕ} (f : WithinMove v k → ℝ) : RankedSourceTests v k :=
  { oldPair := fun i j => if h : i ≠ j then f (.oldPair i j h) else 0
    oldFresh := fun i a => f (.oldFresh i a)
    separate := fun a b => f (.separate a b)
    same := fun a => f (.same a)
    branch := fun a w => f (.branch a w)
    independent := fun _ => 0 }

private def WithinMove.fromSlot {v k : ℕ} : RankedSlot v k → Option (WithinMove v k)
  | .oldPair i j => if h : i ≠ j then some (.oldPair i j h) else none
  | .oldFresh i a => some (.oldFresh i a)
  | .separate a b => some (.separate a b)
  | .same a => some (.same a)
  | .branch a w => some (.branch a w)
  | .independent _ => none

private theorem ActiveBoundedAxisV3.withinMoveIntegral {Θ : Type*} {D : Trial} {n L : ℕ}
    {k : Θ → ℕ} (H : (z : Θ) → HistoryTree (k z)) (hk : ∀ z, 0 < k z) (hL : ∀ z, k z ≤ L)
    {F : ℕ → ℝ → (z : Θ) → WithinMove (H z).vertices (k z) → ℝ}
    (hF : ActiveBoundedAxisV3 n (fun i t (w : (z : Θ) × WithinMove (H z).vertices (k z)) =>
      F i t w.1 w.2))
    (meas : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
      RankedSourceIntegrable D (H z).skeleton (withinTests (F 0 t z))) :
    ActiveBoundedAxisV3 n (fun i t z => withinMoveIntegral (D := D) (H z) (F i t z)) := by
  classical
  let V (i : ℕ) (t : ℝ) (z : Θ) := withinTests (F i t z)
  have hV (i : ℕ) (t : ℝ) (z : Θ) (s : RankedSlot (H z).vertices (k z)) :
      (V i t z).read s = ((WithinMove.fromSlot s).map (F i t z)).getD 0 := by
    cases s with
    | oldPair a b =>
        by_cases hab : a ≠ b <;> simp [V, withinTests, RankedSourceTests.read, WithinMove.fromSlot, hab]
    | oldFresh | separate | same | branch | independent => rfl
  have hs : ActiveBoundedAxisV3 n (fun i t (w : (z : Θ) × RankedSlot (H z).vertices (k z)) =>
      (V i t w.1).read w.2) := by
    simpa only [hV, Option.map_map, Function.comp_def] using hF.getD (fun w : (z : Θ) × RankedSlot (H z).vertices (k z) =>
      (WithinMove.fromSlot w.2).map (fun move => ⟨w.1, move⟩))
  exact hs.rankedSourceEvaluation (D := D) (fun z => (H z).skeleton) hk hL meas

private theorem ConnectedAppends.integral_contDiffOn {D : Trial} {k n : ℕ}
    (C : ConnectedAppends D k) (hk : 0 < k)
    {F : ℕ → ℝ → (u : C.FirstChoice) → C.SecondChoice u → ℝ}
    (hF : ActiveBoundedAxisV3 n (fun i t (w : (u : C.FirstChoice) × C.SecondChoice u) => F i t w.1 w.2))
    (sections : ActiveConnectedSectionsV3 C (F 0)) :
    ContDiffOn ℝ n (fun x => C.integral (F 0 x)) (Icc 0 1) := by
  have hInner := hF.withinMoveIntegral (D := D) (L := k + 2) (F := F)
    (fun u : C.FirstChoice => (u.apply C.first).after)
    (fun u => hk.trans_le (Marked.addressedAppend_arity_bounds (u.apply C.first)).1)
    (fun u => (Marked.addressedAppend_arity_bounds (u.apply C.first)).2)
    (fun t ht => (sections t ht).1)
  have hOuter := (hInner.comp (fun w : (_ : Unit) × C.FirstChoice => w.2)).withinMoveIntegral
    (D := D) (L := k) (F := fun i t _ u =>
      withinMoveIntegral (D := D) (u.apply C.first).after (F i t u))
    (fun _ : Unit => C.base) (fun _ => hk) (fun _ => le_rfl)
    (fun t ht _ => (sections t ht).2)
  exact hOuter.contDiffOn ()

private def SplitRawTreeTest.asRaw {D : Trial} (scalar : Bool) (X : SplitRawTreeTest D) :
    RawTreeTest D :=
  ⟨X.arity, X.history, if scalar then X.scalarTest else X.restTest⟩

private theorem splitSourceJet_nil_boundedAxis {Θ : Type*}
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    {n L : ℕ} (hn : n ≤ 4) {B : ℝ} (hB : 1 ≤ B)
    (factors : Θ → List (SplitRawTreeTest D))
    (size : ∀ z, ((factors z).map SplitRawTreeTest.arity).sum ≤ L)
    (tests : ∀ z, ∀ X ∈ factors z, 0 < X.arity ∧
      (∀ σ, |X.scalarTest σ| ≤ B) ∧ ∀ σ, |X.restTest σ| ≤ B) :
    ∃ F : ℕ → ℝ → Θ → ℝ, ActiveBoundedAxisV3 n F ∧
      ∀ t z full, F 0 t z = splitSourceJet A t full [] (factors z) := by
  let raw (s : Bool) (z : Θ) := (factors z).map (SplitRawTreeTest.asRaw s)
  have hSize (s : Bool) (z : Θ) : Marked.rawTestArity (raw s z) ≤ L := by
    simpa only [Marked.rawTestArity, raw, List.map_map, Function.comp_def, SplitRawTreeTest.asRaw]
      using size z
  have hTests (s : Bool) (z : Θ) : Marked.rawTestsBounded B (raw s z) := by
    intro X hx
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hp, hs, hr⟩ := tests z Y hY
    cases s
    · exact ⟨hp, hr⟩
    · exact ⟨hp, hs⟩
  let weight (z : Θ) := sourceJet A (sourceFace 0 0) [] (raw true z)
  have hw : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |weight z| ≤ C := by
    refine ⟨B^L, by positivity, fun z => ?_⟩
    exact Marked.abs_sourceJet_le A (sourceFace 0 0) [] (raw true z) L B hB (hSize true z)
      (hTests true z) fun _ H =>
        (normal D K trial domain.2.1 domain.2.2 (sourceFace 0 0)).2 H.original.depth
          H.original.level H.original.tree H.original.schedule.2.1 H.original.schedule.1
          H.original.schedule.2.2
  have hRest := sourceJet_face_boundedAxis jets normal domain realized hn hB
    (raw false) (hSize false) (hTests false)
  refine ⟨_, hRest.weight weight hw, fun t z full => ?_⟩
  change weight z * sourceJet A (sourceFace 0 t) [] (raw false z) =
    splitSourceJet A t full [] (factors z)
  simp only [weight, raw, sourceJet, splitSourceJet, List.map_map]
  generalize factors z = ys
  induction ys with
  | nil => simp
  | cons X ys ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, RawTreeTest.value,
        SplitRawTreeTest.asRaw, Bool.false_eq_true, ite_false, ite_true, SplitRawTreeTest.value] at *
      rw [← ih]
      ring

private theorem abs_appendRestMoment {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (σ : Fin X.arity → SourceSpin D) :
    |appendRestMoment X false σ| ≤ 4 := by
  have defectBound (q : Level) (u v : SourceSpin D) : |sourceDefect D q u v| ≤ 2 := by
    obtain ⟨hlo, hhi⟩ := Marked.extendedMean_mem_unit D q
    have hrest : |sourceRestOverlap D u v| ≤ 1 := Marked.comparison_abs_overlap_le _ _
    unfold sourceDefect
    have hab := abs_sub (sourceRestOverlap D u v) (extendedMean D q)
    rw [abs_of_nonneg hlo] at hab
    linarith
  simp only [appendRestMoment, restoredDefect, Bool.false_eq_true, ite_false, abs_mul]
  calc
    _ ≤ 2 * 2 := mul_le_mul (defectBound _ _ _) (defectBound _ _ _) (abs_nonneg _) (by norm_num)
    _ = 4 := by norm_num

private theorem abs_rawProtectedTest_rest (D : Trial) (q : Level) (u v : SourceSpin D) :
    |rawProtectedTest D q false u v| ≤ endpointWidth D.N + |clipMean D q| := by
  have widthNonneg : 0 ≤ endpointWidth D.N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hclip (t : ℝ) : |clip (endpointWidth D.N) t| ≤ endpointWidth D.N :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  simp only [rawProtectedTest, Bool.false_eq_true, ite_false]
  exact (abs_sub _ _).trans (add_le_add (hclip _) le_rfl)

set_option maxHeartbeats 500000 in
set_option maxHeartbeats 1200000 in
private theorem weightedConnected_contDiffOn {D : Trial} {k n : ℕ}
    (C : ConnectedAppends D k) (hk : 0 < k) (hasProtected : Bool) (left right : Fin k)
    {F : ℕ → ℝ → ((u : C.FirstChoice) × C.SecondChoice u) → ℝ}
    (hF : ActiveBoundedAxisV3 n F)
    (hBound : ∀ u v, |scalarSourceCumulant D (C.summand u v) left right| ≤ 6)
    (sections : ActiveConnectedSectionsV3 C (fun t u v =>
      scalarSourceCumulant D (C.summand u v) left right * F 0 t ⟨u, v⟩)) :
    ContDiffOn ℝ n (fun t => sourcePrefactor D hasProtected * C.integral (fun u v =>
      scalarSourceCumulant D (C.summand u v) left right * F 0 t ⟨u, v⟩)) (Icc 0 1) := by
  let integrand (i : ℕ) (t : ℝ) (u : C.FirstChoice) (v : C.SecondChoice u) :=
    scalarSourceCumulant D (C.summand u v) left right * F i t ⟨u, v⟩
  have h : ActiveBoundedAxisV3 n (fun i t (w : (u : C.FirstChoice) × C.SecondChoice u) =>
      integrand i t w.1 w.2) :=
    hF.weight (fun w => scalarSourceCumulant D (C.summand w.1 w.2) left right)
      ⟨6, by norm_num, fun w => hBound w.1 w.2⟩
  have hs := C.integral_contDiffOn hk (F := integrand) h sections
  change ContDiffOn ℝ n (fun t => sourcePrefactor D hasProtected * C.integral (integrand 0 t)) (Icc 0 1)
  exact contDiffOn_const.mul hs

private theorem quadraticRestAxes
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    {k L : ℕ} {H : HistoryTree k} {Ω : Type*}
    (X : Ω → ConnectedSummand H) (arity : ∀ z, (X z).arity ≤ L)
    (P : (z : Ω) → SourceTest D (X z).arity)
    {B : ℝ} (hB : 1 ≤ B) (test : ∀ z σ, |P z σ| ≤ B) :
    ∃ F G : ℕ → ℝ → Ω → ℝ, ActiveBoundedAxisV3 2 F ∧ ActiveBoundedAxisV3 2 G ∧
      (∀ t z, F 0 t z =
        originalTestValue D (sourceFace 0 t) (X z).history.original (appendRestMoment (X z) false)) ∧
      ∀ t z, G 0 t z = restCovarianceAt (X z).history (P z) (appendRestMoment (X z) false) t := by
  let testRaw (z : Ω) (p : SourceTest D (X z).arity) : RawTreeTest D :=
    ⟨(X z).arity, (X z).history, p⟩
  let rest (z : Ω) : SourceTest D (X z).arity := appendRestMoment (X z) false
  let f (z : Ω) := [testRaw z (rest z)]
  let g (z : Ω) := [testRaw z (fun σ => P z σ * rest z σ)]
  let h (z : Ω) := [testRaw z (P z), testRaw z (rest z)]
  have hp (z : Ω) : 0 < (X z).arity := Nat.zero_lt_of_lt (X z).first.1.isLt
  have hrest (z : Ω) (σ : Fin (X z).arity → SourceSpin D) : |rest z σ| ≤ 4 * B :=
    (abs_appendRestMoment (X z) σ).trans (by linarith)
  have htest (z : Ω) (σ : Fin (X z).arity → SourceSpin D) : |P z σ| ≤ 4 * B :=
    (test z σ).trans (by linarith)
  have hproduct (z : Ω) (σ : Fin (X z).arity → SourceSpin D) :
      |P z σ * rest z σ| ≤ 4 * B := by
    rw [abs_mul, mul_comm (4 : ℝ)]
    exact mul_le_mul (test z σ) (abs_appendRestMoment (X z) σ) (abs_nonneg _) (by linarith)
  have hnil : Marked.rawTestArity ([] : List (RawTreeTest D)) = 0 := rfl
  have axis (p : Ω → List (RawTreeTest D)) (hsize : ∀ z, Marked.rawTestArity (p z) ≤ L + L)
      (htests : ∀ z, Marked.rawTestsBounded (4 * B) (p z)) :
      ActiveBoundedAxisV3 2 (fun i t z => sourceJet A (sourceFace 0 t) (List.replicate i 1) (p z)) :=
    sourceJet_face_boundedAxis jets normal domain realized (by decide : 2 ≤ 4) (by linarith) p
      hsize htests
  have hf := axis f (fun z => by
    simp only [f, Marked.rawTestArity_cons, hnil, Nat.add_zero, testRaw]
    exact (arity z).trans (Nat.le_add_right _ _)) (fun z => by
    intro Y hY
    simp only [f, List.mem_singleton] at hY
    subst Y
    exact ⟨hp z, hrest z⟩)
  have hg := axis g (fun z => by
    simp only [g, Marked.rawTestArity_cons, hnil, Nat.add_zero, testRaw]
    exact (arity z).trans (Nat.le_add_right _ _)) (fun z => by
    intro Y hY
    simp only [g, List.mem_singleton] at hY
    subst Y
    exact ⟨hp z, hproduct z⟩)
  have hh := axis h (fun z => by
    simp only [h, Marked.rawTestArity_cons, hnil, Nat.add_zero, testRaw]
    exact Nat.add_le_add (arity z) (arity z)) (fun z => by
    intro Y hY
    simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl
    · exact ⟨hp z, htest z⟩
    · exact ⟨hp z, hrest z⟩)
  refine ⟨_, _, hf, hg.sub hh, ?_, ?_⟩
  · intro t z
    simp [f, testRaw, rest, sourceJet, RawTreeTest.value]
  · intro t z
    simp [g, h, testRaw, rest, sourceJet, RawTreeTest.value, restCovarianceAt]

def activeSplitTestsV3 {D : Trial} (X : SplitRawTreeTest D) (C : AddressedSource D X.history)
    (color : Fin 2) (full : Bool) (receive : List (SplitRawTreeTest D) → ℝ) :
    RankedSourceTests X.history.vertices X.arity :=
  { oldPair := fun i j => if h : i ≠ j then receive [X.insert (C.oldPair i j h) color full] else 0
    oldFresh := fun i a => receive [X.insert (C.oldFresh i a) color full]
    separate := fun a b => receive [X.insert (C.separate a b) color full]
    same := fun a => receive [X.insert (C.same a) color full]
    branch := fun a w => receive [X.insert (C.branch a w) color full]
    independent := fun w => receive [X, splitIndependentRawTest D (C.independent w) color full] }

private theorem splitEvaluationFor_boundedAxis_of_sections
    {D : Trial} {n : ℕ} (X : SplitRawTreeTest D) (C : AddressedSource D X.history)
    (color : Fin 2) (full : Bool) {F : ℕ → ℝ → List (SplitRawTreeTest D) → ℝ}
    (hF : ActiveBoundedAxisV3 n F)
    (sections : ∀ t ∈ Icc (0 : ℝ) 1,
      RankedSourceIntegrable D X.history.skeleton (activeSplitTestsV3 X C color full (F 0 t))) :
    ActiveBoundedAxisV3 n (fun i t (_ : Unit) => splitEvaluationFor X C color full (F i t)) := by
  classical
  let receive (s : RankedSlot X.history.vertices X.arity) : Option (List (SplitRawTreeTest D)) :=
    match s with
    | .oldPair i j => if h : i ≠ j then some [X.insert (C.oldPair i j h) color full] else none
    | .oldFresh i a => some [X.insert (C.oldFresh i a) color full]
    | .separate a b => some [X.insert (C.separate a b) color full]
    | .same a => some [X.insert (C.same a) color full]
    | .branch a w => some [X.insert (C.branch a w) color full]
    | .independent w => some [X, splitIndependentRawTest D (C.independent w) color full]
  have he (i : ℕ) (t : ℝ) (s : RankedSlot X.history.vertices X.arity) :
      (activeSplitTestsV3 X C color full (F i t)).read s = ((receive s).map (F i t)).getD 0 := by
    cases s with
    | oldPair a b =>
        by_cases hab : a = b <;> simp [activeSplitTestsV3, RankedSourceTests.read, receive, hab]
    | oldFresh | separate | same | branch | independent => rfl
  have h : ActiveBoundedAxisV3 n (fun i t s => (activeSplitTestsV3 X C color full (F i t)).read s) := by
    simpa only [he] using hF.getD receive
  exact rankedSourceEvaluation_boundedAxis_fixed D X.history.skeleton
    (F := fun i t => activeSplitTestsV3 X C color full (F i t)) h sections

theorem activeSplitSourceProduct_boundedAxisV3_of_sections
    {D : Trial} {n : ℕ} (A : SourceChoices D) (color : Fin 2) (full : Bool)
    {F : ℕ → ℝ → List (SplitRawTreeTest D) → ℝ} (hF : ActiveBoundedAxisV3 n F)
    (sections : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (X : SplitRawTreeTest D) pre post,
      RankedSourceIntegrable D X.history.skeleton
        (activeSplitTestsV3 X (A X.arity X.history) color full (fun ys => F 0 t (pre ++ ys ++ post))))
    (factors : List (SplitRawTreeTest D)) :
    ActiveBoundedAxisV3 n (fun i t (_ : Unit) => splitSourceProduct A color full (F i t) factors) := by
  have aux (xs pre : List (SplitRawTreeTest D)) :
      ActiveBoundedAxisV3 n (fun i t (_ : Unit) =>
        splitSourceProduct A color full (fun ys => F i t (pre ++ ys)) xs) := by
    induction xs generalizing pre with
    | nil => exact ActiveBoundedAxisV3.zero n
    | cons X xs ih =>
        have head := splitEvaluationFor_boundedAxis_of_sections X (A X.arity X.history) color full
          (F := fun i t ys => F i t (pre ++ ys ++ xs)) (hF.comp fun ys => pre ++ ys ++ xs)
          (fun t ht => sections t ht X pre xs)
        have tail := ih (pre ++ [X])
        simpa only [splitSourceProduct, List.append_assoc, List.singleton_append] using head.add tail
  simpa only [List.nil_append] using aux factors []

theorem activeQuadraticSmoothV3_of_sections
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (rows : RowKernelStatement) (transport : VarianceMapTransportStatement)
    (sections : ActiveQuadraticRestorationSectionsV3Statement)
    (D : Trial) (K : Constants D.β) (trial : TrialClass) (domain : sourceTestDomain D K trial)
    (tag : MarkedTest) (p q : Level) (originals : activeOriginalDomain D tag p q) :
    ContDiffOn ℝ 2 (activeQuadratic D tag p q) (Icc 0 1) := by
  obtain ⟨A, hA⟩ := appends.2 D K trial domain
  have chosen := sections D K trial domain tag p q originals
  have packet_arity {k : ℕ} (C : ConnectedAppends D k)
      (u : C.FirstChoice) (v : C.SecondChoice u) : (C.summand u v).arity ≤ k + 4 := by
    have h₁ := (Marked.addressedAppend_arity_bounds (u.apply C.first)).2
    have h₂ := (Marked.addressedAppend_arity_bounds (v.apply (C.second u))).2
    change (v.apply (C.second u)).arity ≤ k + 4
    omega
  have hzero : ContDiffOn ℝ 2 (fun _ : ℝ => (0 : ℝ)) (Icc 0 1) := contDiffOn_const
  cases tag with
  | oneOriginal =>
    unfold activeQuadratic
    by_cases h : Nonempty (singleForkAppendsChoice D p)
    · let C := (Classical.choice h).val
      let X (w : (u : C.FirstChoice) × C.SecondChoice u) := C.summand w.1 w.2
      obtain ⟨F, _, hF, _, hF_eq, _⟩ := quadraticRestAxes jets normal domain hA X
        (fun w => packet_arity C w.1 w.2) (fun _ _ => 1) (B := 1) le_rfl (fun _ _ => by norm_num)
      have data : ActiveConnectedSectionsV3 C (fun t u v =>
          scalarSourceCumulant D (C.summand u v) 0 1 * F 0 t ⟨u, v⟩) := by
        simpa only [hF_eq, X, C, activeQuadraticRestMomentV3] using chosen h
      have hF' := weightedConnected_contDiffOn C (by decide) false 0 1 hF
        (fun u v => activeScalarCumulant_abs_le_sixV3 rows transport domain (C.summand u v) 0 1) data
      simpa only [dite_eq_left h, connectedQuadraticWith, hF_eq, X, C, Nat.cast_ofNat] using hF'
    · simpa [h] using hzero
  | protectedPair =>
    unfold activeQuadratic
    by_cases h : Nonempty (protectedAppendsChoice D p q)
    · let C := (Classical.choice h).val
      let X (w : (u : C.FirstChoice) × C.SecondChoice u) := C.summand w.1 w.2
      let P (w : (u : C.FirstChoice) × C.SecondChoice u) : SourceTest D (X w).arity :=
        fun σ => rawProtectedTest D q false (σ ((X w).original 2)) (σ ((X w).original 3))
      let B := 1 + (endpointWidth D.N + |clipMean D q|)
      have hB : 1 ≤ B := le_add_of_nonneg_right (by unfold endpointWidth; positivity)
      obtain ⟨_, G, _, hG, _, hG_eq⟩ := quadraticRestAxes jets normal domain hA X
        (fun w => packet_arity C w.1 w.2) P hB (fun w σ =>
          (abs_rawProtectedTest_rest D q _ _).trans (by dsimp [B]; linarith))
      have data : ActiveConnectedSectionsV3 C (fun t u v =>
          scalarSourceCumulant D (C.summand u v) 0 1 * G 0 t ⟨u, v⟩) := by
        simpa only [hG_eq, activeQuadraticRestMomentV3, X, P] using chosen h
      have hG' := weightedConnected_contDiffOn C (by decide) true 0 1 hG
        (fun u v => activeScalarCumulant_abs_le_sixV3 rows transport domain (C.summand u v) 0 1) data
      simpa only [dite_eq_left h, connectedQuadraticWith, hG_eq, X, P, C, Nat.cast_ofNat] using hG'
    · simpa [h] using hzero

def ActiveCubicSplitAxesSmoothV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ContDiffOn ℝ 1 (fun x => activeSplitCorner D tag p q [0,0,0] x false) (Icc 0 1) ∧
      ContDiffOn ℝ 1 (fun x => activeSplitCorner D tag p q [0,1,1] x false) (Icc 0 1)

def ActiveRestorationAxisSmoothV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ContDiffOn ℝ 1 (fun x => quadraticRestorationSlope D tag p q x false) (Icc 0 1)

theorem activeCoefficientSmoothnessV3_of_split_axes
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (rows : RowKernelStatement) (transport : VarianceMapTransportStatement)
    (sections : ActiveQuadraticRestorationSectionsV3Statement)
    (split : ActiveCubicSplitAxesSmoothV3Statement) (rest : ActiveRestorationAxisSmoothV3Statement) :
    ActiveCoefficientSmoothnessStatement := by
  intro D K trial domain tag p q originals
  refine ⟨activeQuadraticSmoothV3_of_sections appends jets normal rows transport sections
    D K trial domain tag p q originals, ?_⟩
  obtain ⟨hPure, hMixed⟩ := split D K trial domain tag p q originals
  simpa only [activeCubic] using
    (contDiffOn_const.mul ((hPure.div_const (6 : ℝ)).sub (hMixed.div_const (2 : ℝ)))).sub
      (rest D K trial domain tag p q originals)

end SKUpper
