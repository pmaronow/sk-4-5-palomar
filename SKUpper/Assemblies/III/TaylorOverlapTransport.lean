module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.PositiveTaylorPriceParts
public import SKUpper.Definitions.Local.II.TailData

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped ENNReal ProbabilityTheory
namespace SKUpper

abbrev TaylorSourceRecord (D : Trial) {l : ℕ} (G : OriginalTree l) :=
  Couplings ((D.N - 1) + 2) × FiniteTerminalGenealogy.Records
    (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree

private def recordSpins (D : Trial) {l : ℕ} (G : OriginalTree l) :
    TaylorSourceRecord D G → Fin l → SourceSpin D :=
  fun y a => spinAt (G.labels a) y.2

private theorem measurable_recordSpins (D : Trial) {l : ℕ} (G : OriginalTree l) :
    Measurable (recordSpins D G) :=
  Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd

private theorem integrable_recordTest (D : Trial) {l : ℕ} (G : OriginalTree l)
    (μ : Measure (TaylorSourceRecord D G)) [IsFiniteMeasure μ] (P : SourceTest D l) :
    Integrable (fun y => P (recordSpins D G y)) μ :=
  (Integrable.of_finite : Integrable P (μ.map (recordSpins D G))).comp_measurable
    (measurable_recordSpins D G)

theorem sourceEndpoint_overlapMoment (r : ℕ) (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (hD : sourceTestDomain D K trial)
    {l : ℕ} (hl : 0 < l) (G : OriginalTree l) (i j : Fin l) (hij : i ≠ j)
    (color : Fin 2) :
    let q := meetLevel G.level (G.labels i) (G.labels j)
    let ζ := sourceAxis (fun _ => 0) color 1
    IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree) ∧
    originalTestValue D ζ G
      (fun σ => |sourceFullOverlap D color (σ i) (σ j) - expectedSelfOverlap D q| ^ r) =
      momentPower D q .overlap r := by
  intro q ζ
  let read := fun (y : TaylorSourceRecord D G) (a : Fin l) =>
    sourcePhysicalSpin D color (recordSpins D G y a)
  let pair := fun (σ : Fin l → Configuration D.N) => (σ i, σ j)
  let cost := fun (z : Configuration D.N × Configuration D.N) =>
    |overlap D.N z.1 z.2 - expectedSelfOverlap D q| ^ r
  have hread : Measurable read := by
    apply measurable_pi_iff.mpr
    intro a
    exact (measurable_of_finite (sourcePhysicalSpin D color)).comp
      ((measurable_observationLeafSpin G.tree (G.labels a)).comp measurable_snd)
  have hpair : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hcost : Measurable cost := measurable_of_finite cost
  obtain ⟨hoverlap, _, hlaw⟩ := endpoint D K trial hD l G hl color
  have hmap : (sourcePhysicalSpinsLaw D G color).map pair = (replicaLaw D q).map Prod.snd :=
    hlaw i j hij
  have : IsProbabilityMeasure (replicaLaw D q) :=
    vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have : IsProbabilityMeasure ((sourcePhysicalSpinsLaw D G color).map pair) := by
    rw [hmap]
    infer_instance
  have : IsProbabilityMeasure (sourcePhysicalSpinsLaw D G color) :=
    Measure.isProbabilityMeasure_of_map hpair.aemeasurable
  have : IsProbabilityMeasure ((rawLaw (twoProbeRow D ζ) G.level G.tree).map read) :=
    ‹IsProbabilityMeasure (sourcePhysicalSpinsLaw D G color)›
  refine ⟨Measure.isProbabilityMeasure_of_map hread.aemeasurable, ?_⟩
  calc
    _ = ∫ y, cost (pair (read y)) ∂rawLaw (twoProbeRow D ζ) G.level G.tree := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change |sourceFullOverlap D color _ _ - expectedSelfOverlap D q| ^ r = _
        rw [hoverlap]
        rfl
    _ = ∫ σ, cost (pair σ) ∂sourcePhysicalSpinsLaw D G color :=
      (integral_map hread.aemeasurable (hcost.comp hpair).aestronglyMeasurable).symm
    _ = ∫ z, cost z ∂(sourcePhysicalSpinsLaw D G color).map pair :=
      (integral_map hpair.aemeasurable hcost.aestronglyMeasurable).symm
    _ = ∫ z, cost z ∂(replicaLaw D q).map Prod.snd := by rw [hmap]
    _ = momentPower D q .overlap r :=
      integral_map measurable_snd.aemeasurable hcost.aestronglyMeasurable

theorem sourcePositive_overlapMoment (r : ℕ) (raw : RawPositiveComparisonV2Statement)
    (β : ℝ) (hβ : 1 < β) (l : ℕ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
        D.β = β → sourceTestDomain D K trial →
        ∀ (H : HistoryTree l),
        ∀ (i j : Fin l), i ≠ j → ∀ (color : Fin 2) (ζ : SourceParameters),
          let q := meetLevel H.original.level (H.original.labels i) (H.original.labels j)
          originalTestValue D ζ H.original
            (fun σ => |sourceFullOverlap D color (σ i) (σ j) - expectedSelfOverlap D q| ^ r) ≤
            C * momentPower D q .overlap r := by
  obtain ⟨C, _, hC⟩ := raw.1.1 β hβ l hl
  refine ⟨Real.exp (2 * C), Real.exp_pos _, ?_⟩
  intro D K trial heq hD H i j hij color ζ q
  let P : SourceTest D l := fun σ =>
    |sourceFullOverlap D color (σ i) (σ j) - expectedSelfOverlap D q| ^ r
  have hp : ∀ σ, 0 ≤ P σ := fun _ => pow_nonneg (abs_nonneg _) _
  have hc := (hC D K trial heq hD H P hp).2.2 ζ (sourceAxis (fun _ => 0) color 1)
  exact hc.trans_eq (congrArg (fun x => Real.exp (2 * C) * x)
    (sourceEndpoint_overlapMoment r raw.2 hD hl H.original i j hij color).2)

theorem sourcePositive_restMoment (r : ℕ) (hr : 1 ≤ r) (raw : RawPositiveComparisonV2Statement)
    (β : ℝ) (hβ : 1 < β) (l : ℕ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
    D.β = β → sourceTestDomain D K trial →
    ∀ (H : HistoryTree l) (ζ : SourceParameters) (_color : Fin 2) (i j : Fin l), i ≠ j →
    let q := meetLevel H.original.level (H.original.labels i) (H.original.labels j)
    q ∈ freeSupport D → q ≠ 1 →
    originalTestValue D ζ H.original (fun σ => |sourceDefect D q (σ i) (σ j)| ^ r) ≤
      C * (momentPower D q .overlap r + (D.N : ℝ)⁻¹ ^ r) := by
  obtain ⟨C, hC, compare⟩ := raw.1.2 β hβ l r hl hr
  refine ⟨C, hC, ?_⟩
  intro D K trial hD domain H ζ color i j hij
  dsimp only
  let q := meetLevel H.original.level (H.original.labels i) (H.original.labels j)
  change q ∈ freeSupport D → q ≠ 1 → _
  intro hq hq1
  have hmean : extendedMean D q = expectedSelfOverlap D q := by
    have ha : (q : ℝ) ∈ clockAnchors D := Or.inl ⟨q, hq, rfl⟩
    have hne : (q : ℝ) ≠ 1 := fun h => hq1 (Subtype.ext h)
    simp only [extendedMean, ha, ite_true, anchorMean, hne, ite_false]
    by_cases hzero : (q : ℝ) = 0
    · rw [ite_eq_left hzero, show q = 0 from Subtype.ext hzero]
      exact (vectorMeanOverlap_zero D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).symm
    · rw [ite_eq_right hzero, projIcc_of_mem _ q.property]
  have h := (compare D K trial hD domain H i j color ζ (expectedSelfOverlap D q)).1
  rw [(sourceEndpoint_overlapMoment r raw.2 domain hl H.original i j hij color).2] at h
  change originalTestValue D ζ H.original (fun σ => |sourceDefect D q (σ i) (σ j)| ^ r) ≤
    C * (momentPower D q .overlap r + (D.N : ℝ)⁻¹ ^ r)
  simpa only [sourceDefect, hmean] using h

private theorem physical_replica_pair_law (D : Trial) (ht : oldTime D < 1) (q : Level) :
    (replicaLaw D q).map Prod.snd =
      (anisotropicBinarySpinProbability
        (standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht)
        D.profile.val D.s q : Measure _) := by
  let S := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let proj := fun z : VectorMarkedSample D.N × CavityThreeTerminalSpins D.N => z.2.1
  have hproj : Measurable proj := measurable_fst.comp measurable_snd
  have h := congrArg (Measure.map proj)
    (standardSKOffDiagonalThreeDescendantLaw (n := D.N) D.profile.val D.β (oldTime D)
      D.s D.positiveBeta.ne' ht q)
  change ((cavityThreeDescendantLaw S D.profile.val D.s q).map cavityThreeEndpointCompression).map proj =
    ((cavityVectorThreeDescendantLaw D.profile.val D.β (oldTime D) D.s ht.le q).map
      cavityVectorThreeRemoveDiagonal).map proj at h
  rw [Measure.map_map hproj measurable_cavityThreeEndpointCompression,
    Measure.map_map hproj measurable_cavityVectorThreeRemoveDiagonal] at h
  unfold replicaLaw
  rw [← cavityVectorThreeDescendantLaw_pair_projection, anisotropicBinarySpinProbability_eq_fresh_pair,
    ← cavityThreeDescendantLaw_pair_projection]
  simpa only [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst),
    Function.comp_def, Prod.map_snd, proj, S, cavityThreeEndpointCompression,
    cavityVectorThreeRemoveDiagonal] using h.symm

theorem integrable_overlapMoment (D : Trial) (hρ : 0 < D.ρ) (r : ℕ) :
    Integrable (fun q => momentPower D q .overlap r) (freeMeasure D) := by
  have ht : oldTime D < 1 := sub_lt_self _ hρ
  let S := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' ht
  let f : Level × (Configuration D.N × Configuration D.N) → ℝ := fun z =>
    |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D z.1| ^ r
  have hmean : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hF : Continuous f :=
    (((continuous_of_discreteTopology (f := Function.uncurry (overlap D.N))).comp continuous_snd).sub
      (hmean.comp continuous_fst)).abs.pow r
  have hEq (q : Level) : momentPower D q .overlap r =
      ∫ u, f (q, u) ∂(anisotropicBinarySpinProbability S D.profile.val D.s q : Measure _) := by
    rw [← physical_replica_pair_law D ht]
    have hu : Measurable (fun u : Configuration D.N × Configuration D.N => f (q, u)) :=
      measurable_of_finite _
    exact (integral_map (μ := replicaLaw D q) measurable_snd.aemeasurable hu.aestronglyMeasurable).symm
  have hcont : Continuous (fun q => momentPower D q .overlap r) := by
    simp only [hEq]
    exact continuous_integral_probability_family f hF _
      (continuous_anisotropicBinarySpinProbability_split S D.profile.val D.s)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  simpa only [IntegrableOn, Measure.restrict_univ] using
    hcont.continuousOn.integrableOn_compact (μ := freeMeasure D) isCompact_univ

theorem sourcePositive_threeDefects (raw : RawPositiveComparisonV2Statement)
    (β : ℝ) (hβ : 1 < β) (l : ℕ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
        D.β = β → sourceTestDomain D K trial → ∀ (H : HistoryTree l)
          (i j : Fin 3 → Fin l), (∀ a, i a ≠ j a) →
          ∀ (ζ : SourceParameters) (F : SourceTest D l) (B : ℝ), (∀ σ, |F σ| ≤ B) →
        let G := H.original
        let mark := fun a => meetLevel G.level (G.labels (i a)) (G.labels (j a))
        let defect := fun a (σ : Fin l → SourceSpin D) =>
          sourceFullOverlap D 1 (σ (i a)) (σ (j a)) - expectedSelfOverlap D (mark a)
        |originalTestValue D ζ G (fun σ => F σ * (defect 0 σ * defect 1 σ * defect 2 σ))| ≤
          C * B * (momentPower D (mark 0) .overlap 3 + momentPower D (mark 1) .overlap 3 +
            momentPower D (mark 2) .overlap 3) := by
  obtain ⟨C, _, hC⟩ := raw.1.1 β hβ l hl
  refine ⟨Real.exp (2 * C) / 3, by positivity, ?_⟩
  intro D K trial heq domain H i j hij ζ F B hF G mark defect
  let η := sourceAxis (fun _ => 0) 1 1
  let μ := rawLaw (twoProbeRow D η) G.level G.tree
  let P : SourceTest D l := fun σ => F σ * (defect 0 σ * defect 1 σ * defect 2 σ)
  let Q : Fin 3 → SourceTest D l := fun a σ => |defect a σ| ^ 3
  have hq (a : Fin 3) := sourceEndpoint_overlapMoment 3 raw.2 domain hl G (i a) (j a) (hij a) 1
  have : IsProbabilityMeasure μ := (hq 0).1
  have hI (a : Fin 3) : Integrable (fun y => Q a (recordSpins D G y)) μ :=
    integrable_recordTest D G μ (Q a)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hF (fun _ _ => false))
  have hpoint (σ : Fin l → SourceSpin D) : |P σ| ≤ (B / 3) * (Q 0 σ + Q 1 σ + Q 2 σ) := by
    have hprod := QuantitativeFollowup.abs_three_product_le_cubic_mean
      (defect 0 σ) (defect 1 σ) (defect 2 σ)
    calc
      _ = |F σ| * |defect 0 σ * defect 1 σ * defect 2 σ| := abs_mul _ _
      _ ≤ B * ((Q 0 σ + Q 1 σ + Q 2 σ) / 3) :=
        mul_le_mul (hF σ) hprod (abs_nonneg _) hB
      _ = _ := by ring
  have hbound : originalTestValue D η G (fun σ => |P σ|) ≤
      (B / 3) * (momentPower D (mark 0) .overlap 3 + momentPower D (mark 1) .overlap 3 +
        momentPower D (mark 2) .overlap 3) := by
    calc
      _ ≤ ∫ y, (B / 3) * (Q 0 (recordSpins D G y) + Q 1 (recordSpins D G y) +
          Q 2 (recordSpins D G y)) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          ((((hI 0).add (hI 1)).add (hI 2)).const_mul _) (Filter.Eventually.of_forall fun y => hpoint _)
      _ = _ := by
        have hadd := integral_add ((hI 0).add (hI 1)) (hI 2)
        rw [integral_const_mul]
        simp only [Pi.add_apply] at hadd
        rw [hadd, integral_add (hI 0) (hI 1)]
        exact congrArg (fun x : ℝ => (B / 3) * x)
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hq 0).2 (hq 1).2) (hq 2).2)
  calc
    _ ≤ originalTestValue D ζ G (fun σ => |P σ|) := abs_integral_le_integral_abs
    _ ≤ Real.exp (2 * C) * originalTestValue D η G (fun σ => |P σ|) :=
      (hC D K trial heq domain H _ (fun _ => abs_nonneg _)).2.2 ζ η
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)).trans_eq (by ring)

theorem rawProtectedTest_abs_le (D : Trial) (q : Level) (full : Bool)
    (σ τ : SourceSpin D) : |rawProtectedTest D q full σ τ| ≤ 2 * endpointWidth D.N := by
  let T := endpointWidth D.N
  have hT : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg D.N) _
  have hclip (x : ℝ) : |clip T x| ≤ T :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hw (z : Sample D) (a : Configuration D.N) : 0 ≤ jointSpinWeight D q z a :=
    ENNReal.toReal_nonneg
  have hsum (z : Sample D) : ∑ a : Configuration D.N, jointSpinWeight D q z a = 1 := by
    let μ := QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
      (oldTime D) (oldTimeBound D) q
      (z.1.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)
    have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    change ∑ a : Configuration D.N, μ.real {a} = 1
    simp
  have hpair (z : Sample D) : |pairClip D q z| ≤ T := by
    let w := jointSpinWeight D q z
    let f := fun a b => w a * w b * clip T (overlap D.N a b - expectedSelfOverlap D q)
    change |∑ a, ∑ b, f a b| ≤ T
    calc
      _ ≤ ∑ a, |∑ b, f a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, |f a b| := Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, ∑ b, w a * w b * T := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [show f a b = _ by rfl, abs_mul, abs_of_nonneg (mul_nonneg (hw z a) (hw z b))]
        exact mul_le_mul_of_nonneg_left (hclip _) (mul_nonneg (hw z a) (hw z b))
      _ = ((∑ a, w a) * (∑ b, w b)) * T := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
      _ = T := by simp only [w, hsum z, one_mul]
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hmean : |clipMean D q| ≤ T := by
    simpa only [clipMean, Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := physicalLaw D) (f := pairClip D q) (C := T)
        (Filter.Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hpair z))
  unfold rawProtectedTest
  exact (abs_sub _ _).trans (by linarith [hclip ((if full then sourceFullOverlap D 1 σ τ
    else sourceRestOverlap D σ τ) - expectedSelfOverlap D q)])

end SKUpper
