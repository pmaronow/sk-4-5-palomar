module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.ActiveRowCorners
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.II.IntegratedCube
public import SKUpper.Statements.II.IntegratedFourth
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Assemblies.III.TaylorOccurrencePricing

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper

namespace SKUpper

private theorem logSize_ge_one (n : ℕ) : 1 ≤ logSize n := by
  have hn : (1 : ℝ) ≤ 2 + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold logSize
  linarith [Real.log_nonneg hn]

private theorem comparisonWidth_nonnegative (D : Trial) (trial : TrialClass)
    {w : ℝ} (hw : 1 ≤ w) : 0 ≤ comparisonWidth D trial w w := by
  have hexcess : 0 ≤ scalarExcess D.β D.profile.val := by
    unfold scalarExcess Paper.parisiPDEValue
    exact sub_nonneg.mpr (csInf_le (Paper.bddBelow_parisiPDESet _ D.positiveBeta.ne' _)
      ⟨D.profile.val, rfl⟩)
  have hroot : 0 ≤ rootWidthTerm D.β D.profile.val :=
    le_min zero_le_one (Real.rpow_nonneg hexcess _)
  have hclock : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hscale : 0 ≤ w * logSize D.N ^ w :=
    mul_nonneg (zero_le_one.trans hw) (Real.rpow_nonneg (zero_le_one.trans (logSize_ge_one _)) _)
  have hdefect : 0 ≤ baseDefect D.N D.β D.ρ ^ (1 / 5 : ℝ) :=
    Real.rpow_nonneg (Real.rpow_nonneg hclock _) _
  cases trial <;> exact mul_nonneg hscale (add_nonneg
    (add_nonneg D.floorRange.1.le (by first | exact hroot | exact hdefect)) (by positivity))

def taylorThirdCreationChargeV2 (D : Trial) (Δ v : ℝ) : ℝ :=
  let m := fun q => momentPower D q .overlap 3
  (∫ q in {q : Level | v ≤ cdf D q}, m q ∂freeMeasure D) +
    (∫ q, (cdf D q + Δ) * m q ∂freeMeasure D)

theorem taylorThirdCreationBudgetV2 (root : CommonRootWidthStatement) (cubes : IntegratedCubeStatement)
    (fourths : IntegratedFourthFullStatement) (slope : PenalizedSlopeStatement)
    (β w a : ℝ) (hβ : 1 < β) (hw : 1 ≤ w) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial → TaylorFourthCriterion D trial w a → ∀ j : ℕ,
        let Δ := comparisonWidth D trial w w
        let v := bandValue D.s j
        let charge := taylorThirdCreationChargeV2 D Δ v
        0 ≤ charge ∧ charge ≤ B * logSize D.N ^ B * (1 + Δ / v) / clockMass D.N D.β D.ρ := by
  obtain ⟨C, _, hC, _, bounds⟩ := taylor_moment_bounds root cubes fourths β w a hβ hw ha
  let B := max (C + 4 * C * (1 + a)) (C + a)
  have hB : 0 < B := (add_pos hC ha).trans_le (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro D K trial htemp domain criterion j Δ v charge
  let m := fun q => momentPower D q .overlap 3
  have hmom := momentTrial_of_sourceDomain slope domain
  have hΔ : 0 ≤ Δ := comparisonWidth_nonnegative D trial hw
  have hv : 0 < v := mul_pos (pow_pos (by norm_num) _) D.floorRange.1
  let L := logSize D.N
  let M := clockMass D.N D.β D.ρ
  let A := C * L ^ C / M
  have hL : 1 ≤ L := logSize_ge_one _
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hmom.2.2.1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm₀ (q : Level) : 0 ≤ m q := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hi : Integrable m (freeMeasure D) := integrable_overlapMoment D hmom.2.2.1 3
  have htail (u : ℝ) (hu : 0 < u) :
      (∫ q in {q : Level | u ≤ cdf D q}, m q ∂freeMeasure D) ≤ A * (1 + Δ / u) :=
    ((bounds D K trial htemp domain hmom criterion .overlap).2.1 u hu).trans_eq (by
      dsimp [A, M, L, Δ]; ring)
  let g := fun q => max 0 (hi.aestronglyMeasurable.mk m q)
  have hg : Measurable g := measurable_const.max hi.aestronglyMeasurable.measurable_mk
  have heq : m =ᵐ[freeMeasure D] g := hi.aestronglyMeasurable.ae_eq_mk.mono fun q h => by
    simp only [g, ← h, max_eq_right (hm₀ q)]
  have hweighted : (∫ q, (cdf D q + Δ) * m q ∂freeMeasure D) ≤ 4 * A * (1 + Δ ^ 2 / D.s) := by
    calc
      _ = ∫ q, (cdf D q + Δ) * g q ∂freeMeasure D := integral_congr_ae (heq.mono fun q h => by rw [h])
      _ ≤ _ := taylor_weighted_cube_of_tail hg (hi.congr heq) (fun _ => le_max_left _ _) hA hΔ
        (fun u hu => (integral_congr_ae (ae_restrict_of_ae heq.symm)).trans_le (htail u hu))
  have hfactor : 1 ≤ 1 + Δ / v := le_add_of_nonneg_right (div_nonneg hΔ hv.le)
  have hcriterion : 1 + Δ ^ 2 / D.s ≤ (1 + a) * L ^ a := by
    calc
      _ ≤ 1 + a * L ^ a := add_le_add_right criterion _
      _ ≤ _ := by linarith [Real.one_le_rpow hL ha.le]
  have hprice : charge ≤ (C + 4 * C * (1 + a)) * L ^ (C + a) * (1 + Δ / v) / M := by
    calc
      _ ≤ A * (1 + Δ / v) + 4 * A * (1 + Δ ^ 2 / D.s) :=
        add_le_add (htail v hv) hweighted
      _ ≤ (A * L ^ a) * (1 + Δ / v) + 4 * A * ((1 + a) * L ^ a) * (1 + Δ / v) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hfactor)) ?_
        · exact le_mul_of_one_le_right hA (Real.one_le_rpow hL ha.le)
        · exact (mul_le_mul_of_nonneg_left hcriterion (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) hfactor)
      _ = _ := by rw [Real.rpow_add hLpos]; dsimp [A]; ring
  refine ⟨add_nonneg (integral_nonneg hm₀) (integral_nonneg fun q =>
    mul_nonneg (add_nonneg (Paper.parisiCDF_nonneg _ _) hΔ) (hm₀ q)), hprice.trans ?_⟩
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hfactor)) hM.le
  exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
    (by positivity) hB.le

private theorem ae_mem_priceBand {D : Trial} {tag : MarkedTest} {j : ℕ} {d : ℝ}
    {π : Measure (Level × Level)} (hπ : TaylorPriceDomain D tag j d π) :
    ∀ᵐ z ∂π, z.1 ∈ cdfBand D j ∧ z.2 ∈ cdfBand D j := by
  have hcdf : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  have hband : MeasurableSet (cdfBand D j) :=
    (MeasurableSet.const _).inter ((measurableSet_le measurable_const hcdf).inter
      ((measurableSet_lt hcdf measurable_const).union
        ((MeasurableSet.const _).inter (measurableSet_eq_fun hcdf measurable_const))))
  have hinterior : MeasurableSet physicalInterior :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hrestrict : ∀ᵐ q ∂TaylorBandRestriction D j, q ∈ cdfBand D j :=
    (ae_restrict_mem (μ := freeMeasure D) (hband.inter hinterior)).mono fun _ h => h.1
  have hmarginal {f : Level × Level → Level} (hf : Measurable f)
      (hdom : π.map f ≤ ENNReal.ofReal d • TaylorBandRestriction D j) :
      ∀ᵐ z ∂π, f z ∈ cdfBand D j :=
    ae_of_ae_map hf.aemeasurable ((Measure.ae_smul_measure hrestrict _).filter_mono (ae_mono hdom))
  exact (hmarginal measurable_fst hπ.2.2.1).and (hmarginal measurable_snd hπ.2.2.2)

def TaylorThirdEndpointSectionsOnV2 (D : Trial) (tag : MarkedTest)
    (π : Measure (Level × Level)) (full : Bool) : Prop :=
  AEStronglyMeasurable (fun z => activeSplitCorner D tag z.1 z.2 [0,0,0] 1 full) π ∧
  AEStronglyMeasurable (fun z => activeSplitCorner D tag z.1 z.2 [0,1,1] 1 full) π ∧
  AEStronglyMeasurable (fun z => quadraticRestorationSlope D tag z.1 z.2 1 full) π

theorem activeCubic_aestronglyMeasurable_of_endpointSectionsV2 {D : Trial} {tag : MarkedTest}
    {π : Measure (Level × Level)} {full : Bool} (h : TaylorThirdEndpointSectionsOnV2 D tag π full) :
    AEStronglyMeasurable (fun z => activeCubic D tag z.1 z.2 1 full) π := by
  obtain ⟨pure, mixed, restoration⟩ := h
  have hs := (((pure.mul_const (6 : ℝ)⁻¹).sub (mixed.mul_const (2 : ℝ)⁻¹)).const_mul
    (activeRowPrefactor D tag)).sub restoration
  exact hs.congr (ae_of_all _ fun z => by simp only [activeCubic, div_eq_mul_inv, Pi.sub_apply])

def TaylorThirdEndpointSectionsV2Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
    sourceTestDomain D K trial → ∀ (tag : MarkedTest) (j : ℕ) (d : ℝ) (π : Measure (Level × Level)),
      TaylorPriceDomain D tag j d π → ∀ full, TaylorThirdEndpointSectionsOnV2 D tag π full

def TaylorThirdNativePointwiseV2Statement : Prop :=
  ∀ (β w a : ℝ), 1 < β → 1 ≤ w → 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
      sourceTestDomain D K trial → TaylorFourthCriterion D trial w a →
      ∀ (tag : MarkedTest) (j : ℕ) (p q : Level),
        activeOriginalDomain D tag p q → p ∈ cdfBand D j → q ∈ cdfBand D j →
        |activeCubic D tag p q 1 true| ≤ C * taylorProtectedRate D tag *
          (momentPower D p .overlap 3 + momentPower D q .overlap 3 +
            taylorThirdCreationChargeV2 D (comparisonWidth D trial w w) (bandValue D.s j))

theorem taylorThirdOccurrenceEnvelope_of_pointwiseV2 (root : CommonRootWidthStatement)
    (cubes : IntegratedCubeStatement) (fourths : IntegratedFourthFullStatement)
    (slope : PenalizedSlopeStatement)
    (hlocal : TaylorThirdNativePointwiseV2Statement)
    (sections : TaylorThirdEndpointSectionsV2Statement) :
    TaylorThirdOccurrenceEnvelopeStatement := by
  intro β w a d hβ hw ha _
  obtain ⟨C, hC, hlocal⟩ := hlocal β w a hβ hw ha
  obtain ⟨A, hA, hbudget⟩ := taylorThirdCreationBudgetV2 root cubes fourths slope β w a hβ hw ha
  let B := max A C
  refine ⟨B, hA.trans_le (le_max_left _ _), ?_⟩
  intro D K trial htemp domain criterion tag j π hπ F M Δ v
  let charge := taylorThirdCreationChargeV2 D Δ v
  obtain ⟨hcharge, hbudget⟩ := hbudget D K trial htemp domain criterion j
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hfactor : 0 ≤ 1 + Δ / v :=
    add_nonneg zero_le_one (div_nonneg (comparisonWidth_nonnegative D trial hw)
      (mul_nonneg (by positivity) D.floorRange.1.le))
  have hcoeff : A * logSize D.N ^ A ≤ B * logSize D.N ^ B :=
    mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le (logSize_ge_one _) (le_max_left _ _))
      (Real.rpow_nonneg (zero_le_one.trans (logSize_ge_one _)) _)
      (hA.le.trans (le_max_left _ _))
  refine ⟨activeCubic_aestronglyMeasurable_of_endpointSectionsV2
    (sections D K trial domain tag j d π hπ true), charge, hcharge, hbudget.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hfactor) hM), ?_⟩
  filter_upwards [hπ.2.1, ae_mem_priceBand hπ] with z hz hzband
  have horiginal : activeOriginalDomain D tag z.1 z.2 := by
    cases tag
    · exact hz.1
    · exact hz
  have hm (q : Level) : 0 ≤ momentPower D q .overlap 3 :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hrate : 0 ≤ taylorProtectedRate D tag := by
    cases tag
    · exact zero_le_one
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact (hlocal D K trial htemp domain criterion tag j z.1 z.2 horiginal hzband.1 hzband.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hrate)
      (add_nonneg (add_nonneg (hm _) (hm _)) hcharge))

theorem taylorThirdSplitOriginalOccurrencesV2 (raw : RawPositiveComparisonV2Statement)
    (β : ℝ) (hβ : 1 < β) (l : ℕ) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
        sourceTestDomain D K trial → ∀ (H : HistoryTree l) (i j : Fin 3 → Fin l),
        (∀ a, i a ≠ j a) → ∀ (p q : Level),
        let G := H.original
        let mark := fun a => meetLevel G.level (G.labels (i a)) (G.labels (j a))
        (∀ a, mark a = p ∨ mark a = q) →
        ∀ (S F : SourceTest D l) (R : ℝ), (∀ σ, |S σ| ≤ 1) → (∀ σ, |F σ| ≤ R) →
        let defect := fun a (σ : Fin l → SourceSpin D) =>
          sourceFullOverlap D 1 (σ (i a)) (σ (j a)) - expectedSelfOverlap D (mark a)
        |originalTestValue D (sourceFace 0 0) G S *
          originalTestValue D (sourceFace 0 1) G
            (fun σ => F σ * (defect 0 σ * defect 1 σ * defect 2 σ))| ≤
          C * R * (momentPower D p .overlap 3 + momentPower D q .overlap 3) := by
  obtain ⟨A, hA, hthree⟩ := sourcePositive_threeDefects raw β hβ l hl
  obtain ⟨B, _, hcomparison⟩ := raw.1.1 β hβ l hl
  refine ⟨Real.exp (2 * B) * A * 3, by positivity, ?_⟩
  intro D K trial htemp domain H i j hne p q G mark hmark S F R hS hF defect
  let η : SourceParameters := sourceAxis (fun _ => 0) 1 1
  have hprob : IsProbabilityMeasure (rawLaw (twoProbeRow D η) G.level G.tree) :=
    (sourceEndpoint_overlapMoment 3 raw.2 domain hl G (i 0) (j 0) (hne 0) 1).1
  let := hprob
  have hunit : originalTestValue D η G (fun σ => |S σ|) ≤ 1 := by
    unfold originalTestValue
    apply (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall (fun _ => hS _))).trans
    simp
  have hscalar : |originalTestValue D (sourceFace 0 0) G S| ≤ Real.exp (2 * B) := by
    have h := (hcomparison D K trial htemp domain H (fun σ => |S σ|)
      (fun _ => abs_nonneg _)).2.2 (sourceFace 0 0) η
    exact abs_integral_le_integral_abs.trans (h.trans
      ((mul_le_mul_of_nonneg_left hunit (Real.exp_nonneg _)).trans_eq (mul_one _)))
  have hrest := hthree D K trial htemp domain H i j hne (sourceFace 0 1) F R hF
  let m := fun r => momentPower D r .overlap 3
  have hm₀ (r : Level) : 0 ≤ m r := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hterm (a : Fin 3) : m (mark a) ≤ m p + m q := by
    rcases hmark a with h | h
    · rw [h]
      exact le_add_of_nonneg_right (hm₀ q)
    · rw [h]
      exact le_add_of_nonneg_left (hm₀ p)
  have hsum : m (mark 0) + m (mark 1) + m (mark 2) ≤ 3 * (m p + m q) := by
    linarith [hterm 0, hterm 1, hterm 2]
  have hR : 0 ≤ R := (abs_nonneg _).trans (hF (fun _ _ => false))
  rw [abs_mul]
  calc
    _ ≤ Real.exp (2 * B) * (A * R * (m (mark 0) + m (mark 1) + m (mark 2))) :=
      mul_le_mul hscalar hrest (abs_nonneg _) (Real.exp_nonneg _)
    _ ≤ Real.exp (2 * B) * (A * R * (3 * (m p + m q))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (mul_nonneg hA.le hR))
        (Real.exp_nonneg _)
    _ = _ := by dsimp [m]; ring

end SKUpper
