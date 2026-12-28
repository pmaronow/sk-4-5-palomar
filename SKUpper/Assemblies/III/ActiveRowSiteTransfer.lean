module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.I.OrdinaryContact
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.III.ActiveRowCornersParts
public import SKUpper.Statements.III.PhysicalColumnKernels

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped BigOperators Topology
namespace SKUpper

theorem noTerminalFreeAtom_of_contact
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (domain : sourceTestDomain D K trial) :
    (freeMeasure D) {(1 : Level)} = 0 := by
  have outside : (1 : Level) ∉ freeSupport D := by
    rcases domain with ⟨hb, hN, hsection⟩
    cases trial with
    | ordinary =>
        obtain ⟨_, _, hmin, hρ, _, _⟩ := hsection
        exact (contact D hN hb hρ hmin).2
    | hard =>
        obtain ⟨_, _, _, _, μ, _, _, hmin⟩ := hsection
        exact (slope.2.1 D (hardCenter (atProfile D μ)) hmin).2.2.2
    | middle =>
        obtain ⟨_, _, _, _, _, μ, _, hmin⟩ := hsection
        exact (slope.2.1 D (middleCenter (atProfile D μ)) hmin).2.2.2
  exact measure_mono_null (singleton_subset_iff.mpr outside) Measure.measure_compl_support

def activeProtectedOriginal (p q : Level) (hq : q ≤ p) : OriginalTree 4 where
  depth := 3
  tree := protectedTree
  level := protectedSchedule p q
  schedule := by
    refine ⟨antitone_nat_of_succ_le ?_, rfl, rfl⟩
    intro j
    match j with
    | 0 => exact p.property.2
    | 1 => exact hq
    | 2 => exact q.property.1
    | j+3 => exact le_rfl
  labels := by
    change Fin 4 ≃ (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)
    refine ⟨![Sum.inl (Sum.inl ()), Sum.inl (Sum.inr ()),
      Sum.inr (Sum.inl ()), Sum.inr (Sum.inr ())],
      Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim (fun _ => 2) (fun _ => 3)), ?_, ?_⟩
    · intro i
      fin_cases i <;> rfl
    · rintro ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;> rfl

private theorem existsHistory (prescribed : PrescribedHistoryExistenceStatement) {k : ℕ}
    (G : OriginalTree k) (hk : 0 < k) : ∃ H : HistoryTree k, H.original = G := by
  obtain ⟨H, hG, _⟩ :=
    prescribed k 0 G (fun h => Fin.elim0 h) hk (fun h => Fin.elim0 h)
  exact ⟨H, hG⟩

def activeProbeProduct (D : Trial) {k : ℕ} (i j : Fin k) : SourceTest D k :=
  fun σ => sourceProbeFeature D 0 (σ i) * sourceProbeFeature D 0 (σ j)

private def restReadout (D : Trial) (q : Level) : SourceTest D 4 :=
  fun σ => rawProtectedTest D q false (σ 2) (σ 3)

def activeProtectedClipReadout (D : Trial) (q : Level) (color : Fin 2) : SourceTest D 4 :=
  fun σ => clip (endpointWidth D.N) (sourceFullOverlap D color (σ 2) (σ 3) -
    expectedSelfOverlap D q) - clipMean D q

def activeRawCovariance {k : ℕ} (D : Trial) (G : OriginalTree k)
    (ζ : SourceParameters) (F P : SourceTest D k) : ℝ :=
  originalTestValue D ζ G (fun σ => F σ * P σ) -
    originalTestValue D ζ G F * originalTestValue D ζ G P

private theorem protected_row (D : Trial) (p q : Level) (hq : q ≤ p) (x y : ℝ) :
    activeRowValue D .protectedPair p q x y =
      activeRawCovariance D (activeProtectedOriginal p q hq) (sourceFace x y)
        (activeProbeProduct D 0 1) (restReadout D q) := by
  rfl

private theorem face_eq_axis (x y : ℝ) :
    sourceFace x y = sourceAxis (sourceFace 0 y) 0 x := by
  funext i
  fin_cases i <;> simp [sourceFace, sourceAxis, Function.update]

private theorem face_zero_coe (y : ℝ) : ((sourceFace 0 y 0 : Level) : ℝ) = 0 := by
  change ((sourceParameter 0 : Level) : ℝ) = 0
  simp [sourceParameter, projIcc]

private theorem abs_clip_sub_clip (b x y : ℝ) :
    |clip b x - clip b y| ≤ |x-y| := by
  have upper := abs_max_sub_max_le_max (-b) (min b x) (-b) (min b y)
  have lower := abs_min_sub_min_le_max b x b y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min b x - min b y))] at upper
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x-y))] at lower
  exact upper.trans lower

private theorem abs_readout_change (D : Trial) (hsize : 2 ≤ D.N) (q : Level) (color : Fin 2)
    (σ : Fin 4 → SourceSpin D) :
    |restReadout D q σ - activeProtectedClipReadout D q color σ| ≤ 2 / (D.N : ℝ) := by
  let r := sourceRestOverlap D (σ 2) (σ 3)
  let s := sourceProbeFeature D color (σ 2) * sourceProbeFeature D color (σ 3)
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hn : 0 < D.N - 1 := by omega
  have hcast : ((D.N-1 : ℕ) : ℝ) = (D.N : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D.N), Nat.cast_one]
  have hr : |r| ≤ 1 := abs_vectorOverlap_le_one hn _ _
  have hs : |s| = 1 := by simp [s, sourceProbeFeature, abs_mul]
  have hd : r - (((D.N : ℝ)-1)*r+s)/(D.N : ℝ) = (r-s)/(D.N : ℝ) := by
    field_simp
    ring
  change |(clip (endpointWidth D.N) (r - expectedSelfOverlap D q) - clipMean D q) -
    (clip (endpointWidth D.N) (sourceFullOverlap D color (σ 2) (σ 3) -
      expectedSelfOverlap D q) - clipMean D q)| ≤ _
  rw [sub_sub_sub_cancel_right]
  refine (abs_clip_sub_clip _ _ _).trans ?_
  unfold sourceFullOverlap
  rw [sub_sub_sub_cancel_right, hcast]
  change |r - (((D.N : ℝ)-1)*r+s)/(D.N : ℝ)| ≤ _
  rw [hd, abs_div, abs_of_pos hN]
  apply (div_le_div_iff_of_pos_right hN).2
  exact (abs_sub r s).trans (by linarith)

private theorem abs_probeProduct (D : Trial) {k : ℕ} (i j : Fin k)
    (σ : Fin k → SourceSpin D) : |activeProbeProduct D i j σ| = 1 := by
  simp [activeProbeProduct, sourceProbeFeature, abs_mul]

private theorem testIntegrable {D : Trial} {k : ℕ} (G : OriginalTree k)
    (ζ : SourceParameters) (P : SourceTest D k)
    (prob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree)) :
    Integrable (fun y => P (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2))
      (rawLaw (twoProbeRow D ζ) G.level G.tree) := by
  classical
  let := prob
  have hspin : Measurable (fun y : Couplings ((D.N-1)+2) ×
      FiniteTerminalGenealogy.Records (VectorBrownianSample ((D.N-1)+2)) (SourceSpin D) G.tree =>
        fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2) :=
    Measurable.of_eval (fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)
  apply Integrable.of_bound ((measurable_of_finite P).comp hspin).aestronglyMeasurable
    (∑ σ : Fin k → SourceSpin D, ‖P σ‖)
  exact .of_forall (fun _ => Finset.single_le_sum (fun σ _ => norm_nonneg (P σ)) (Finset.mem_univ _))

private theorem abs_value_le {D : Trial} {k : ℕ} (G : OriginalTree k)
    (ζ : SourceParameters) (P : SourceTest D k)
    (prob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree))
    (M : ℝ) (hP : ∀ σ, |P σ| ≤ M) : |originalTestValue D ζ G P| ≤ M := by
  let := prob
  unfold originalTestValue
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := rawLaw (twoProbeRow D ζ) G.level G.tree)
    (f := fun y => P (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2))
    (Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hP (fun i =>
        spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2))

private theorem covariance_sub {D : Trial} {k : ℕ} (G : OriginalTree k) (ζ : SourceParameters)
    (F P Q : SourceTest D k)
    (prob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree)) :
    activeRawCovariance D G ζ F P - activeRawCovariance D G ζ F Q =
      activeRawCovariance D G ζ F (fun σ => P σ - Q σ) := by
  have sub (P₁ P₂ : SourceTest D k) :
      originalTestValue D ζ G (fun σ => P₁ σ - P₂ σ) =
        originalTestValue D ζ G P₁ - originalTestValue D ζ G P₂ :=
    integral_sub (testIntegrable G ζ P₁ prob) (testIntegrable G ζ P₂ prob)
  have prod_sub : (fun σ => F σ * (P σ - Q σ)) =
      fun σ => F σ * P σ - F σ * Q σ := by
    funext σ
    exact mul_sub _ _ _
  unfold activeRawCovariance
  rw [prod_sub, sub, sub]
  ring

private theorem abs_covariance_le {D : Trial} {k : ℕ} (G : OriginalTree k) (ζ : SourceParameters)
    (F P : SourceTest D k)
    (prob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree))
    (M : ℝ) (hF : ∀ σ, |F σ| ≤ 1) (hP : ∀ σ, |P σ| ≤ M) :
    |activeRawCovariance D G ζ F P| ≤ 2*M := by
  have hFP (σ : Fin k → SourceSpin D) : |F σ * P σ| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hF σ)).trans (hP σ)
  have h1 := abs_value_le G ζ F prob 1 hF
  have h2 := abs_value_le G ζ P prob M hP
  have h3 := abs_value_le G ζ (fun σ => F σ * P σ) prob M hFP
  unfold activeRawCovariance
  calc
    _ ≤ |originalTestValue D ζ G (fun σ => F σ * P σ)| +
        |originalTestValue D ζ G F| * |originalTestValue D ζ G P| := by
      rw [← abs_mul]
      exact abs_sub _ _
    _ ≤ M + M := add_le_add h3 ((mul_le_of_le_one_left (abs_nonneg _) h1).trans h2)
    _ = _ := by ring

private theorem protected_pure_restore
    (normal : RawNormalizationStatement) (D : Trial) (K : Constants D.β)
    (trial : TrialClass) (domain : sourceTestDomain D K trial)
    (p q : Level) (hq : q ≤ p) :
    |activePureRow D .protectedPair p q 1 -
      activeRawCovariance D (activeProtectedOriginal p q hq) (sourceFace 1 0)
        (activeProbeProduct D 0 1) (activeProtectedClipReadout D q 0)| ≤ 4/(D.N : ℝ) := by
  let G := activeProtectedOriginal p q hq
  have prob := (normal D K trial domain.2.1 domain.2.2 (sourceFace 1 0)).2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  unfold activePureRow
  rw [protected_row D p q hq, covariance_sub _ _ _ _ _ prob]
  convert abs_covariance_le (activeProtectedOriginal p q hq) (sourceFace 1 0) (activeProbeProduct D 0 1)
    (fun σ => restReadout D q σ - activeProtectedClipReadout D q 0 σ) prob (2/(D.N : ℝ))
    (fun σ => (abs_probeProduct D 0 1 σ).le) (abs_readout_change D domain.2.1 q 0) using 1
  ring

private theorem test_derivative_bound {D : Trial} {k : ℕ} (G : OriginalTree k)
    (prob : ∀ ζ, IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree))
    (y C : ℝ) (hC : 0 ≤ C)
    (positive : ∀ Q : SourceTest D k, (∀ σ, 0 ≤ Q σ) → ∃ d : ℝ,
      HasDerivWithinAt (fun x => originalTestValue D (sourceFace x y) G Q) d (Icc 0 1) 0 ∧
      |d| ≤ C * originalTestValue D (sourceFace 0 y) G Q)
    (P : SourceTest D k) (M : ℝ) (hP : ∀ σ, |P σ| ≤ M) :
    ∃ d : ℝ, HasDerivWithinAt (fun x => originalTestValue D (sourceFace x y) G P) d (Icc 0 1) 0 ∧
      |d| ≤ 2*C*M := by
  let Q : SourceTest D k := fun σ => P σ + M
  obtain ⟨d, hd, hb⟩ := positive Q (fun σ => by
    have h := neg_abs_le (P σ)
    dsimp [Q]
    linarith [hP σ])
  have hshift (x : ℝ) : originalTestValue D (sourceFace x y) G Q =
      originalTestValue D (sourceFace x y) G P + M := by
    let := prob (sourceFace x y)
    unfold originalTestValue
    dsimp [Q]
    rw [integral_add (testIntegrable G _ P (prob _)) (integrable_const M)]
    simp
  refine ⟨d, ?_, ?_⟩
  · simp_rw [hshift] at hd
    exact (hasDerivWithinAt_add_const_iff M).1 hd
  · have hval := abs_value_le G (sourceFace 0 y) P (prob _) M hP
    rw [hshift] at hb
    calc
      |d| ≤ C * (originalTestValue D (sourceFace 0 y) G P + M) := hb
      _ ≤ C * (M + M) :=
        mul_le_mul_of_nonneg_left (add_le_add ((le_abs_self _).trans hval) le_rfl) hC
      _ = 2*C*M := by ring

private theorem covariance_derivative_bound {D : Trial} {k : ℕ} (G : OriginalTree k)
    (prob : ∀ ζ, IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree)) (y C : ℝ)
    (hC : 0 ≤ C)
    (bounds : ∀ (P : SourceTest D k) (M : ℝ), (∀ σ, |P σ| ≤ M) → ∃ d : ℝ,
      HasDerivWithinAt (fun x => originalTestValue D (sourceFace x y) G P) d (Icc 0 1) 0 ∧
      |d| ≤ 2*C*M)
    (F P : SourceTest D k) (M : ℝ)
    (hF : ∀ σ, |F σ| ≤ 1) (hP : ∀ σ, |P σ| ≤ M) :
    ∃ d : ℝ, HasDerivWithinAt (fun x => activeRawCovariance D G (sourceFace x y) F P)
      d (Icc 0 1) 0 ∧ |d| ≤ 6*C*M := by
  have hFP (σ : Fin k → SourceSpin D) : |F σ * P σ| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hF σ)).trans (hP σ)
  obtain ⟨a, ha, hab⟩ := bounds F 1 hF
  obtain ⟨b, hb, hbb⟩ := bounds P M hP
  obtain ⟨c, hc, hcb⟩ := bounds (fun σ => F σ * P σ) M hFP
  refine ⟨_, hc.sub (ha.mul hb), ?_⟩
  have hvF := abs_value_le G (sourceFace 0 y) F (prob _) 1 hF
  have hvP := abs_value_le G (sourceFace 0 y) P (prob _) M hP
  have hfirst : |a * originalTestValue D (sourceFace 0 y) G P| ≤ 2*C*M := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul hab hvP (abs_nonneg _) (by positivity : 0 ≤ 2*C*1)
  have hsecond : |originalTestValue D (sourceFace 0 y) G F * b| ≤ 2*C*M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hvF).trans hbb
  have hadd := abs_add_le (a * originalTestValue D (sourceFace 0 y) G P)
    (originalTestValue D (sourceFace 0 y) G F * b)
  exact (abs_sub _ _).trans (by linarith only [hadd, hcb, hfirst, hsecond])

private theorem protected_mixed_restore
    (prescribed : PrescribedHistoryExistenceStatement) (normal : RawNormalizationStatement)
    (compare : CompensatedSourcePositiveTreeComparisonStatement) (β : ℝ) (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
      D.β = β → sourceTestDomain D K trial →
      ∀ (p q : Level) (hq : q ≤ p),
        |activeMixedRow D .protectedPair p q 1 -
          derivWithin (fun x => activeRawCovariance D (activeProtectedOriginal p q hq) (sourceFace x 1)
            (activeProbeProduct D 0 1) (activeProtectedClipReadout D q 1)) (Icc 0 1) 0| ≤ C/(D.N : ℝ) := by
  obtain ⟨C, hC, compare⟩ := compare β hβ 4 (by decide)
  refine ⟨12*C, by positivity, ?_⟩
  intro D K trial hD domain p q hq
  let G := activeProtectedOriginal p q hq
  obtain ⟨H, hG⟩ := existsHistory prescribed G (by decide)
  have prob (ζ : SourceParameters) :
      IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree) := by
    exact (normal D K trial domain.2.1 domain.2.2 ζ).2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have bound := test_derivative_bound (D := D) G prob 1 C hC.le (by
    intro Q hQ
    obtain ⟨d, hd, hbound⟩ := (compare D K trial hD domain H Q hQ).1 (sourceFace 0 1) 0
    rw [face_zero_coe, hG] at hd
    rw [hG] at hbound
    exact ⟨d, by simpa only [← face_eq_axis] using hd, hbound⟩)
  let F := activeProbeProduct D (0 : Fin 4) 1
  let R := restReadout D q
  let T := activeProtectedClipReadout D q 1
  let V (P : SourceTest D 4) (x : ℝ) := activeRawCovariance D G (sourceFace x 1) F P
  have hF (σ : Fin 4 → SourceSpin D) : |F σ| ≤ 1 := (abs_probeProduct D 0 1 σ).le
  let M := 2/(D.N : ℝ)
  obtain ⟨d, hd, hdb⟩ := covariance_derivative_bound G prob 1 C hC.le bound F
    (fun σ => R σ - T σ) M hF (abs_readout_change D domain.2.1 q 1)
  have hsub : (fun x => V R x - V T x) = V (fun σ => R σ - T σ) := by
    funext x
    exact covariance_sub G (sourceFace x 1) F R T (prob _)
  obtain ⟨dT, hdT, _⟩ := covariance_derivative_bound G prob 1 C hC.le bound F T
    (∑ σ : Fin 4 → SourceSpin D, |T σ|) hF
    (fun σ => Finset.single_le_sum (f := fun τ => |T τ|)
      (fun τ _ => abs_nonneg (T τ)) (Finset.mem_univ σ))
  change HasDerivWithinAt (V (fun σ => R σ - T σ)) d (Icc 0 1) 0 at hd
  rw [← hsub] at hd
  change HasDerivWithinAt (V T) dT (Icc 0 1) 0 at hdT
  have hdR : HasDerivWithinAt (V R) (d + dT) (Icc 0 1) 0 := by
    convert hd.add hdT using 1
    funext x
    exact (sub_add_cancel (V R x) (V T x)).symm
  have hu := uniqueDiffOn_Icc_zero_one 0 (by norm_num)
  have hrow : (fun x => activeRowValue D .protectedPair p q x 1) = V R := by
    funext x
    exact protected_row D p q hq x 1
  change |derivWithin (fun x => activeRowValue D .protectedPair p q x 1) (Icc 0 1) 0 -
    derivWithin (V T) (Icc 0 1) 0| ≤ _
  rw [hrow, hdR.derivWithin hu, hdT.derivWithin hu, add_sub_cancel_right]
  convert hdb using 1
  dsimp [M]
  ring

private theorem firstSiteColumn_eq_halfLaplacian (D : Trial) (p q : Level) :
    firstSiteColumn D p q = activeRowPrefactor D .protectedPair *
      (incidentVariance D / (2*(D.N:ℝ)) * ∑ i : Fin D.N,
        deriv (deriv (fun x : ℝ => columnCovariance D p q (fun j => if j = i then x else 0))) 0) := by
  unfold firstSiteColumn columnResponse activeRowPrefactor
  exact sub_add_cancel _ _

def ActiveSingleScalarEndpointStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
    sourceTestDomain D K trial → ∀ p, prescribedOriginal D p →
      activePureRow D .oneOriginal p p 0 = imageGamma D (varianceMap D p)

def ActiveSinglePhysicalEndpointStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
    sourceTestDomain D K trial → ∀ p, prescribedOriginal D p →
      activePureRow D .oneOriginal p p 1 = expectedSelfOverlap D p ∧
      activeMixedRow D .oneOriginal p p 1 = 0

def ActiveProtectedZeroEndpointStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
    sourceTestDomain D K trial → ∀ p q, orderedOriginals D p q →
      activePureRow D .protectedPair p q 0 = 0

def activeProtectedFullReadout (D : Trial) (p q : Level) (hqp : q ≤ p)
    (x y : ℝ) (color : Fin 2) : ℝ :=
  activeRawCovariance D (activeProtectedOriginal p q hqp) (sourceFace x y)
    (activeProbeProduct D 0 1) (activeProtectedClipReadout D q color)

def ActiveProtectedPhysicalCovarianceStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
    sourceTestDomain D K trial → ∀ p q (hpq : orderedOriginals D p q),
      activeProtectedFullReadout D p q hpq.2.2 1 0 0 = clippedCovariance D p q

def ActiveProtectedColumnLawStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass),
    sourceTestDomain D K trial → ∀ p q (hpq : orderedOriginals D p q),
      derivWithin (fun x => activeProtectedFullReadout D p q hpq.2.2 x 1 1) (Icc 0 1) 0 =
        derivWithin (fun x => columnHeatCovariance D p q (sourceParameter x)) (Icc 0 1) 0

theorem fullSiteTransfer_of_endpoint_laws
    (prescribed : PrescribedHistoryExistenceStatement) (normal : RawNormalizationStatement)
    (compare : CompensatedSourcePositiveTreeComparisonStatement)
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    (scalar : ActiveSingleScalarEndpointStatement) (single : ActiveSinglePhysicalEndpointStatement)
    (protectedZero : ActiveProtectedZeroEndpointStatement)
    (physicalCovariance : ActiveProtectedPhysicalCovarianceStatement)
    (columnLaw : ActiveProtectedColumnLawStatement) (columnHeat : PhysicalColumnFullSiteHeatStatement) :
    ActiveRowCornersFullSiteTransferStatement := by
  intro β hβ
  obtain ⟨C, hC, bound⟩ := protected_mixed_restore prescribed normal compare β hβ
  refine ⟨4+C, by positivity, ?_⟩
  intro D K trial hD domain
  refine ⟨noTerminalFreeAtom_of_contact contact slope D K trial domain, ?_, ?_⟩
  · intro p hp
    exact ⟨scalar D K trial domain p hp, single D K trial domain p hp⟩
  intro p q hpq
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  refine ⟨protectedZero D K trial domain p q hpq, ?_, ?_⟩
  · have he := protected_pure_restore normal D K trial domain p q hpq.2.2
    change |activePureRow D .protectedPair p q 1 -
      activeProtectedFullReadout D p q hpq.2.2 1 0 0| ≤ _ at he
    rw [physicalCovariance D K trial domain p q hpq] at he
    exact he.trans (div_le_div_of_nonneg_right (show 4 ≤ 4 + C by linarith) hN.le)
  · have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast Nat.succ_le_of_lt D.positiveSize
    have hpf : |activeRowPrefactor D .protectedPair| ≤ 1 := by
      unfold activeRowPrefactor
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hN1) hN.le)]
      exact (div_le_one hN).2 (sub_le_self _ zero_le_one)
    have hDerivative := columnHeat D K trial domain.2.2 p q
      ⟨hpq.1.2, hpq.1.1⟩ ⟨hpq.2.1.2, hpq.2.1.1⟩ hpq.2.2
    have hHeat := hDerivative.derivWithin (uniqueDiffOn_Icc_zero_one 0 (by norm_num))
    have column : activeRowPrefactor D .protectedPair *
        derivWithin (fun x => activeProtectedFullReadout D p q hpq.2.2 x 1 1) (Icc 0 1) 0 =
        firstSiteColumn D p q := by
      rw [columnLaw D K trial domain p q hpq, firstSiteColumn_eq_halfLaplacian]
      exact congrArg (activeRowPrefactor D .protectedPair * ·) hHeat
    rw [← column, ← mul_sub, abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hpf).trans
      (bound D K trial hD domain p q hpq.2.2)).trans
      (div_le_div_of_nonneg_right (show C ≤ 4 + C by linarith) hN.le)

end SKUpper
