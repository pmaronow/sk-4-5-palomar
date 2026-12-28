module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Native.Moments
public import SKUpper.Statements.I.ObservedPastIdentification
public import SKUpper.Statements.II.EarlierDirectionCovariance

noncomputable section
open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
open scoped Topology ENNReal Matrix
namespace SKUpper

private def directionClock (D : Trial) (a : ℝ) (b : Level) : ℝ :=
  ((1 - oldTime D) * D.β ^ 2) * ∫ r in a..(b : ℝ), cdf D r ^ 2

private theorem elapsedClock_eq_directionClock (D : Trial) (a b : Level) :
    elapsedClock D a b = (D.N : ℝ) * directionClock D a b := by
  simp only [elapsedClock, clockMass, fieldSpeed, directionClock, oldTime]
  ring

private theorem directionClock_pos (D : Trial) (hρ : 0 < D.ρ) (a b : Level) (hab : a < b) :
    0 < directionClock D a b :=
  vectorDirectionDenominator_pos D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne'
    (by unfold oldTime; linarith) D.floorRange.1 D.profile.property a b hab

private theorem continuous_directionClock (D : Trial) (b : Level) :
    Continuous (fun a : ℝ => directionClock D a b) := by
  have hmono : Monotone (fun r : ℝ => cdf D r ^ 2) := fun x y hxy =>
    pow_le_pow_left₀ (Paper.parisiCDF_nonneg D.profile.val x)
      (Paper.parisiCDF_monotone D.profile.val hxy) 2
  have h := intervalIntegral.continuous_primitive (μ := volume)
    (fun x y => hmono.intervalIntegrable (a := x) (b := y)) (b : ℝ)
  simpa only [directionClock, intervalIntegral.integral_symm (a := (b : ℝ)), Pi.neg_apply] using
    h.neg.const_mul ((1 - oldTime D) * D.β ^ 2)

private def stateCovariance (D : Trial) (b : Level) (z : VectorState D.N) :
    Matrix (Fin D.N) (Fin D.N) ℝ :=
  let K := cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) b
  let M := vectorMeasureGradient D.profile.val D.β (oldTime D) b z.1 z.2
  fun i j => (∫ σ, Paper.spinSign (σ i) * Paper.spinSign (σ j) ∂K z) - M i * M j

private theorem spinCovariance_eq_state (D : Trial) (b : Level)
    (z : VectorDisorderBrownianSample D.N) :
    spinCovariance D b z =
      stateCovariance D b (z.1, vectorMeasureState D.profile.val D.β (oldTime D)
        (oldTimeBound D) (b : ℝ).toNNReal z) := by
  funext i j
  simp only [spinCovariance, stateCovariance, restartSpinWeight, spinMean, vectorMeasureSpinMean]
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => mul_comm _ _

private theorem measurable_stateCovariance (D : Trial) (b : Level) (i j : Fin D.N) :
    Measurable (fun z : VectorState D.N => stateCovariance D b z i j) := by
  have hpair : Continuous (fun z : VectorState D.N => (b, z)) :=
    continuous_const.prodMk continuous_id
  have hM := (continuous_vectorMeasureGradient (n := D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D)).comp hpair
  have h (l : Fin D.N) : Measurable (fun z : VectorState D.N =>
      vectorMeasureGradient D.profile.val D.β (oldTime D) b z.1 z.2 l) :=
    ((EuclideanSpace.proj l).continuous.comp hM).measurable
  exact ((measurable_of_finite (fun σ : Configuration D.N =>
    Paper.spinSign (σ i) * Paper.spinSign (σ j))).stronglyMeasurable.integral_kernel).measurable.sub
    ((h i).mul (h j))

private theorem spinCovariance_ae_eq_native (D : Trial) (b : Level) :
    ∀ᵐ z ∂vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s,
      spinCovariance D b z = vectorMeasureSpinCovariance D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D) b z := by
  have h (i j : Fin D.N) := cavityVectorEndpointSpinKernel_conditional_mean
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) b
      (fun σ : Configuration D.N => Paper.spinSign (σ i) * Paper.spinSign (σ j))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with z hz
  rw [spinCovariance_eq_state]
  funext i j
  simpa only [stateCovariance, vectorMeasureSpinCovariance, spinMean, vectorMeasureSpinMean] using
    congrArg (fun x : ℝ => x -
      spinMean D b z i * spinMean D b z j) (hz i j).symm

private theorem measurable_spinCovariance (D : Trial) (b : Level) (i j : Fin D.N) :
    Measurable (fun z : VectorDisorderBrownianSample D.N => spinCovariance D b z i j) := by
  simp_rw [spinCovariance_eq_state D b]
  exact (measurable_stateCovariance D b i j).comp
    (measurable_fst.prodMk (measurable_vectorMeasureJointState D.profile.val D.β (oldTime D)
      (oldTimeBound D) (b : ℝ).toNNReal).snd)

private theorem measurable_momentFuture (D : Trial) (a : Level) :
    Measurable (momentFuture D a) := by
  have h (q : Ici a) : Measurable (fun z : Sample D =>
      vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q.val : ℝ).toNNReal z.1) :=
    (measurable_vectorMeasureJointState (n := D.N) D.profile.val D.β (oldTime D)
      (oldTimeBound D) (q.val : ℝ).toNNReal).snd.comp measurable_fst
  change Measurable (fun z : Sample D => (z.1.1, (_, z.2)))
  exact measurable_fst.fst.prodMk ((measurable_pi_iff.2 h).prodMk measurable_snd)

private theorem measurePreserving_of_completion {Ω Γ : Type*}
    [mΩ : MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] {P : Measure Ω} {Q : Measure Γ}
    {f : Ω → Γ}
    (hf : @MeasurePreserving Ω Γ mΩ (NullMeasurableSpace.instMeasurableSpace (μ := Q))
      f P Q.completion) :
    MeasurePreserving f P Q := by
  let Γ' := NullMeasurableSpace Γ Q
  let f' : Ω → Γ' := f
  have hf' : MeasurePreserving f' P Q.completion := hf
  have hfm : Measurable f := fun s hs => hf'.measurable (hs.nullMeasurableSet (μ := Q))
  refine ⟨hfm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hfm hs]
  calc
    P (f ⁻¹' s) = Measure.map f' P s :=
      (Measure.map_apply hf'.measurable (hs.nullMeasurableSet (μ := Q))).symm
    _ = Q s := by rw [hf'.map_eq]; rfl

private theorem exists_ae_raw_set {Γ : Type*} [MeasurableSpace Γ] (Q : Measure Γ)
    (F : MeasurableSpace Γ) {s : Set Γ}
    (hs : MeasurableSet[F ⊔ MeasurableSpace.generateFrom {t : Set Γ | Q t = 0}] s) :
    ∃ t, MeasurableSet[F] t ∧ s =ᵐ[Q] t := by
  let M := eventuallyMeasurableSpace F (ae Q)
  have hnull : MeasurableSpace.generateFrom {t : Set Γ | Q t = 0} ≤ M := by
    refine MeasurableSpace.generateFrom_le (m := M) ?_
    intro t ht
    change Q t = 0 at ht
    exact ⟨∅, @MeasurableSet.empty Γ F, (ae_eq_empty (μ := Q)).mpr ht⟩
  exact (sup_le (le_eventuallyMeasurableSpace (m := F) (l := ae Q)) hnull) s hs

private theorem condExp_eq_of_future_indicators {Ω Γ : Type*}
    [mΩ : MeasurableSpace Ω] [mΓ : MeasurableSpace Γ] (P : Measure Ω) [IsFiniteMeasure P]
    (F E : MeasurableSpace Ω) (hF : F ≤ mΩ) (hE : E ≤ mΩ)
    (X : Ω → Γ) (hX : @Measurable Ω Γ mΩ mΓ X)
    (hcompat : ∀ S : Set Γ, MeasurableSet S →
      P[(fun x => S.indicator (fun _ => (1 : ℝ)) (X x)) | E] =ᵐ[P]
        P[(fun x => S.indicator (fun _ => (1 : ℝ)) (X x)) | F])
    (g : Γ → ℝ) (hg : Measurable g) (hi : Integrable (g ∘ X) P) :
    P[g ∘ X | E] =ᵐ[P] P[g ∘ X | F] := by
  let _ : MeasurableSpace Ω := mΩ
  let Q := Measure.map X P
  have hmp : MeasurePreserving X P Q := ⟨hX, rfl⟩
  let pullback := Lp.compMeasurePreservingₗᵢ ℝ X hmp (p := 1) (E := ℝ)
  let project (G : MeasurableSpace Ω) (hG : G ≤ mΩ) :=
    (condExpL1CLM ℝ hG P).comp pullback.toContinuousLinearMap
  have hproject (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
      (u : Γ →₁[Q] ℝ) (v : Γ → ℝ) (hu : u =ᵐ[Q] v) :
      P[v ∘ X | G] =ᵐ[P] project G hG u := by
    let _ : MeasurableSpace Ω := mΩ
    have hp : (pullback u : Ω →₁[P] ℝ) =ᵐ[P] v ∘ X :=
      (Lp.coeFn_compMeasurePreserving u hmp).trans (hmp.quasiMeasurePreserving.ae hu)
    refine (condExp_congr_ae hp.symm).trans ?_
    simpa only [project, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      Integrable.toL1_coeFn] using
      condExp_ae_eq_condExpL1CLM hG (L1.integrable_coeFn (pullback u))
  have heq : ∀ u : Γ →₁[Q] ℝ, project E hE u = project F hF u := by
    refine Lp.induction (by simp) (fun u => project E hE u = project F hF u) ?_ ?_ ?_
    · intro c S hS hfinite
      apply Lp.ext
      have hu := indicatorConstLp_coeFn (μ := Q) (p := 1) (hs := hS) (hμs := hfinite.ne) (c := c)
      refine (hproject E hE _ _ hu).symm.trans
        (Filter.EventuallyEq.trans ?_ (hproject F hF _ _ hu))
      have hind : S.indicator (fun _ : Γ => c) ∘ X =
          c • (fun x => S.indicator (fun _ => (1 : ℝ)) (X x)) := by
        funext x
        by_cases hx : X x ∈ S <;> simp [hx]
      rw [hind]
      exact (condExp_smul c _ E).trans
        ((hcompat S hS).fun_comp (fun x : ℝ => c • x) |>.trans (condExp_smul c _ F).symm)
    · intro f g hf hg _ he hf'
      simp only [map_add, he, hf']
    · exact isClosed_eq (project E hE).continuous (project F hF).continuous
  have hgi : Integrable g Q := (integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable).2 hi
  have he := hproject E hE _ g hgi.coeFn_toL1
  rw [heq] at he
  exact he.trans (hproject F hF _ g hgi.coeFn_toL1).symm

private def covarianceQuadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * w i * w j

private theorem measurable_covarianceQuadratic {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, Measurable (fun x => A x i j)) (w : Fin n → ℝ) :
    Measurable (fun x => covarianceQuadratic (A x) w) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hA i j).mul_const _).mul_const _

private theorem direction_bound_on_raw_set (native : DirectionNativeStatement) (D : Trial)
    (hρ : 0 < D.ρ) (r b : Level) (hrb : r < b)
    (B : Set (VectorDisorderBrownianSample D.N))
    (hB : MeasurableSet[vectorBrownianFiltration D.N (r : ℝ).toNNReal] B)
    (w : Field D.N) :
    let Q := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
    (∫ z in B, vectorMeasureCovarianceQuadratic D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) b z w ∂Q) * directionClock D r b ≤ Q.real B * ‖w‖ ^ 2 := by
  let Q := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  let W : VectorDisorderBrownianSample D.N → Field D.N := B.indicator (fun _ => w)
  let : IsProbabilityMeasure Q := vectorMeasureDisorderTilt_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hBm := (vectorBrownianFiltration D.N).le _ B hB
  have hW : Measurable[vectorBrownianFiltration D.N (r : ℝ).toNNReal] W :=
    measurable_const.indicator hB
  have hlp : MemLp W 2 Q := MemLp.of_bound
    (hW.mono ((vectorBrownianFiltration D.N).le _) le_rfl).aestronglyMeasurable ‖w‖
    (.of_forall fun z => by by_cases hz : z ∈ B <;> simp [W, hz])
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  unfold DirectionNativeStatement at native
  have hdir := (native D.positiveSize D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne'
    ht D.floorRange.1 D.profile.property r b hrb W hW hlp).2.2
  change (∫ z, vectorMeasureCovarianceQuadratic D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) b z (W z) ∂Q) ≤ (∫ z, ‖W z‖ ^ 2 ∂Q) / directionClock D r b at hdir
  have hq : (fun z => vectorMeasureCovarianceQuadratic D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) b z (W z)) = B.indicator (fun z =>
      vectorMeasureCovarianceQuadratic D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) b z w) := by
    funext z
    by_cases hz : z ∈ B <;> simp [W, hz, vectorMeasureCovarianceQuadratic]
  have hnorm : (fun z => ‖W z‖ ^ 2) = B.indicator (fun _ => ‖w‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ B <;> simp [W, hz]
  rw [hq, hnorm, integral_indicator hBm, integral_indicator hBm, setIntegral_const, smul_eq_mul] at hdir
  exact (le_div_iff₀ (directionClock_pos D hρ r b hrb)).mp hdir

private theorem direction_bound_on_usual_set (native : DirectionNativeStatement)
    (obs : ObservedPastIdentificationObservationInversionStatement)
    (D : Trial) (hρ : 0 < D.ρ) (a b : Level) (hab : a < b)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (path : Ω → Sample D)
    (hp : MeasurePreserving path P (physicalLaw D))
    {A : Set Ω} (hA : MeasurableSet[
      MeasurableSpace.comap path (augmentedPast (physicalLaw D) (observedPast D) a)] A)
    (w : Field D.N) :
    (∫ x in A, covarianceQuadratic (spinCovariance D b (path x).1) (fun i => w i) ∂P) *
      directionClock D a b ≤ P.real A * ‖w‖ ^ 2 := by
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let Q := vectorMeasureDisorderTilt (n := D.N) D.profile.val D.β (oldTime D) D.s
  let base : Ω → VectorDisorderBrownianSample D.N := fun x => (path x).1
  have hbase : MeasurePreserving base P Q :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).comp hp
  have ha1 : a ≠ 1 := ne_of_lt (hab.trans_le (show b ≤ 1 from b.property.2))
  have hs {r : Level} (har : a < r) :
      ∃ B, MeasurableSet[vectorBrownianFiltration D.N (r : ℝ).toNNReal] B ∧
        (path ⁻¹' S) =ᵐ[P] (base ⁻¹' B) := by
    have hSr : MeasurableSet[observedPast D r ⊔
        MeasurableSpace.generateFrom {s : Set (Sample D) | physicalLaw D s = 0}] S := by
      unfold augmentedPast at hS
      rw [ite_eq_right ha1] at hS
      have hle := iInf_le (fun q : {q : Level // a < q} => observedPast D q.val ⊔
        MeasurableSpace.generateFrom {s : Set (Sample D) | physicalLaw D s = 0}) ⟨r, har⟩
      exact hle S hS
    obtain ⟨T, hT, hST⟩ := exists_ae_raw_set (physicalLaw D) (observedPast D r) hSr
    rw [(obs D hρ r).1] at hT
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
    exact ⟨B, hB, hp.quasiMeasurePreserving.ae hST⟩
  let I := ∫ x in path ⁻¹' S, covarianceQuadratic (spinCovariance D b (path x).1)
    (fun i => w i) ∂P
  let K := P.real (path ⁻¹' S) * ‖w‖ ^ 2
  change I * directionClock D a b ≤ K
  have hclosed : IsClosed {r : ℝ | I * directionClock D r b ≤ K} :=
    isClosed_le ((continuous_directionClock D b).const_mul I) continuous_const
  apply (closure_minimal ?_ hclosed : closure (Ioo (a : ℝ) (b : ℝ)) ⊆ _)
    (show (a : ℝ) ∈ closure (Ioo (a : ℝ) (b : ℝ)) by
      rw [closure_Ioo (ne_of_lt (show (a : ℝ) < (b : ℝ) from hab))]
      exact ⟨le_rfl, hab.le⟩)
  intro r hr
  let r' : Level := ⟨r, a.property.1.trans hr.1.le, hr.2.le.trans b.property.2⟩
  obtain ⟨B, hB, hSB⟩ := hs (r := r') hr.1
  have hBm := (vectorBrownianFiltration D.N).le _ B hB
  have hmeasure : P.real (path ⁻¹' S) = Q.real B := by
    rw [measureReal_congr hSB]
    change (P (base ⁻¹' B)).toReal = (Q B).toReal
    rw [← Measure.map_apply hbase.measurable hBm, hbase.map_eq]
  have hI : I = ∫ z in B, vectorMeasureCovarianceQuadratic D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) b z w ∂Q := by
    change (∫ x in path ⁻¹' S, covarianceQuadratic (spinCovariance D b (base x))
      (fun i => w i) ∂P) = _
    rw [Measure.restrict_congr_set hSB]
    have hm := measurable_covarianceQuadratic (measurable_spinCovariance D b) (fun i => w i)
    have he := setIntegral_map (μ := P) hBm hm.aestronglyMeasurable hbase.measurable.aemeasurable
    rw [hbase.map_eq] at he
    rw [← he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (spinCovariance_ae_eq_native D b)] with z hz
    simp only [covarianceQuadratic, vectorMeasureCovarianceQuadratic, hz]
  change I * directionClock D r' b ≤ K
  rw [hI, show K = Q.real B * ‖w‖ ^ 2 from congrArg (· * ‖w‖ ^ 2) hmeasure]
  exact direction_bound_on_raw_set native D hρ r' b hr.2 B hB w

private theorem covarianceQuadratic_eq_dotProduct {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    covarianceQuadratic A w = w ⬝ᵥ (A *ᵥ w) := by
  simp only [covarianceQuadratic, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem covarianceQuadratic_gap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k : ℝ) (w : Fin n → ℝ) :
    covarianceQuadratic (k • 1 - A) w = k * (∑ i, w i ^ 2) - covarianceQuadratic A w := by
  rw [covarianceQuadratic_eq_dotProduct, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, ← covarianceQuadratic_eq_dotProduct]
  simp only [smul_eq_mul, dotProduct, pow_two]

private theorem ae_covariance_matrix_order {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (hsymm : ∀ᵐ x ∂P, (A x).IsHermitian)
    (hdir : ∀ w : Field n, ∀ᵐ x ∂P,
      0 ≤ covarianceQuadratic (A x) (fun i => w i) ∧
        covarianceQuadratic (A x) (fun i => w i) ≤ k * ‖w‖ ^ 2) :
    ∀ᵐ x ∂P, (A x).PosSemidef ∧ (k • 1 - A x).PosSemidef := by
  let R : (Fin n → ℚ) → (Fin n → ℝ) := fun w i => (w i : ℝ)
  have hd : DenseRange R := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hrat : ∀ᵐ x ∂P, ∀ w : Fin n → ℚ, 0 ≤ covarianceQuadratic (A x) (R w) ∧
      covarianceQuadratic (A x) (R w) ≤ k * ∑ i, (R w i) ^ 2 :=
    ae_all_iff.2 fun w => by
      simpa only [EuclideanSpace.real_norm_sq_eq] using hdir (WithLp.toLp 2 (R w))
  filter_upwards [hsymm, hrat] with x hsym hx
  have hquad : Continuous (covarianceQuadratic (A x)) := by
    unfold covarianceQuadratic
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  have hnorm : Continuous (fun w : Fin n → ℝ => k * ∑ i, w i ^ 2) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).const_mul k
  have hall (w : Fin n → ℝ) : 0 ≤ covarianceQuadratic (A x) w ∧
      covarianceQuadratic (A x) w ≤ k * ∑ i, w i ^ 2 :=
    hd.induction_on w ((isClosed_le continuous_const hquad).inter (isClosed_le hquad hnorm)) hx
  constructor
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsym, fun w => ?_⟩
    simpa only [star_trivial, ← covarianceQuadratic_eq_dotProduct] using (hall w).1
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all k)).sub hsym, fun w => ?_⟩
    rw [star_trivial, ← covarianceQuadratic_eq_dotProduct, covarianceQuadratic_gap]
    exact sub_nonneg.mpr (hall w).2

private theorem condExp_covariance_matrix_order {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : MeasurableSpace Ω) (hF : F ≤ m)
    {n : ℕ} (C : Ω → Matrix (Fin n) (Fin n) ℝ) (k : ℝ)
    (hi : ∀ i j, Integrable (fun x => C x i j) P) (hC : ∀ᵐ x ∂P, (C x).PosSemidef)
    (hset : ∀ (w : Field n) (A : Set Ω), MeasurableSet[F] A →
      (∫ x in A, covarianceQuadratic (C x) (fun i => w i) ∂P) ≤ P.real A * (k * ‖w‖ ^ 2)) :
    let C_F : Ω → Matrix (Fin n) (Fin n) ℝ := fun x i j => P[(fun y => C y i j) | F] x
    ∀ᵐ x ∂P, (C_F x).PosSemidef ∧ (k • 1 - C_F x).PosSemidef := by
  let _ : MeasurableSpace Ω := m
  let C_F : Ω → Matrix (Fin n) (Fin n) ℝ := fun x i j => P[(fun y => C y i j) | F] x
  apply ae_covariance_matrix_order P C_F k
  · have h (i j : Fin n) :
        (fun x => C_F x j i) =ᵐ[P] (fun x => C_F x i j) :=
      condExp_congr_ae (hC.mono fun x hx => by simpa only [star_trivial] using hx.isHermitian.apply i j)
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (h i)] with x hx
    exact Matrix.IsHermitian.ext fun i j => by simpa only [star_trivial] using hx i j
  · intro w
    let f := fun x => covarianceQuadratic (C x) (fun i => w i)
    have hfi : Integrable f P := integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => ((hi i j).mul_const (w i)).mul_const (w j)
    have hlin : P[f | F] =ᵐ[P] (fun x => covarianceQuadratic (C_F x) (fun i => w i)) := by
      simpa only [f, C_F, covarianceQuadratic, mul_comm, mul_left_comm, mul_assoc] using
        condExp_double_sum_coeff P F (fun i j x => C x i j) (fun i => w i) hi
    have hnonneg : 0 ≤ᵐ[P] P[f | F] := condExp_nonneg (hC.mono fun x hx => by
      change 0 ≤ covarianceQuadratic (C x) _
      rw [covarianceQuadratic_eq_dotProduct]
      simpa only [star_trivial] using hx.dotProduct_mulVec_nonneg (fun i => w i))
    have hbound : P[f | F] ≤ᵐ[P] fun _ => k * ‖w‖ ^ 2 := by
      refine ae_le_of_past_setIntegral_le F P hF _ _ stronglyMeasurable_condExp
        stronglyMeasurable_const integrable_condExp (integrable_const _) ?_
      intro A hA
      rw [setIntegral_condExp hF hfi hA, setIntegral_const, smul_eq_mul]
      exact hset w A hA
    filter_upwards [hlin, hnonneg, hbound] with x hx hlo hhi
    rw [← hx]
    exact ⟨hlo, hhi⟩

private theorem integral_covarianceQuadratic_condExp {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E : MeasurableSpace Ω) (hE : E ≤ m)
    {n : ℕ} (C : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hi : ∀ i j, Integrable (fun x => C x i j) P)
    (hb : ∀ i j, ∀ᵐ x ∂P, ‖C x i j‖ ≤ 2)
    (V : Ω → Field n) (hV : Measurable[E] V) (hV2 : MemLp V 2 P) :
    let C_E : Ω → Matrix (Fin n) (Fin n) ℝ := fun x i j => P[(fun y => C y i j) | E] x
    Integrable (fun x => covarianceQuadratic (C_E x) (fun i => V x i)) P ∧
      (∫ x, covarianceQuadratic (C x) (fun i => V x i) ∂P) =
        ∫ x, covarianceQuadratic (C_E x) (fun i => V x i) ∂P := by
  let _ : MeasurableSpace Ω := m
  let C_E : Ω → Matrix (Fin n) (Fin n) ℝ := fun x i j => P[(fun y => C y i j) | E] x
  have hVi (i : Fin n) : MemLp (fun x => V x i) 2 P :=
    hV2.norm.mono' ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      hV2.aestronglyMeasurable) (.of_forall fun x => PiLp.norm_apply_le (V x) i)
  have hprod (i j : Fin n) : Integrable (fun x => V x i * V x j) P :=
    (hVi i).integrable_mul (hVi j)
  have hterm (A : Ω → Matrix (Fin n) (Fin n) ℝ)
      (hA : ∀ i j, Integrable (fun x => A x i j) P)
      (hB : ∀ i j, ∀ᵐ x ∂P, ‖A x i j‖ ≤ 2) (i j : Fin n) :
      Integrable (fun x => A x i j * (V x i * V x j)) P :=
    (hprod i j).bdd_mul (hA i j).aestronglyMeasurable (hB i j)
  have hC := hterm C hi hb
  have hCE := hterm C_E (fun _ _ => integrable_condExp)
    (fun i j => ae_bdd_norm_condExp_of_ae_bdd_norm (m := E) (hb i j))
  have hcoord (i : Fin n) : Measurable[E] (fun x => V x i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp hV
  have hpair (i j : Fin n) :
      (∫ x, C x i j * (V x i * V x j) ∂P) = ∫ x, C_E x i j * (V x i * V x j) ∂P := by
    simpa only [C_E, mul_comm] using
      (integral_known_mul_condExp E hE (fun x => V x i * V x j) (fun x => C x i j)
        ((hcoord i).mul (hcoord j)).stronglyMeasurable (hi i j)
        (by simpa only [mul_comm] using hC i j)).symm
  simp only [covarianceQuadratic, mul_assoc]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hCE i j, ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hC i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hCE i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hC i j), integral_finsetSum _ (fun j _ => hCE i j)]
  exact Finset.sum_congr rfl fun j _ => hpair i j

public theorem earlierDirectionCovariance_of_deps :
    SpinMomentsBracketsStatement → DirectionNativeStatement →
      ObservedPastIdentificationStatement → EarlierDirectionCovarianceStatement := by
  intro moments native observed D hN hρ a b hab
  have hsize : (0 : ℝ) < D.N := by exact_mod_cast D.positiveSize
  have hclock := directionClock_pos D hρ a b hab
  have helapsed : 0 < elapsedClock D a b :=
    (elapsedClock_eq_directionClock D a b).symm ▸ mul_pos hsize hclock
  refine ⟨helapsed, ?_⟩
  intro Ω m P hP path F E hp hcompat
  let _ : MeasurableSpace Ω := m
  obtain ⟨hF, hFE, hE, hfuture⟩ := hcompat
  have hFm := hFE.trans hE
  have hpRaw := measurePreserving_of_completion hp
  let C : Ω → Matrix (Fin D.N) (Fin D.N) ℝ := fun x => spinCovariance D b (path x).1
  let C_E : Ω → Matrix (Fin D.N) (Fin D.N) ℝ := fun x i j => P[(fun y => C y i j) | E] x
  let C_F : Ω → Matrix (Fin D.N) (Fin D.N) ℝ := fun x i j => P[(fun y => C y i j) | F] x
  let k := (D.N : ℝ) / elapsedClock D a b
  have hk : k = 1 / directionClock D a b := by
    dsimp only [k]
    rw [elapsedClock_eq_directionClock D a b]
    field_simp [hsize.ne', hclock.ne']
  let base : Ω → VectorDisorderBrownianSample D.N := fun x => (path x).1
  have hbmp : MeasurePreserving base P
      (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s) :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β
      (oldTime D) D.s (oldTimeBound D)).comp hpRaw
  have hb : ∀ᵐ x ∂P, ∀ i j, ‖C x i j‖ ≤ 2 := by
    filter_upwards [hbmp.quasiMeasurePreserving.ae (spinCovariance_ae_eq_native D b),
      hbmp.quasiMeasurePreserving.ae (vectorMeasureSpinCovariance_entry_bound (n := D.N)
        D.profile.val D.β (oldTime D) D.s (oldTimeBound D) b)] with x he hn i j
    change ‖spinCovariance D b (base x) i j‖ ≤ 2
    rw [he, Real.norm_eq_abs]
    exact hn i j
  have hi (i j : Fin D.N) : Integrable (fun x => C x i j) P :=
    (integrable_const (2 : ℝ)).mono' ((measurable_spinCovariance D b i j).comp
        hbmp.measurable).aestronglyMeasurable (hb.mono fun _ hx => hx i j)
  have hpsd : ∀ᵐ x ∂P, (C x).PosSemidef :=
    hpRaw.quasiMeasurePreserving.ae ((moments.2.1 D hN hρ).2.2.2.mono fun z hz => (hz b).1)
  have horder : ∀ᵐ x ∂P, (C_F x).PosSemidef ∧ (k • 1 - C_F x).PosSemidef := by
    refine condExp_covariance_matrix_order P F hFm C k hi hpsd ?_
    intro w A hA
    rw [hF] at hA
    have h := direction_bound_on_usual_set native observed.1 D hρ a b hab P path hpRaw hA w
    calc
      _ ≤ (P.real A * ‖w‖ ^ 2) / directionClock D a b := (le_div_iff₀ hclock).mpr h
      _ = _ := by rw [hk]; ring
  have hCE : ∀ᵐ x ∂P, C_E x = C_F x := by
    have he (i j : Fin D.N) : (fun x => C_E x i j) =ᵐ[P] (fun x => C_F x i j) := by
      let q : Ici a := ⟨b, hab.le⟩
      let g : MomentFuture D a → ℝ := fun y => stateCovariance D b (y.1, y.2.1 q) i j
      have hg : Measurable g := (measurable_stateCovariance D b i j).comp
        (measurable_fst.prodMk ((measurable_pi_apply q).comp measurable_snd.fst))
      have heq : (fun x => C x i j) = g ∘ (momentFuture D a ∘ path) := by
        funext x
        exact congrFun (congrFun (spinCovariance_eq_state D b (path x).1) i) j
      change P[(fun x => C x i j) | E] =ᵐ[P] P[(fun x => C x i j) | F]
      rw [heq]
      exact condExp_eq_of_future_indicators P F E hFm hE (momentFuture D a ∘ path)
        ((measurable_momentFuture D a).comp hpRaw.measurable) hfuture g hg (heq ▸ hi i j)
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (he i)] with x hx
    funext i j
    exact hx i j
  have hmatrix : ∀ᵐ x ∂P, (C_E x).PosSemidef ∧ (k • 1 - C_E x).PosSemidef := by
    filter_upwards [horder, hCE] with x h hx
    rwa [hx]
  refine ⟨hmatrix, ?_⟩
  intro V hV hV2
  obtain ⟨hInt, hEq⟩ := integral_covarianceQuadratic_condExp P E hE C hi
    (fun i j => hb.mono fun _ hx => hx i j) V hV hV2
  have hnorm : Integrable (fun x => ‖V x‖ ^ 2) P := by
    have h := hV2.norm.integrable_mul hV2.norm
    change Integrable (fun x => ‖V x‖ * ‖V x‖) P at h
    simpa only [pow_two] using h
  have hineq : (∫ x, covarianceQuadratic (C x) (fun i => V x i) ∂P) ≤
      k * (∫ x, ‖V x‖ ^ 2 ∂P) := by
    rw [hEq, ← integral_const_mul]
    apply integral_mono_ae hInt (hnorm.const_mul k)
    filter_upwards [hmatrix] with x hx
    have h := hx.2.dotProduct_mulVec_nonneg (fun i => V x i)
    rw [star_trivial, ← covarianceQuadratic_eq_dotProduct, covarianceQuadratic_gap,
      ← EuclideanSpace.real_norm_sq_eq] at h
    exact sub_nonneg.mp h
  have hmain : (∫ x, covarianceQuadratic (C x) (fun i => V x i) ∂P) ≤
      (D.N : ℝ) * (∫ x, ‖V x‖ ^ 2 ∂P) / elapsedClock D a b :=
    hineq.trans_eq (by dsimp only [k]; ring)
  refine ⟨hmain, ?_⟩
  rw [integral_div]
  apply (div_le_iff₀ hsize).2
  exact hmain.trans_eq (by ring)

end SKUpper
