module
public import SKUpper.Assemblies.II.FiniteSchemeRestartGibbsSquare
public import SKUpper.Assemblies.II.RestartFinitePredictableMemLp
public import SKUpper.Assemblies.II.RestartPhysicalEventProjection
public import StochasticCalculus.ItoMaximal
public import SKUpper.Assemblies.II.RestartNativeClockRectangle
public import SKUpper.Assemblies.II.RestartRawCellCover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup StochasticCalculus
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal BigOperators Topology

namespace SKUpper

theorem squareNativeTime_mono (a : Level) :
    Monotone (fun q : Level => ((q : ℝ) - (a : ℝ)).toNNReal) :=
  fun q r h => Real.toNNReal_le_toNNReal (sub_le_sub_right (show (q : ℝ) ≤ (r : ℝ) from h) _)

def squareNativeElapsedFiltration (n : ℕ) (a : Level) :
    Filtration Level (inferInstance : MeasurableSpace (VectorDisorderBrownianSample n)) :=
  monotoneReindexFiltration (vectorBrownianFiltration n)
    (fun q : Level => ((q : ℝ) - (a : ℝ)).toNNReal) (squareNativeTime_mono a)

set_option maxHeartbeats 1400000

theorem finiteSchemeRestartPredictableCoefficient_apply_of_openCell
    {Ω : Type} {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (g : Ω → Couplings n × ℝ) (selected : Configuration n → Bool)
    (Y : Level → Ω → Field n) (i : ℕ) (hi : i < k+2) (q : Level)
    (hq : (q : ℝ) ∈ Ioo (s.q i) (s.q (i+1))) (ω : Ω) (l : Fin n) :
    finiteSchemeRestartPredictableCoefficient s β t g selected Y q ω l =
      finiteSchemeCellCoordinate s β t (g ω) i (fun σ => if selected σ then 1 else 0)
        l q (Y q ω) := by
  classical
  have hnode (j : ℕ) (hj : j ≤ k+2) : (finiteSchemePredictableBoundary s j : ℝ) = s.q j :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨s.q_nonneg hj, s.q_le_one hj⟩)
  have hmem : q ∈ Ioc (finiteSchemePredictableBoundary s i)
      (finiteSchemePredictableBoundary s (i+1)) := by
    change (finiteSchemePredictableBoundary s i : ℝ) < (q : ℝ) ∧
      (q : ℝ) ≤ (finiteSchemePredictableBoundary s (i+1) : ℝ)
    rw [hnode i (by omega), hnode (i+1) hi]
    exact ⟨hq.1, hq.2.le⟩
  unfold finiteSchemeRestartPredictableCoefficient
  change (∑ j ∈ Finset.range (k+2), (Ioc (finiteSchemePredictableBoundary s j)
    (finiteSchemePredictableBoundary s (j+1))).indicator _ q) = _
  rw [Finset.sum_eq_single i, indicator_of_mem hmem]
  · intro j hj hji
    apply indicator_of_notMem
    intro h
    have hj' := Finset.mem_range.mp hj
    change (finiteSchemePredictableBoundary s j : ℝ) < (q : ℝ) ∧
      (q : ℝ) ≤ (finiteSchemePredictableBoundary s (j+1) : ℝ) at h
    rw [hnode j (by omega), hnode (j+1) hj'] at h
    rcases lt_or_gt_of_ne hji with hjlt | hjgt
    · exact (not_le_of_gt hq.1) (h.2.trans (s.q_mono' i (by omega) _ (by omega)))
    · exact (not_le_of_gt h.1) (hq.2.le.trans (s.q_mono' j (by omega) _ (by omega)))
  · intro h
    exact (h (Finset.mem_range.mpr hi)).elim

def finiteRestartSquareState (D : Trial) (a : Level) (g : Couplings D.N × ℝ)
    (x : Field D.N) (q : Level) (ω : VectorDisorderBrownianSample D.N) : Field D.N :=
  vectorRestartState D.profile.val D.β (oldTime D) (oldTimeBound D) a g x
    (( (q : ℝ) - (a : ℝ)).toNNReal) ω

def finiteRestartSquareMean (D : Trial) (a : Level) (g : Couplings D.N × ℝ)
    (x : Field D.N) (selected : Configuration D.N → Bool)
    (q : Level) (ω : VectorDisorderBrownianSample D.N) : ℝ :=
  ∫ σ, (if selected σ then (1 : ℝ) else 0)
    ∂pinRestartSpin D g q (finiteRestartSquareState D a g x q ω)

def finiteRestartSquareNativeEnergy (D : Trial) {k : ℕ} (s : RSBScheme k)
    (a : Level) (g : Couplings D.N × ℝ) (x : Field D.N)
    (selected : Configuration D.N → Bool) (q : Level × VectorDisorderBrownianSample D.N) : ℝ :=
  ‖finiteSchemeRestartPredictableCoefficient s D.β (oldTime D) (fun _ => g) selected
    (finiteRestartSquareState D a g x) q.1 q.2‖^2

private theorem finiteRestartSquareMean_data (D : Trial) (hρ : 0 < D.ρ) (a : Level)
    (g : Couplings D.N × ℝ) (x : Field D.N) (selected : Configuration D.N → Bool) :
    (∀ q, Measurable (finiteRestartSquareMean D a g x selected q)) ∧
    (∀ ω, Continuous (fun q => finiteRestartSquareMean D a g x selected q ω)) ∧
    (∀ q ω, ‖finiteRestartSquareMean D a g x selected q ω‖ ≤ 1) := by
  let v (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
  have hv (σ : Configuration D.N) : ‖v σ‖ ≤ 1 := by unfold v; split <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have hx : Measurable (finiteRestartSquareState D a g x q) :=
      ((stronglyAdapted_vectorRestartState D.profile.val D.β (oldTime D) (oldTimeBound D) a g x
        (((q : ℝ) - (a : ℝ)).toNNReal)).measurable).mono ((vectorBrownianFiltration D.N).le _) le_rfl
    let K := cavityVectorEndpointSpinKernel (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) q
    have hK : Measurable (fun y : VectorState D.N => ∫ σ, v σ ∂K y) :=
      ((measurable_of_finite v).stronglyMeasurable.integral_kernel (κ := K)).measurable
    have hp : Measurable (fun ω : VectorDisorderBrownianSample D.N =>
        (g, finiteRestartSquareState D a g x q ω)) := measurable_const.prodMk hx
    exact hK.comp hp
  · intro ω
    apply continuous_pinRestartSpinMean_along_path D hρ g v
    have hτ : Continuous (fun q : Level => ((q : ℝ) - (a : ℝ)).toNNReal) :=
      continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const)
    exact (continuous_vectorRestartState D.profile.val D.β (oldTime D) (oldTimeBound D) a g x ω).comp hτ
  · intro q ω
    let K := pinRestartSpin D g q (finiteRestartSquareState D a g x q ω)
    have : IsProbabilityMeasure K := by unfold K pinRestartSpin; infer_instance
    simpa only [finiteRestartSquareMean, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K) (.of_forall hv)

theorem finiteRestartSquareNativeEnergy_data (D : Trial) {k : ℕ} (s : RSBScheme k)
    (a : Level) (g : Couplings D.N × ℝ) (x : Field D.N)
    (selected : Configuration D.N → Bool) :
    Measurable (finiteRestartSquareNativeEnergy D s a g x selected) ∧
    Integrable (finiteRestartSquareNativeEnergy D s a g x selected)
      ((elapsedMeasure a 1).prod (vectorDisorderBrownianMeasure D.N)) := by
  let F := squareNativeElapsedFiltration D.N a
  let Y := finiteRestartSquareState D a g x
  let ξ := finiteSchemeRestartPredictableCoefficient s D.β (oldTime D) (fun _ => g) selected Y
  have hY : StronglyAdapted F Y := fun q =>
    stronglyAdapted_vectorRestartState D.profile.val D.β (oldTime D) (oldTimeBound D) a g x
      (((q : ℝ) - (a : ℝ)).toNNReal)
  have hτ : Continuous (fun q : Level => ((q : ℝ) - (a : ℝ)).toNNReal) :=
    continuous_real_toNNReal.comp (continuous_subtype_val.sub continuous_const)
  have hc (ω : VectorDisorderBrownianSample D.N) : Continuous (fun q => Y q ω) :=
    (continuous_vectorRestartState D.profile.val D.β (oldTime D) (oldTimeBound D) a g x ω).comp hτ
  have hpred := stronglyPredictable_finiteSchemeRestartPredictableCoefficient F s D.β (oldTime D)
    (fun _ => g) selected measurable_const Y hY hc
  have hle : F.predictable ≤ (inferInstance : MeasurableSpace (Level × VectorDisorderBrownianSample D.N)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun _ hA => (measurableSet_singleton _).prod (F.le ⊥ _ hA))
      (fun q _ hA => measurableSet_Ioi.prod (F.le q _ hA))
  have hL := memLp_finiteSchemeRestartPredictableCoefficient F (vectorDisorderBrownianMeasure D.N)
    s D.β (oldTime D) (fun _ => g) selected measurable_const Y hY hc a 1
  exact ⟨((hpred.measurable.mono hle le_rfl).norm.pow_const 2), hL.norm.integrable_sq⟩

theorem finiteRestartSquare_native_openCell (D : Trial) (hρ : 0 < D.ρ)
    {k : ℕ} (s : RSBScheme k) (hν : Paper.parisiSchemeMeasure s = D.profile.val)
    (a : Level) (g : Couplings D.N × ℝ) (x : Field D.N) (selected : Configuration D.N → Bool)
    (i : ℕ) (hi : i < k+2) (u r : Level) (hau : a ≤ u) (hur : u ≤ r)
    (hleft : s.q i ≤ (u:ℝ)) (hright : (r:ℝ) < s.q (i+1))
    {A : Set (VectorDisorderBrownianSample D.N)}
    (hA : MeasurableSet[squareNativeElapsedFiltration D.N a u] A) :
    let P := vectorDisorderBrownianMeasure D.N
    let M := finiteRestartSquareMean D a g x selected
    let f := finiteRestartSquareNativeEnergy D s a g x selected
    (∫ ω in A, (M r ω)^2 - (M u ω)^2 ∂P) =
      ∫ z in Ioc u r ×ˢ A, f z ∂(elapsedMeasure a 1).prod P := by
  intro P M f
  let U := ((u : ℝ) - (a : ℝ)).toNNReal
  let R := ((r : ℝ) - (a : ℝ)).toNNReal
  let τ (q : Level) := ((q : ℝ) - (a : ℝ)).toNNReal
  let Q (v : ℝ≥0) := projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (v : ℝ))
  let Z : VectorDisorderBrownianSample D.N → ℝ := A.indicator (fun _ => 1)
  let v (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
  have har := hau.trans hur
  have hUR : U ≤ R := squareNativeTime_mono a hur
  have hu : (u : ℝ) = (a : ℝ) + (U : ℝ) := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hau)]; ring
  have hr : (r : ℝ) = (a : ℝ) + (R : ℝ) := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr har)]; ring
  have hQ (w : ℝ≥0) (hw : w ≤ R) : (Q w : ℝ) = (a : ℝ) + (w : ℝ) :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one
      ⟨add_nonneg a.property.1 w.coe_nonneg,
        (add_le_add (le_refl (a : ℝ)) (show (w : ℝ) ≤ R from hw)).trans (hr ▸ r.property.2)⟩)
  have hQR : Q R = r := Subtype.ext ((hQ R le_rfl).trans hr.symm)
  have hQU : Q U = u := Subtype.ext ((hQ U hUR).trans hu.symm)
  have htimeQ (w : ℝ≥0) (hw : w ≤ R) : τ (Q w) = w := by
    unfold τ
    rw [hQ w hw, add_sub_cancel_left, Real.toNNReal_coe]
  have hmA := (squareNativeElapsedFiltration D.N a).le u A hA
  have hmZ : Measurable[vectorBrownianFiltration D.N U] Z := measurable_const.indicator hA
  have hZ (ω : VectorDisorderBrownianSample D.N) : ‖Z ω‖ ≤ (1 : ℝ≥0) := by
    by_cases hω : ω ∈ A <;> simp [Z, hω]
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hNat := (finiteSchemeRestart_cell_spin_square_past D.positiveSize s D.β (oldTime D)
    D.positiveBeta.ne' ht a g x i (by omega) v U R hUR (hu ▸ hleft) (hr ▸ hright)
    Z hmZ 1 hZ).2
  dsimp only at hNat
  rw [show projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (U : ℝ)) = u from hQU,
    show projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (R : ℝ)) = r from hQR, hν] at hNat
  have hL :
      (∫ ω in A, (M r ω)^2 - (M u ω)^2 ∂P) =
        ∫ ω, Z ω * ((M r ω)^2 - (M u ω)^2) ∂P := by
    rw [← integral_indicator hmA]
    apply integral_congr_ae
    refine .of_forall fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [Z, hω]
  rw [hL]
  refine hNat.trans ?_
  obtain ⟨hfm, hfi⟩ := finiteRestartSquareNativeEnergy_data D s a g x selected
  let : IsFiniteMeasure (elapsedMeasure a 1) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) ((1 : Level) : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  have hMap := map_native_clock_crop (b := (1 : Level)) hau hur r.property.2
  have hmap (ω : VectorDisorderBrownianSample D.N) :
      (∫ w in Ioc U R, f (Q w, ω) ∂nonnegativeLebesgueMeasure) =
        ∫ w in Ioc u r, f (w, ω) ∂elapsedMeasure a 1 := by
    rw [← hMap]
    exact (integral_map (continuous_projIcc.measurable.comp
      (measurable_const.add NNReal.continuous_coe.measurable)).aemeasurable
      ((hfm.comp measurable_prodMk_right).aestronglyMeasurable)).symm
  have hInt : (∫ ω, (∫ w in Ioc U R, Z ω * f (Q w, ω) ∂nonnegativeLebesgueMeasure) ∂P) =
      ∫ z in Ioc u r ×ˢ A, f z ∂(elapsedMeasure a 1).prod P := by
    simp_rw [integral_const_mul, hmap]
    have hI (ω : VectorDisorderBrownianSample D.N) :
        Z ω * (∫ w in Ioc u r, f (w, ω) ∂elapsedMeasure a 1) =
          A.indicator (fun y => ∫ w in Ioc u r, f (w, y) ∂elapsedMeasure a 1) ω := by
      by_cases hω : ω ∈ A <;> simp [Z, hω]
    simp_rw [hI, integral_indicator hmA]
    rw [← Measure.prod_restrict]
    exact (integral_prod_symm _ (hfi.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))).symm
  refine (integral_congr_ae (.of_forall fun ω => ?_)).trans hInt
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  have hCell : (Q w : ℝ) ∈ Ioo (s.q i) (s.q (i+1)) := by
    rw [hQ w hw.2]
    have hlu : (U : ℝ) < w := hw.1
    have hru : (w : ℝ) ≤ R := hw.2
    constructor <;> linarith
  have hEq l := finiteSchemeRestartPredictableCoefficient_apply_of_openCell s D.β (oldTime D)
    (fun _ => g) selected (finiteRestartSquareState D a g x) i hi (Q w) hCell ω l
  have he (l : Fin D.N) :
      finiteSchemeCellCoordinate s D.β (oldTime D) g i v l (Q w)
          (finiteRestartSquareState D a g x (Q w) ω) =
        Real.sqrt ((1-oldTime D)*D.β^2) * fderiv ℝ
          (finiteSchemeRestartSpinMean s D.β (oldTime D) a g i v w)
          (vectorRestartState D.profile.val D.β (oldTime D) (oldTimeBound D) a g x w ω)
          (EuclideanSpace.single l 1) := by
    unfold finiteSchemeCellCoordinate finiteSchemeRestartSpinMean finiteRestartSquareState
    rw [hQ w hw.2, show s.q (i+1) - ((a : ℝ) + (w : ℝ)) = s.q (i+1) - (a : ℝ) - (w : ℝ) by ring]
    rw [show (((a : ℝ) + (w : ℝ) - (a : ℝ)).toNNReal) = w by
      rw [add_sub_cancel_left, Real.toNNReal_coe]]
  have hpoint : f (Q w, ω) = ((1-oldTime D)*D.β^2) * ∑ l : Fin D.N,
      (fderiv ℝ (finiteSchemeRestartSpinMean s D.β (oldTime D) a g i v w)
        (vectorRestartState D.profile.val D.β (oldTime D) (oldTimeBound D) a g x w ω)
        (EuclideanSpace.single l 1))^2 := by
    dsimp only [f, finiteRestartSquareNativeEnergy]
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hEq l, he l, mul_pow,
      Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (oldTimeBound D)) (sq_nonneg _))]
  rw [hpoint]

theorem integrable_square_of_bounded_one {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → ℝ) (hf : Measurable f)
    (hb : ∀ ω, ‖f ω‖ ≤ 1) : Integrable (fun ω => (f ω)^2) P :=
  (integrable_const (1 : ℝ)).mono' (hf.pow_const 2).aestronglyMeasurable
    (.of_forall fun ω => by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hb ω) 2).trans_eq (one_pow _))

theorem continuous_setIntegral_square_of_bounded_one {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (A : Set Ω)
    (f : Level → Ω → ℝ) (hm : ∀ t, Measurable (f t)) (hC : ∀ ω, Continuous (fun t => f t ω))
    (hb : ∀ t ω, ‖f t ω‖ ≤ 1) :
    Continuous (fun t => ∫ ω in A, (f t ω)^2 ∂P) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (.of_forall fun u => ((hm u).pow_const 2).aestronglyMeasurable)
    (.of_forall fun u => .of_forall fun ω => ?_) (integrable_const _) ?_
  · rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb u ω) 2).trans_eq (one_pow _)
  · exact .of_forall fun ω => ((hC ω).pow 2).continuousAt

private theorem square_elapsed_clock_singleton_zero (a b t : Level) :
    elapsedMeasure a b {t} = 0 := by
  unfold elapsedMeasure
  rw [Measure.map_apply continuous_projIcc.measurable (measurableSet_singleton _),
    Measure.restrict_apply (continuous_projIcc.measurable (measurableSet_singleton _))]
  apply measure_mono_null _ (measure_singleton (t : ℝ))
  intro r hr
  have h01 : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hr.2.1, hr.2.2.trans b.property.2⟩
  have ht : projIcc 0 1 zero_le_one r = t := hr.1
  rw [projIcc_of_mem _ h01] at ht
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val ht)

theorem finiteRestartSquare_native_rectangle (D : Trial) (hρ : 0 < D.ρ) {k : ℕ}
    (scheme : RSBScheme k) (hν : Paper.parisiSchemeMeasure scheme = D.profile.val)
    (a : Level) (g : Couplings D.N × ℝ) (x : Field D.N) (selected : Configuration D.N → Bool)
    (s t : Level) (has : a ≤ s) (hst : s ≤ t)
    {A : Set (VectorDisorderBrownianSample D.N)}
    (hA : MeasurableSet[squareNativeElapsedFiltration D.N a s] A) :
    let P := vectorDisorderBrownianMeasure D.N
    let M := finiteRestartSquareMean D a g x selected
    let f := finiteRestartSquareNativeEnergy D scheme a g x selected
    (∫ ω in A, (M t ω)^2 - (M s ω)^2 ∂P) =
      ∫ z in Ioc s t ×ˢ A, f z ∂(elapsedMeasure a 1).prod P := by
  intro P M f
  let F := squareNativeElapsedFiltration D.N a
  let Q := (elapsedMeasure a 1).prod P
  let node (i : ℕ) := finiteSchemePredictableBoundary scheme (min i (k+2))
  have hnode (i : ℕ) (hi : i ≤ k+2) : (node i : ℝ) = scheme.q i := by
    unfold node finiteSchemePredictableBoundary
    rw [min_eq_left hi]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨scheme.q_nonneg hi, scheme.q_le_one hi⟩)
  have hn : Monotone node := by
    intro i j hij
    exact monotone_projIcc zero_le_one
      (scheme.q_mono' (min j (k+2)) (min_le_right _ _) _ (min_le_min_right _ hij))
  have h₀ : node 0 ≤ s := by
    change (node 0 : ℝ) ≤ (s : ℝ)
    rw [hnode 0 (by omega), scheme.q_zero]
    exact s.property.1
  have hN : t ≤ node (k+2) := by
    change (t : ℝ) ≤ (node (k+2) : ℝ)
    rw [hnode (k+2) le_rfl, scheme.q_top]
    exact t.property.2
  have hAm : MeasurableSet A := F.le s A hA
  obtain ⟨hm, hc, hB⟩ := finiteRestartSquareMean_data D hρ a g x selected
  obtain ⟨_, hfi⟩ := finiteRestartSquareNativeEnergy_data D scheme a g x selected
  have hMi (q : Level) : Integrable (fun ω => (M q ω)^2) P :=
    integrable_square_of_bounded_one P _ (hm q) (hB q)
  have hMc := continuous_setIntegral_square_of_bounded_one P A M hm hc hB
  have hQt (r : Level) : Q ({r} ×ˢ (univ : Set (VectorDisorderBrownianSample D.N))) = 0 := by
    change ((elapsedMeasure a 1).prod P) ({r} ×ˢ univ) = 0
    rw [Measure.prod_prod, square_elapsed_clock_singleton_zero, zero_mul]
  have h := stitch_open_grid_pairings P Q hAm (fun _ => 1) (fun q ω => (M q ω)^2)
    f hfi hQt node hn (k+2) hst h₀ hN
    (fun q => by simp only [one_mul]; exact (hMi q).integrableOn)
  simp only [one_mul] at h
  refine h ?_ ?_
  · intro u r _ _ _
    simp_rw [integral_sub (hMi _).integrableOn (hMi u).integrableOn]
    exact ((hMc.tendsto r).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
  · intro i hi u r hsu hiu hur _ hri
    have hleft : scheme.q i ≤ (u:ℝ) := by
      change (node i : ℝ) ≤ (u : ℝ) at hiu
      rwa [hnode i hi.le] at hiu
    have hright : (r:ℝ) < scheme.q (i+1) := by
      change (r : ℝ) < (node (i+1) : ℝ) at hri
      rwa [hnode (i+1) hi] at hri
    exact finiteRestartSquare_native_openCell D hρ scheme hν a g x selected i hi u r
      (has.trans hsu) hur hleft hright (F.mono hsu A hA)

end SKUpper
