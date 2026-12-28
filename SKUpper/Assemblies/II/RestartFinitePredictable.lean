module
public import SKUpper.Assemblies.II.FiniteSchemeRestartScoreScale
public import SKUpper.Assemblies.II.RestartPredictableDelay
public import SKUpper.Definitions.Local.II.EventInnovation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup FourPapersCommon
open SpinGlass SpinGlass.Targets
open scoped BigOperators NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 950000

theorem stronglyPredictable_sum_Ioc {Ω T H I : Type} [m : MeasurableSpace Ω]
    [LinearOrder T] [OrderBot T] [AddCommMonoid H] [TopologicalSpace H] [ContinuousAdd H]
    (F : Filtration T m) (indices : Finset I) (left right : I → T) (g : I → T → Ω → H)
    (hg : ∀ i ∈ indices, IsStronglyPredictable F (g i)) :
    IsStronglyPredictable F (fun t ω =>
      ∑ i ∈ indices, (Ioc (left i) (right i)).indicator (fun r => g i r ω) t) := by
  classical
  change StronglyMeasurable[F.predictable] (Function.uncurry _)
  have hI (i : I) : MeasurableSet[F.predictable] (Ioc (left i) (right i) ×ˢ (univ : Set Ω)) :=
    measurableSet_predictable_Ioc_prod (left i) (right i) MeasurableSet.univ
  have he : (Function.uncurry (fun t ω =>
      ∑ i ∈ indices, (Ioc (left i) (right i)).indicator (fun r => g i r ω) t)) =
      ∑ i ∈ indices, (Ioc (left i) (right i) ×ˢ (univ : Set Ω)).indicator
        (Function.uncurry (g i)) := by
    funext z
    simp only [Function.uncurry, Finset.sum_apply, indicator_apply, mem_prod,
      mem_univ, and_true]
  rw [he]
  exact Finset.stronglyMeasurable_sum indices (fun i hi => (hg i hi).indicator (hI i))

theorem stronglyPredictable_level_of_continuous {Ω : Type} [m : MeasurableSpace Ω]
    (F : Filtration Level m) (V : Level → Ω → ℝ) (hV : StronglyAdapted F V)
    (hcont : ∀ ω, Continuous (fun t => V t ω)) :
    IsStronglyPredictable F V := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let p := projIcc (0 : ℝ) 1 zero_le_one
  let d (n : ℕ) (t : Level) : Level := p ((t : ℝ) - ε n)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hεpos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hd_bot (n : ℕ) : d n ⊥ = ⊥ :=
    projIcc_of_le_left _ (by change (0 : ℝ) - ε n ≤ 0; linarith [hεpos n])
  have hd_lt (n : ℕ) (t : Level) (ht : ⊥ < t) : d n t < t := by
    by_cases hz : (t : ℝ) - ε n ≤ 0
    · have he : d n t = ⊥ := projIcc_of_le_left _ hz
      rwa [he]
    · change (projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) - ε n) : ℝ) < (t : ℝ)
      rw [projIcc_of_mem _ ⟨le_of_not_ge hz, by linarith [t.property.2, hεpos n]⟩]
      linarith [hεpos n]
  have hp : Continuous p := continuous_projIcc
  have hd_tendsto (t : Level) : Tendsto (fun n => d n t) atTop (𝓝 t) := by
    have h := (hp.tendsto (t : ℝ)).comp
      (show Tendsto (fun n => (t : ℝ) - ε n) atTop (𝓝 (t : ℝ)) by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (t : ℝ))).sub hε)
    rw [show p (t : ℝ) = t from projIcc_val zero_le_one t] at h
    exact h
  have hprog := hV.isStronglyProgressive_of_continuous hcont
  have hd n : IsStronglyPredictable F (fun t ω => V (d n t) ω) :=
    stronglyPredictable_of_progressive_level_delay F V hprog (d n)
      (hp.measurable.comp (measurable_subtype_coe.sub measurable_const))
      (hd_bot n) (hd_lt n)
  change StronglyMeasurable[F.predictable] (Function.uncurry V)
  refine stronglyMeasurable_of_tendsto atTop hd (tendsto_pi_nhds.mpr fun z => ?_)
  exact ((hcont z.2).tendsto z.1).comp (hd_tendsto z.1)

private theorem elapsedMeasure_nullSingletonClass (a b : Level) : NullSingletonClass (elapsedMeasure a b) where
  measure_singleton := by
    intro t
    rw [elapsedMeasure, Measure.map_apply continuous_projIcc.measurable (measurableSet_singleton t),
      Measure.restrict_apply (continuous_projIcc.measurable (measurableSet_singleton t))]
    refine measure_mono_null (t := {(t : ℝ)}) ?_ (measure_singleton _)
    rintro r ⟨hr, hbounds⟩
    have hm : r ∈ Icc (0 : ℝ) 1 := ⟨a.property.1.trans hbounds.1, hbounds.2.trans b.property.2⟩
    exact congrArg Subtype.val ((projIcc_of_mem zero_le_one hm).symm.trans hr)

def finiteSchemePredictableBoundary {k : ℕ} (s : RSBScheme k) (i : ℕ) : Level :=
  projIcc (0 : ℝ) 1 zero_le_one (s.q i)

private theorem finiteSchemePredictableBoundary_val {k : ℕ} (s : RSBScheme k) {i : ℕ} (hi : i ≤ k+2) :
    (finiteSchemePredictableBoundary s i : ℝ) = s.q i :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨s.q_nonneg hi, s.q_le_one hi⟩)

private theorem exists_scheme_open_cell {k : ℕ} (s : RSBScheme k) (z : Level)
    (hz : z ∉ finiteSchemePredictableBoundary s '' (Iic (k+2) : Set ℕ)) :
    ∃ i : ℕ, i < k+2 ∧ (z : ℝ) ∈ Ioo (s.q i) (s.q (i+1)) := by
  have hne (i : ℕ) (hi : i ≤ k+2) : (z : ℝ) ≠ s.q i := by
    intro he
    exact hz ⟨i, hi, Subtype.ext ((finiteSchemePredictableBoundary_val s hi).trans he.symm)⟩
  have ht : (z : ℝ) < s.q (k+2) := by
    rw [s.q_top]
    exact lt_of_le_of_ne z.property.2 (by simpa only [s.q_top] using hne (k+2) le_rfl)
  let h : ∃ i : ℕ, (z : ℝ) < s.q (i+1) := ⟨k+1, ht⟩
  let i := Nat.find h
  have hi : i ≤ k+1 := Nat.find_min' h ht
  refine ⟨i, by omega, ⟨lt_of_le_of_ne ?_ (Ne.symm (hne i (by omega))), Nat.find_spec h⟩⟩
  cases he : i with
  | zero => simpa only [s.q_zero] using z.property.1
  | succ j =>
    have hlt : j < i := by omega
    have hn := Nat.find_min h (show j < Nat.find h from hlt)
    exact le_of_not_gt hn

private theorem scheme_ioc_unique {k : ℕ} (s : RSBScheme k) {z : Level} {i j : ℕ}
    (hi : i < k+2) (hj : j < k+2)
    (hz : z ∈ Ioc (finiteSchemePredictableBoundary s i) (finiteSchemePredictableBoundary s (i+1))) (hne : j ≠ i) :
    z ∉ Ioc (finiteSchemePredictableBoundary s j) (finiteSchemePredictableBoundary s (j+1)) := by
  change (finiteSchemePredictableBoundary s i : ℝ) < (z : ℝ) ∧ (z : ℝ) ≤ (finiteSchemePredictableBoundary s (i+1) : ℝ) at hz
  rw [finiteSchemePredictableBoundary_val s (by omega : i ≤ k+2), finiteSchemePredictableBoundary_val s hi] at hz
  intro hw
  change (finiteSchemePredictableBoundary s j : ℝ) < (z : ℝ) ∧ (z : ℝ) ≤ (finiteSchemePredictableBoundary s (j+1) : ℝ) at hw
  rw [finiteSchemePredictableBoundary_val s (by omega : j ≤ k+2), finiteSchemePredictableBoundary_val s hj] at hw
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge (hw.2.trans (s.q_mono' _ (by omega) _ (by omega)))) hz.1
  · exact (not_lt_of_ge (hz.2.trans (s.q_mono' _ (by omega) _ (by omega)))) hw.1

def finiteSchemeCellCoordinate {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (i : ℕ) (w : QuantitativePaper.Configuration n → ℝ)
    (l : Fin n) (z : Level) (y : Field n) : ℝ :=
  Real.sqrt ((1-t)*β^2) * fderiv ℝ
    (vectorStepResponse (((1-t)*β^2)*(s.q (i+1)-(z : ℝ))) (s.m i)
      (vectorRecursion s β t p (k+1-i)) (fun x => vectorBackwardMean s β t w (i+1) (p,x)))
    y (EuclideanSpace.single l 1)

private theorem continuous_finiteSchemeCellCoordinate {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (i : ℕ) (w : QuantitativePaper.Configuration n → ℝ) (l : Fin n) :
    Continuous (fun u : Level × Field n => finiteSchemeCellCoordinate s β t p i w l u.1 u.2) := by
  obtain ⟨hG⟩ := boundedC3_vectorBackwardMean s β t w (i+1)
  let data := (vectorRecursionJointResponseData s β t (k+1-i) hG).fieldData p
  have hv : Continuous (fun u : Level × Field n => (((1-t)*β^2)*(s.q (i+1)-(u.1 : ℝ)), u.2)) := by
    fun_prop
  have hc := (((data.continuous_response_first (s.m i)).comp hv).clm_apply
    (continuous_const (y := EuclideanSpace.single l 1))).const_mul (Real.sqrt ((1-t)*β^2))
  exact hc

private theorem finiteSchemeCellCoordinate_eq_strictCovariance {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1) (p : Couplings n × ℝ) (y : Field n)
    (i : ℕ) (hi : i ≤ k+1) (selected : QuantitativePaper.Configuration n → Bool)
    (l : Fin n) (z : Level) (hz : (z : ℝ) ∈ Ioo (s.q i) (s.q (i+1))) :
    let ν := Paper.parisiSchemeMeasure s
    let v := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ l)
    let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
    finiteSchemeCellCoordinate s β t p i w l z y =
      Real.sqrt ((1-t)*β^2) *
        (Paper.parisiCDF ν z * schemeEndpointSpinCovariance s β t ht.le z v w (p,y) +
          ∫ r in Ioi z, finiteSchemeRestartFreshCovariance s β t ht.le z p y v w r
            ∂(ν : Measure Paper.Overlap)) := by
  let ν := Paper.parisiSchemeMeasure s
  let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
  let R := vectorStepResponse (((1-t)*β^2)*(s.q (i+1)-(z : ℝ))) (s.m i)
    (vectorRecursion s β t p (k+1-i)) (fun x => vectorBackwardMean s β t w (i+1) (p,x))
  obtain ⟨hG⟩ := boundedC3_vectorBackwardMean s β t w (i+1)
  let data := vectorRecursionJointResponseData s β t (k+1-i) hG
  have hDiff : Differentiable ℝ R :=
    (((data.jointBounds (s.m i)).fieldBounds p).responseRegularity _).differentiable (by norm_num)
  have hVal (x : Field n) :
      R x = ∫ σ, w σ ∂cavityVectorEndpointSpinKernel ν β t ht.le z (p,x) := by
    rw [scheme_endpointMean_eq_openCellResponse hn s β t hβ ht z p x w i hi ⟨hz.1.le,hz.2.le⟩]
  have hd := hasDerivAt_affine_line R hDiff y (EuclideanSpace.single l 1) 0
  have hActual := hasDerivAt_scheme_restart_spin_event_coordinate_integral hn s β t hβ ht
    z p y i hi ⟨hz.1.le,hz.2⟩ l selected
  simp_rw [hVal] at hd
  have he := hd.unique hActual
  dsimp only [finiteSchemeCellCoordinate]
  simpa only [zero_smul, add_zero] using congrArg (fun d : ℝ => Real.sqrt ((1-t)*β^2) * d) he

def finiteSchemeRestartPredictableCoefficient {Ω : Type} {n k : ℕ} (s : RSBScheme k)
    (β t : ℝ) (disorder : Ω → Couplings n × ℝ) (selected : QuantitativePaper.Configuration n → Bool)
    (Y : Level → Ω → Field n) (z : Level) (ω : Ω) : Field n :=
  WithLp.toLp 2 fun l : Fin n =>
    ∑ i ∈ Finset.range (k+2), (Ioc (finiteSchemePredictableBoundary s i) (finiteSchemePredictableBoundary s (i+1))).indicator
      (fun r => finiteSchemeCellCoordinate s β t (disorder ω) i
        (fun σ => if selected σ then (1 : ℝ) else 0) l r (Y r ω)) z

theorem stronglyPredictable_finiteSchemeRestartPredictableCoefficient {Ω : Type}
    [m : MeasurableSpace Ω] {n k : ℕ} (F : Filtration Level m) (s : RSBScheme k)
    (β t : ℝ) (disorder : Ω → Couplings n × ℝ) (selected : QuantitativePaper.Configuration n → Bool)
    (hdisorder : Measurable[F ⊥] disorder) (Y : Level → Ω → Field n) (hY : StronglyAdapted F Y)
    (hc : ∀ ω, Continuous (fun z => Y z ω)) :
    IsStronglyPredictable F (finiteSchemeRestartPredictableCoefficient s β t disorder selected Y) := by
  let w : QuantitativePaper.Configuration n → ℝ := fun σ => if selected σ then 1 else 0
  have hcell (i : ℕ) (l : Fin n) :
      IsStronglyPredictable F (fun z ω => finiteSchemeCellCoordinate s β t (disorder ω) i w l z (Y z ω)) := by
    apply stronglyPredictable_level_of_continuous F
    · intro z
      obtain ⟨hG⟩ := boundedC3_vectorBackwardMean s β t w (i+1)
      let data := vectorRecursionJointResponseData s β t (k+1-i) hG
      have hpair : Measurable[F z] (fun ω => (disorder ω, Y z ω)) :=
        (hdisorder.mono (F.mono bot_le) le_rfl).prodMk (hY z).measurable
      have hg := ((data.continuous_response_first_parameter (s.m i)
        (((1-t)*β^2)*(s.q (i+1)-(z : ℝ)))).clm_apply
          (continuous_const (y := EuclideanSpace.single l 1))).const_mul (Real.sqrt ((1-t)*β^2))
      exact (hg.measurable.comp hpair).stronglyMeasurable
    · intro ω
      have hg := continuous_finiteSchemeCellCoordinate s β t (disorder ω) i w l
      have hpair : Continuous (fun z : Level => (z, Y z ω)) := continuous_id.prodMk (hc ω)
      have hcomp : Continuous ((fun u : Level × Field n =>
          finiteSchemeCellCoordinate s β t (disorder ω) i w l u.1 u.2) ∘
          (fun z : Level => (z, Y z ω))) := hg.comp hpair
      exact hcomp
  let : MeasurableSpace (Level × Ω) := F.predictable
  change StronglyMeasurable (Function.uncurry (finiteSchemeRestartPredictableCoefficient s β t disorder selected Y))
  apply Measurable.stronglyMeasurable
  unfold finiteSchemeRestartPredictableCoefficient
  apply (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
  apply measurable_pi_iff.mpr
  intro l
  exact (stronglyPredictable_sum_Ioc F (Finset.range (k+2))
    (finiteSchemePredictableBoundary s) (fun i => finiteSchemePredictableBoundary s (i+1))
    (fun i z ω => finiteSchemeCellCoordinate s β t (disorder ω) i w l z (Y z ω)) (fun i _ => hcell i l)).measurable

theorem finiteSchemeRestartPredictableCoefficient_eq_argCell {Ω : Type} {n k : ℕ}
    (hn : 0 < n) (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (disorder : Ω → Couplings n × ℝ) (selected : QuantitativePaper.Configuration n → Bool)
    (Y : Level → Ω → Field n) (i : ℕ) (hi : i ≤ k+1) (z : Level)
    (hz : (z : ℝ) ∈ Ioo (s.q i) (s.q (i+1))) (ω : Ω) (l : Fin n) :
    let ν := Paper.parisiSchemeMeasure s
    let v := fun σ : QuantitativePaper.Configuration n => Paper.spinSign (σ l)
    let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
    finiteSchemeRestartPredictableCoefficient s β t disorder selected Y z ω l =
      Real.sqrt ((1-t)*β^2) *
        (Paper.parisiCDF ν z * schemeEndpointSpinCovariance s β t ht.le z v w (disorder ω,Y z ω) +
          ∫ r in Ioi z, finiteSchemeRestartFreshCovariance s β t ht.le z (disorder ω) (Y z ω) v w r
            ∂(ν : Measure Paper.Overlap)) := by
  classical
  let w : QuantitativePaper.Configuration n → ℝ := fun σ => if selected σ then 1 else 0
  have hir : i < k+2 := by omega
  have hhere : z ∈ Ioc (finiteSchemePredictableBoundary s i) (finiteSchemePredictableBoundary s (i+1)) := by
    change (finiteSchemePredictableBoundary s i : ℝ) < (z : ℝ) ∧ (z : ℝ) ≤ (finiteSchemePredictableBoundary s (i+1) : ℝ)
    exact ⟨by simpa only [finiteSchemePredictableBoundary_val s (by omega : i ≤ k+2)] using hz.1,
      by simpa only [finiteSchemePredictableBoundary_val s hir] using hz.2.le⟩
  have hsum :
      (∑ j ∈ Finset.range (k+2), (Ioc (finiteSchemePredictableBoundary s j) (finiteSchemePredictableBoundary s (j+1))).indicator
        (fun r => finiteSchemeCellCoordinate s β t (disorder ω) j w l r (Y r ω)) z) =
          finiteSchemeCellCoordinate s β t (disorder ω) i w l z (Y z ω) := by
    rw [Finset.sum_eq_single i, indicator_of_mem hhere]
    · intro j hj hji
      rw [indicator_of_notMem (scheme_ioc_unique s hir (Finset.mem_range.mp hj) hhere hji)]
    · intro hj
      exact (hj (Finset.mem_range.mpr hir)).elim
  unfold finiteSchemeRestartPredictableCoefficient
  exact hsum.trans (finiteSchemeCellCoordinate_eq_strictCovariance hn s β t hβ ht (disorder ω) (Y z ω)
    i hi selected l z hz)

theorem finiteSchemeRestartPredictableCoefficient_ae_eq_freeScore {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] {n k : ℕ}
    (hn : 0 < n) (s : RSBScheme k) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (disorder : Ω → Couplings n × ℝ) (selected : QuantitativePaper.Configuration n → Bool)
    (Y : Level → Ω → Field n) (a b : Level) (floor : ℝ) (hf : floor ∈ Icc (0 : ℝ) 1)
    (hμ : Paper.parisiSchemeMeasure s ∈ scalarFloor floor) :
    let ν := Paper.parisiSchemeMeasure s
    let v (l : Fin n) (σ : QuantitativePaper.Configuration n) := Paper.spinSign (σ l) / Real.sqrt (n : ℝ)
    let w := fun σ : QuantitativePaper.Configuration n => if selected σ then (1 : ℝ) else 0
    ∀ᵐ u ∂(elapsedMeasure a b).prod P, ∀ l : Fin n,
      finiteSchemeRestartPredictableCoefficient s β t disorder selected Y u.1 u.2 l =
        Real.sqrt ((n : ℝ)*((1-t)*β^2)) *
          (Paper.parisiCDF ν u.1 * schemeEndpointSpinCovariance s β t ht.le u.1 (v l) w (disorder u.2,Y u.1 u.2) +
            ∫ r in Ioi u.1, finiteSchemeRestartFreshCovariance s β t ht.le
              u.1 (disorder u.2) (Y u.1 u.2) (v l) w r ∂parisiFreeMeasure ν floor) := by
  let := elapsedMeasure_nullSingletonClass a b
  let B := finiteSchemePredictableBoundary s '' (Iic (k+2) : Set ℕ)
  have hB : B.Finite := (Set.finite_Iic _).image _
  have hb : ∀ᵐ z ∂elapsedMeasure a b, z ∉ B := ae_iff.mpr (by simpa using hB.measure_zero (elapsedMeasure a b))
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae hb] with u hu
  intro l
  obtain ⟨i, hi, hz⟩ := exists_scheme_open_cell s u.1 hu
  exact (finiteSchemeRestartPredictableCoefficient_eq_argCell hn s β t hβ ht disorder selected Y i (by omega)
    u.1 hz u.2 l).trans (finiteSchemeRestart_mixedScore_scale hn s β t ht.le u.1 (disorder u.2) (Y u.1 u.2)
      (fun σ => Paper.spinSign (σ l)) (fun σ => if selected σ then 1 else 0) floor hf hμ)

end SKUpper
