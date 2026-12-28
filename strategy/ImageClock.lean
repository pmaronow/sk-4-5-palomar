module
public import CellCost
public import SKUpper.Assemblies.II.VarianceMapBasic
public import SKUpper.W.K_S_VarianceMapBasic_extension_8302e257f5f6.Main

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup
namespace SKSharp
noncomputable section

variable (O : Trial) (p : Profile O.s)

def blend (O : Trial) := incidentVariance O / scalarSpeed O

def clock (t : ℝ) := t + blend O * (realMean O p t - t)

theorem speedBounds (hn : 2 ≤ O.N) :
    scalarSpeed O ∈ Icc (O.β^2/2) (O.β^2) := by
  have hN : (2:ℝ) ≤ O.N := by exact_mod_cast hn
  have hN' : (0:ℝ) < O.N := by linarith
  have he : scalarSpeed O = O.β^2 - O.β^2*(1-O.ρ)/O.N := by
    unfold scalarSpeed incidentVariance oldTime fieldSpeed
    field_simp
    ring
  rw [he]
  have hl := O.timeRange.1
  have hu := O.timeRange.2
  constructor
  · apply le_sub_comm.mpr
    rw [div_le_iff₀ hN']
    linarith only [mul_nonneg (sq_nonneg O.β) hl,
      mul_le_mul_of_nonneg_left hN (sq_nonneg O.β)]
  · exact sub_le_self _ (div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) hN'.le)

theorem blendRange (hρ : 0 < O.ρ) : blend O ∈ Ico (0:ℝ) 1 := by
  have hN : (1:ℝ) ≤ O.N := by exact_mod_cast O.positiveSize
  have hb := O.positiveBeta
  have hc : 0 < fieldSpeed O.β O.ρ := by unfold fieldSpeed; positivity
  have ha : 0 ≤ incidentVariance O := by
    have h1 : 0 ≤ oldTime O := sub_nonneg.mpr O.timeRange.2
    unfold incidentVariance
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hN)) (by linarith)
  have hd : 0 < scalarSpeed O := add_pos_of_pos_of_nonneg hc ha
  exact ⟨div_nonneg ha hd.le,(div_lt_one hd).mpr (lt_add_of_pos_left _ hc)⟩

theorem clockCont : Continuous (clock O p) := by
  have h : Continuous (realMean O p) :=
    continuous_vectorMeanOverlapReal p.val O.β (oldTime O) O.s (oldTimeBound O)
  exact continuous_id'.add ((h.sub continuous_id').const_mul _)

theorem realMeanMono (hρ : 0 < O.ρ) : Monotone (realMean O p) := by
  have h : Monotone (expectedSelfOverlap (atProfile O p)) :=
    vectorMeanOverlap_monotone p.val O.β (oldTime O) O.s O.positiveBeta.ne'
      (by unfold oldTime; linarith)
  intro x y hxy
  apply h
  change max (0:ℝ) (min 1 x) ≤ max (0:ℝ) (min 1 y)
  exact max_le_max le_rfl (min_le_min le_rfl hxy)

theorem clockMono (hρ : 0 < O.ρ) : StrictMono (clock O p) := by
  obtain ⟨ha,hb⟩ := blendRange O hρ
  intro x y hxy
  unfold clock
  linarith only [mul_pos (sub_pos.mpr hb) (sub_pos.mpr hxy),
    mul_le_mul_of_nonneg_left (realMeanMono O p hρ hxy.le) ha]

theorem clockZero : clock O p 0 = 0 := by
  have h : realMean O p 0 = 0 := by
    unfold realMean
    rw [projIcc_left]
    exact vectorMeanOverlap_zero p.val O.β (oldTime O) O.s (oldTimeBound O)
  simp [clock,h]

private theorem nativeClock (h : VarianceMapDomain (atProfile O p)) :
    Measurable (varianceMap (atProfile O p)) ∧
    ∀ᵐ z ∂(p.val : Measure Level), (varianceMap (atProfile O p) z : ℝ) = clock O p z := by
  let D := atProfile O p
  obtain ⟨hs,he,hm⟩ := varianceMapBasic_of_deps
    W.K_S_VarianceMapBasic_extension_8302e257f5f6.main D h
  refine ⟨hm,?_⟩
  have ht := O.floorRange
  rw [← root_add_parisiFreeMeasure p.val O.s ⟨ht.1.le,by linarith [ht.2]⟩ p.property,
      ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    apply (ae_dirac_iff (measurableSet_eq_fun (measurable_subtype_coe.comp hm)
      ((clockCont O p).measurable.comp measurable_subtype_coe))).mpr
    change (varianceMap D 0 : ℝ) = clock O p 0
    rw [clockZero,he]
    simp [extendedMean, clockAnchors, anchorMean]
  · have hu : ∀ᵐ z ∂freeMeasure D, z ∈ freeSupport D :=
      Measure.support_mem_ae
    filter_upwards [hu] with z hz
    change (varianceMap D z : ℝ) = _
    rw [he,hs z hz]
    have hv : realMean O p z = expectedSelfOverlap D z := by
      unfold realMean
      rw [projIcc_of_mem _ z.property]
    rw [clock,hv,blend]
    have hρ : 0 < O.ρ := h.1
    have hb := O.positiveBeta
    have hN := O.positiveSize
    have hn : (1:ℝ) ≤ O.N := by exact_mod_cast hN
    have hh : 0 ≤ oldTime O := sub_nonneg.mpr O.timeRange.2
    have ha : 0 ≤ incidentVariance O := by
      unfold incidentVariance
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn)) (by positivity)
    have hd : 0 < scalarSpeed O := add_pos_of_pos_of_nonneg (by unfold fieldSpeed; positivity) ha
    change (fieldSpeed O.β O.ρ * (z:ℝ) + incidentVariance O * expectedSelfOverlap D z) /
      scalarSpeed O = _
    field_simp
    unfold scalarSpeed
    ring

private theorem lawAt (h : VarianceMapDomain (atProfile O p)) (x : ℝ) :
    Paper.parisiCDF (imageProfile (atProfile O p)) x =
      ((p.val : Measure Level).map (fun z : Level => clock O p z)).real (Iic x) := by
  obtain ⟨hm,he⟩ := nativeClock O p h
  change (((p.val : Measure Level).map (varianceMap (atProfile O p)))
    {z : Level | (z:ℝ) ≤ x}).toReal = _
  rw [Measure.map_apply hm (show MeasurableSet {z : Level | (z:ℝ) ≤ x} from
    measurable_subtype_coe measurableSet_Iic),measureReal_def,
    Measure.map_apply (show Measurable (fun z : Level => clock O p z) from
      (clockCont O p).measurable.comp measurable_subtype_coe) measurableSet_Iic]
  congr 1
  apply measure_congr
  filter_upwards [he] with z hz
  change ((varianceMap (atProfile O p) z : ℝ) ≤ x) = (clock O p z ≤ x)
  rw [hz]

theorem clockCDF (h : VarianceMapDomain (atProfile O p)) (y : ℝ) :
    Paper.parisiCDF (imageProfile (atProfile O p)) (clock O p y) = Paper.parisiCDF p.val y := by
  rw [lawAt O p h,measureReal_def,
    Measure.map_apply (show Measurable (fun z : Level => clock O p z) from
      (clockCont O p).measurable.comp measurable_subtype_coe) measurableSet_Iic]
  have he : (fun z : Level => clock O p z) ⁻¹' Iic (clock O p y) = {z : Level | (z:ℝ) ≤ y} := by
    ext z
    exact (clockMono O p h.1).le_iff_le
  rw [he]
  rfl

theorem clockContinuousCDF (h : VarianceMapDomain (atProfile O p))
    (ha : ∀ z : Level, z ≠ 0 → (p.val : Measure Level) {z} = 0) :
    ContinuousOn (Paper.parisiCDF (imageProfile (atProfile O p))) (Icc (0:ℝ) 1) := by
  let φ : Level → ℝ := fun z => clock O p z
  let ν := (p.val : Measure Level).map φ
  have hm : Measurable φ := (clockCont O p).measurable.comp measurable_subtype_coe
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let F := ProbabilityTheory.cdf ν
  have hF : Paper.parisiCDF (imageProfile (atProfile O p)) = ⇑F :=
    funext fun x => (lawAt O p h x).trans (ProbabilityTheory.cdf_eq_real ν x).symm
  rw [hF]
  intro x hx
  rcases hx.1.eq_or_lt with he|hp
  · subst x
    exact (F.right_continuous 0).mono (fun _ hy => hy.1)
  have ha' : ν {x} = 0 := by
    rw [show ν = _ from (rfl : ν = (p.val : Measure Level).map φ),
      Measure.map_apply hm (measurableSet_singleton x)]
    have hs : (φ ⁻¹' {x}).Subsingleton := by
      intro y hy z hz
      exact Subtype.ext ((clockMono O p h.1).injective ((show φ y = x from hy).trans
        (show φ z = x from hz).symm))
    rcases hs.eq_empty_or_singleton with he|⟨z,hz⟩
    · simp [he]
    rw [hz]
    apply ha
    rintro rfl
    have hu : φ 0 = x := show (0:Level) ∈ φ ⁻¹' ({x} : Set ℝ) by simp [hz]
    exact hp.ne ((clockZero O p).symm.trans hu)
  have hj := F.measure_singleton x
  rw [show F.measure = ν from ProbabilityTheory.measure_cdf _,ha'] at hj
  have hl : Function.leftLim F x = F x := le_antisymm (F.mono.leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hj.symm))
  exact (continuousAt_iff_continuous_left'_right'.mpr
    ⟨(F.mono.continuousWithinAt_Iio_iff_leftLim_eq).mpr hl,
      (F.right_continuous x).mono Ioi_subset_Ici_self⟩).continuousWithinAt

open Grid Filter QuantitativePaper OverlapPaper

theorem pointError (hρ : 0 < O.ρ) (z : Level) :
    (expectedSelfOverlap (atProfile O p) z - z)^2 ≤ localMoment (atProfile O p) z := by
  have hz : Tendsto (fun j => (node j z : ℝ)) atTop (nhds (z:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      ((Paper.tendsto_parisiGridRound z).comp tendsto_vectorDyadicIndex)
  refine le_of_tendsto_of_tendsto (((meanLimit O p.val hρ z).sub hz).pow 2)
    (secondLimit O p.val hρ z) (.of_forall fun j => ?_)
  dsimp only
  rw [← mean_eq O p.val hρ j z,← second_eq O p.val hρ j z]
  let μ := law O p.val j z
  have : IsProbabilityMeasure μ := prob O p.val j z
  let f := fun s : SpinPair O.N => overlap O.N s.1 s.2
  let t := (node j z:ℝ)
  let m := (∫ s, f s ∂μ) - t
  have hh : (∫ s, 2*m*f s-(2*m*t+m^2) ∂μ) ≤ ∫ s, (f s - t)^2 ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite fun s => by
      linarith only [sq_nonneg (f s-t-m)]
  rw [integral_sub Integrable.of_finite (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  change m^2 ≤ ∫ s, (f s-t)^2 ∂μ
  unfold m at hh ⊢
  linarith

end
end SKSharp
