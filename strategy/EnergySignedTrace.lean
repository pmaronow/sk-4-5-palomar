module
public import EnergySignedSpread
public import LowerWindowMean

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Interval NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 920000
set_option backward.isDefEq.respectTransparency false

theorem spreadVolume_finite (q : ℝ) {R : ℝ} (hR : 0 < R) : IsFiniteMeasure (spreadVolume q R) := by
  constructor
  rw [spreadVolume, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : IntervalIntegrable (spreadDensity q R) volume (q-R) q :=
    (spreadDensity_continuous q R).intervalIntegrable _ _
  have hq := sub_le_self q hR.le
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.1) (.of_forall (spreadDensity_nonneg q hR.le)),
    ← intervalIntegral.integral_of_le hq, spreadDensity_integral q hR]
  exact ENNReal.ofReal_lt_top

theorem signed_trace_le_of_spread {β : ℝ} (J : Core β) (D : Trial) (_hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {R K : ℝ} (hR : 0 < R) (hlo : 0 ≤ J.q-R) (hK : 0 ≤ K)
    (h₀ : 0 ≤ J.topMass)
    (hMass :
      let μ := (freeMeasure D).map (Subtype.val : Level → ℝ)
      let τ := ENNReal.ofReal J.topMass • spreadVolume J.q R
      τ ≤ μ ∧ μ ≤ ENNReal.ofReal K • volume.restrict (Ioc 0 1)+τ) :
    (∫ q, meanHessianSquare D q ∂freeMeasure D) ≤
      (K+31*J.topMass+defect D/R^2)/clockMass D.N D.β D.ρ := by
  let μ := (freeMeasure D).map (Subtype.val : Level → ℝ)
  let τ := ENNReal.ofReal J.topMass • spreadVolume J.q R
  let η := ENNReal.ofReal K • volume.restrict (Ioc (0:ℝ) 1)
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (spreadVolume J.q R) := spreadVolume_finite J.q hR
  let _ : IsFiniteMeasure τ := by
    constructor
    unfold τ
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  let _ : IsFiniteMeasure η := by
    constructor
    unfold η
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let p := projIcc (0:ℝ) 1 zero_le_one
  let g := vectorMeanOverlapPrimitive (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let f := fun x : ℝ => overlapSlope D (p x)
  let A := fun x : Level => (expectedSelfOverlap D x-(x:ℝ))^2
  let a := fun x : ℝ => A (p x)
  have hOld : oldTime D < 1 := sub_lt_self 1 ht
  have hg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : g x = expectedSelfOverlap D (p x) :=
    vectorMeanOverlapPrimitive_eq D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' hOld hx
  have hder (x : ℝ) : HasDerivAt g (f x) x :=
    hasDerivAt_vectorMeanOverlapPrimitive D.profile.val D.β (oldTime D) D.s (oldTimeBound D) x
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hFcont : Continuous (overlapSlope D) := continuous_vectorMeanOverlapDerivative _ _ _ _ _
  have hfcont : Continuous f := hFcont.comp continuous_projIcc
  have hF₀ (x : ℝ) : 0 ≤ f x := by
    unfold f
    rw [overlapSlope_eq]
    exact mul_nonneg (clockMass_pos D ht).le (meanHessianSquare_nonneg D _)
  obtain ⟨C,hC⟩ := (isCompact_range hFcont).bddAbove
  have hi {Q : Measure ℝ} [IsFiniteMeasure Q] : Integrable f Q :=
    Integrable.of_bound hfcont.aestronglyMeasurable C (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hF₀ x)]
      exact hC (mem_range_self (p x)))
  have hAcont : Continuous A := ((continuous_vectorMeanOverlap _ _ _ _ _).sub continuous_subtype_val).pow 2
  have haCont : Continuous a := hAcont.comp continuous_projIcc
  have hA₀ (x : ℝ) : 0 ≤ a x := sq_nonneg _
  obtain ⟨C',hC'⟩ := (isCompact_range hAcont).bddAbove
  have hai {Q : Measure ℝ} [IsFiniteMeasure Q] : Integrable a Q :=
    Integrable.of_bound haCont.aestronglyMeasurable C' (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hA₀ x)]
      exact hC' (mem_range_self (p x)))
  have hMapF : (∫ x, f x ∂μ) = ∫ q, overlapSlope D q ∂freeMeasure D := by
    rw [integral_map measurable_subtype_coe.aemeasurable hfcont.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun q : Level => by change overlapSlope D (p (q:ℝ)) = overlapSlope D q; unfold p; rw [projIcc_val])
  have hMapA : (∫ x, a x ∂μ) = ∫ q, A q ∂freeMeasure D := by
    rw [integral_map measurable_subtype_coe.aemeasurable haCont.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun q : Level => by change A (p (q:ℝ)) = A q; unfold p; rw [projIcc_val])
  have hFunder : (∫ x, f x ∂μ) ≤ (∫ x, f x ∂η)+(∫ x, f x ∂τ) := by
    exact (integral_mono_measure hMass.2 (.of_forall hF₀) (hi.add_measure hi)).trans_eq (integral_add_measure hi hi)
  have hAunder : (∫ x, a x ∂τ) ≤ defect D := by
    refine (integral_mono_measure hMass.1 (.of_forall hA₀) (hai (Q:=μ))).trans ?_
    · rw [hMapA]
      exact Path.meanMismatch_le_defect D ht
  have hBase : (∫ x, f x ∂η) ≤ K := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
      (fun x _ => hder x) (hfcont.intervalIntegrable 0 1)
    have hB : g 1-g 0 ≤ 1 := by
      rw [hg 1 ⟨zero_le_one,le_rfl⟩,hg 0 ⟨le_rfl,zero_le_one⟩]
      exact (sub_le_self _ (expectedSelfOverlap_bounds_of_deps D (p 0)).1).trans
        (expectedSelfOverlap_bounds_of_deps D (p 1)).2
    unfold η
    rw [integral_smul_measure,ENNReal.toReal_ofReal hK,smul_eq_mul,← intervalIntegral.integral_of_le zero_le_one,h]
    exact (mul_le_mul_of_nonneg_left hB hK).trans_eq (mul_one _)
  have hTop : (∫ x, f x ∂τ) ≤ 31*J.topMass+defect D/R^2 := by
    have h := spreadTrace_le (q:=J.q) hR hgcont.continuousOn hfcont.continuousOn (fun x _ => hder x)
    have he : (∫ x in (J.q-R)..J.q, spreadDensity J.q R x*((g x-x)/R)^2) =
        (∫ x, a x ∂spreadVolume J.q R)/R^2 := by
      rw [integral_spreadVolume J.q hR,← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (sub_le_self _ hR.le)] at hx
      have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hlo.trans hx.1,hx.2.trans J.top.2.le⟩
      rw [hg x hx']
      have hpx : (p x:ℝ) = x := congrArg Subtype.val (projIcc_of_mem zero_le_one hx')
      unfold a A
      rw [hpx,div_pow]
      ring
    have hs : (∫ x, a x ∂τ) = J.topMass*(∫ x, a x ∂spreadVolume J.q R) := by
      unfold τ
      rw [integral_smul_measure,ENNReal.toReal_ofReal h₀,smul_eq_mul]
    unfold τ
    rw [integral_smul_measure,ENNReal.toReal_ofReal h₀,smul_eq_mul,integral_spreadVolume J.q hR]
    rw [he] at h
    calc
      _ ≤ J.topMass*(31+(∫ x, a x ∂spreadVolume J.q R)/R^2) := mul_le_mul_of_nonneg_left h h₀
      _ = 31*J.topMass+(∫ x, a x ∂τ)/R^2 := by rw [hs]; ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hAunder (sq_nonneg _))
  have hAll := hFunder.trans (add_le_add hBase hTop)
  rw [hMapF] at hAll
  simp_rw [overlapSlope_eq,integral_const_mul] at hAll
  apply (le_div_iff₀ (clockMass_pos D ht)).mpr
  linarith only [hAll,mul_comm (clockMass D.N D.β D.ρ) (∫ q, meanHessianSquare D q ∂freeMeasure D)]

theorem signed_integrated_trace {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D : Trial} {n : ℕ} {l : Fin n → ℝ} {B M L δ R : ℝ}
      (_d : Design D J l B M L δ R) {v : Fin n → Bool},
      Formula D.profile (J.spreadCDF D.s R) l L δ v → 2 ≤ D.N → 0 < D.ρ →
      ∀ {A : ℝ}, defect D ≤ A*R^2 →
      (∫ q, meanHessianSquare D q ∂freeMeasure D) ≤
        (K+A)/clockMass D.N D.β D.ρ := by
  obtain ⟨K,hK,hSpread⟩ := signed_spread_measure_bounds hβ J
  refine ⟨K+31*J.topMass,by positivity [J.nonnegative (zero_lt_one.trans hβ)],?_⟩
  intro D n l B M L δ R d v hf hN ht A hDef
  have h := signed_trace_le_of_spread J D hN ht d.spread (J.start.le.trans (J.width.le.trans d.top))
    hK.le (J.nonnegative d.hot) (hSpread d hf)
  refine h.trans (div_le_div_of_nonneg_right ?_ (clockMass_pos D ht).le)
  exact add_le_add le_rfl ((div_le_iff₀ (sq_pos_of_pos d.spread)).mpr hDef)

end
end SKSharp.Energy
