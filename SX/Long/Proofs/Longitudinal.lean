module
public import SX.Long.Statements.Pin

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper

noncomputable section

private theorem measurable_selfOverlap_pair (D : Trial) :
    Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2) := by
  have hY : Measurable (fun z : Level × Sample D => selfOverlap D z.1 z.2 - (z.1 : ℝ)) :=
    QuantitativeFollowup.measurable_uncurry_vectorCenteredSelfOverlap D.profile.val D.β
      (oldTime D) (oldTimeBound D)
  have hq : Measurable (fun z : Level × Sample D => (z.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have h := hY.add hq
  change Measurable (fun z : Level × Sample D => (selfOverlap D z.1 z.2 - (z.1 : ℝ)) + z.1) at h
  simpa only [sub_add_cancel] using h

private theorem measurable_longitudinal_free (D : Trial) : Measurable (longitudinal D) := by
  let : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)
  have hX : Measurable (fun z : Level × Sample D => spinScore D z.1 z.2) :=
    QuantitativePaper.measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β
      (oldTime D) (oldTimeBound D)
  exact (((hX.sub ((measurable_selfOverlap_pair D).div_const 2)).pow_const 2).stronglyMeasurable.integral_prod_right'
    (ν := physicalLaw D)).measurable

private theorem freeMeasure_finite' (D : Trial) : IsFiniteMeasure (freeMeasure D) := by
  unfold freeMeasure
  exact QuantitativeFollowup.parisiFreeMeasure_finite _ _

public theorem Longitudinal : SKSharp.Long.LongitudinalStatement := by
  intro D i t hB χ hL
  have hFin := freeMeasure_finite' D
  have hnn : ∀ q, 0 ≤ longitudinal D q := fun q => SKSharp.Thermal.native_longitudinal_nonneg D q
  have hle : ∀ q, longitudinal D q ≤ 4 := fun q => SKSharp.Thermal.native_longitudinal_le_four D q
  have hm : Measurable (longitudinal D) := measurable_longitudinal_free D

  have hIall : ∀ S : Set Level, Integrable (longitudinal D) ((freeMeasure D).restrict S) :=
    fun S => Integrable.of_bound hm.aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (hnn q)]
        exact hle q)

  have key : ∀ ν : Measure Level, ν ≤ (freeMeasure D).restrict (cdfBand D i) →
      Integrable (longitudinal D) ν ∧
        ∫ q, longitudinal D q ∂ν ≤ t^2/(SKSharp.Long.mass D * bandValue D.s i) := by
    intro ν hν
    have hsub : cdfBand D i ⊆ {q : Level | bandValue D.s i ≤ cdf D q} :=
      fun q hq => hq.2.1
    have hle' : (freeMeasure D).restrict (cdfBand D i) ≤
        (freeMeasure D).restrict {q : Level | bandValue D.s i ≤ cdf D q} :=
      Measure.restrict_mono hsub le_rfl
    refine ⟨(hIall _).mono_measure (hν.trans hle'), ?_⟩
    calc ∫ q, longitudinal D q ∂ν
        ≤ ∫ q, longitudinal D q ∂((freeMeasure D).restrict (cdfBand D i)) :=
          integral_mono_measure hν (Filter.Eventually.of_forall hnn) (hIall _)
      _ ≤ ∫ q, longitudinal D q ∂((freeMeasure D).restrict {q : Level | bandValue D.s i ≤ cdf D q}) :=
          integral_mono_measure hle' (Filter.Eventually.of_forall hnn) (hIall _)
      _ ≤ t^2/(SKSharp.Long.mass D * bandValue D.s i) := hB.thermal
  have hfst : Integrable (fun z : LongList => longitudinal D z.1) χ :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (key _ hL.fst).1
  have hsnd : Integrable (fun z : LongList => longitudinal D z.2) χ :=
    (integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (key _ hL.snd).1
  have eFst : ∫ z, longitudinal D z.1 ∂χ = ∫ q, longitudinal D q ∂(χ.map Prod.fst) := by
    rw [integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable]
  have eSnd : ∫ z, longitudinal D z.2 ∂χ = ∫ q, longitudinal D q ∂(χ.map Prod.snd) := by
    rw [integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable]
  have h2 : 2 * t^2/(SKSharp.Long.mass D * bandValue D.s i) =
      t^2/(SKSharp.Long.mass D * bandValue D.s i) + t^2/(SKSharp.Long.mass D * bandValue D.s i) := by
    ring
  show Integrable (fun z : LongList => longitudinal D z.1 + longitudinal D z.2) χ ∧
    ∫ z, (longitudinal D z.1 + longitudinal D z.2) ∂χ ≤
      2*t^2/(SKSharp.Long.mass D * bandValue D.s i)
  refine ⟨hfst.add hsnd, ?_⟩
  rw [integral_add hfst hsnd, eFst, eSnd, h2]
  linarith [(key _ hL.fst).2, (key _ hL.snd).2]

end

end SKSharp.Long.Proofs
