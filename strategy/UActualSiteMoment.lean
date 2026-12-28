module
public import UActualBinding
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.Assemblies.III.ReservedPrivateForkPriceV6
import all SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
import all SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
  FiniteTerminalGenealogy SKUpper SKUpper.Marked
open scoped BigOperators

namespace SKSharp
noncomputable section

open private site_product_change sourceRestOverlap_site_change
  from SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
open private scalarRow_admissible from SKUpper.W.K_III_7_restored_packet_binding_V4_9f1c3e90e809.Main

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem actualPrivateForkScalarRow (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : PrivateForkGeometry.PrivateForkScalarRowOnV6 D :=
  ⟨scalarRow_admissible D clock mass,clock.2.2.2.2.1.monotone,
    clock.2.2.2.2.2.1,clock.2.2.2.2.2.2.1⟩

theorem actualSingleForkSiteMoment_cost
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    {H : HistoryTree 2} (X : ConnectedSummand H)
    (hμ₁ : extendedMean D (pairMeet X.history.original X.first) =
      expectedSelfOverlap D (pairMeet X.history.original X.first))
    (hμ₂ : extendedMean D (pairMeet X.history.original X.second) =
      expectedSelfOverlap D (pairMeet X.history.original X.second)) :
    |originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X false) -
      physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ 8 / (D.N : ℝ) := by
  let G := X.history.original
  let ζ := sourceFace 0 1
  let R := rawLaw (twoProbeRow D ζ) G.level G.tree
  let E := (Fin X.arity → SourceSpin D)
  let spin (y : Marked.RawSample ((D.N-1)+2) G.tree) : E :=
    fun i => spinAt (G.labels i) y.2
  have hSpin : Measurable spin := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  let P := R.map spin
  let _ : IsProbabilityMeasure R :=
    (Marked.normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hSpin.aemeasurable).2 inferInstance
  have raw (full : Bool) :
      originalTestValue D ζ G (appendRestMoment X full) =
        ∫ σ, appendRestMoment X full σ ∂P :=
    (integral_map hSpin.aemeasurable (measurable_of_finite _).aestronglyMeasurable).symm
  have hz : ζ = sourceAxis (fun _ => 0) 1 1 := by
    ext i
    fin_cases i <;> simp [ζ,sourceFace,sourceAxis,sourceParameter,projIcc,Fin.isValue]
  let read (σ : E) : Fin X.arity → Configuration D.N := sourcePhysicalSpin D 1 ∘ σ
  have hRead : Measurable read := measurable_of_finite read
  obtain ⟨hOverlap,hLaw,_⟩ := actualPhysicalSourceEndpoint D hN clock.1.1 clock X.arity G 1
  have hP : P.map read = physicalSpinsLaw D G := by
    rw [← hLaw]
    change (R.map spin).map read = _
    rw [Measure.map_map hRead hSpin]
    unfold R
    rw [hz]
    rfl
  let f (σ : Fin X.arity → Configuration D.N) :=
    physicalRawPair D G X.first σ * physicalRawPair D G X.second σ
  have hfull (σ : E) : appendRestMoment X true σ = f (read σ) := by
    simp only [f,read,appendRestMoment,restoredDefect,ite_true,physicalRawPair,pairMeet,
      Function.comp_apply,hOverlap,G]
  have hFull : ∫ σ, appendRestMoment X true σ ∂P =
      physicalSourceMoment D X 0 1 (fun _ => 1) := by
    simp_rw [hfull]
    rw [← integral_map hRead.aemeasurable (measurable_of_finite f).aestronglyMeasurable,hP,
      physicalSourceMoment_eq_spinIntegral]
    simp only [one_mul]
    rfl
  let term (full : Bool) (ab : Fin X.arity × Fin X.arity) (σ : E) :=
    restoredDefect D full (pairMeet G ab) (σ ab.1) (σ ab.2)
  have mean (ab : Fin X.arity × Fin X.arity) : |expectedSelfOverlap D (pairMeet G ab)| ≤ 1 := by
    have h := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D) (pairMeet G ab)
    change 0 ≤ expectedSelfOverlap D (pairMeet G ab) ∧ expectedSelfOverlap D (pairMeet G ab) ≤ 1 at h
    exact abs_le.mpr ⟨by linarith [h.1],h.2⟩
  have boundFull (ab : Fin X.arity × Fin X.arity) (σ : E) : |term true ab σ| ≤ 2 := by
    change |sourceFullOverlap D 1 (σ ab.1) (σ ab.2) - expectedSelfOverlap D (pairMeet G ab)| ≤ 2
    rw [hOverlap]
    exact (abs_sub _ _).trans ((add_le_add
      (abs_vectorOverlap_le_one D.positiveSize _ _) (mean ab)).trans_eq (by norm_num))
  have boundRest (ab : Fin X.arity × Fin X.arity) (σ : E)
      (hμ : extendedMean D (pairMeet G ab) = expectedSelfOverlap D (pairMeet G ab)) :
      |term false ab σ| ≤ 2 := by
    change |sourceRestOverlap D (σ ab.1) (σ ab.2) - extendedMean D (pairMeet G ab)| ≤ 2
    rw [hμ]
    have rest : |sourceRestOverlap D (σ ab.1) (σ ab.2)| ≤ 1 :=
      abs_vectorOverlap_le_one (by omega : 0 < D.N-1) _ _
    exact (abs_sub _ _).trans ((add_le_add rest (mean ab)).trans_eq (by norm_num))
  have diff (ab : Fin X.arity × Fin X.arity) (σ : E)
      (hμ : extendedMean D (pairMeet G ab) = expectedSelfOverlap D (pairMeet G ab)) :
      |term false ab σ - term true ab σ| ≤ 2 / (D.N : ℝ) := by
    simp only [term,restoredDefect,ite_true,Bool.false_eq_true,ite_false,sourceDefect,hμ,
      sub_sub_sub_cancel_right]
    exact sourceRestOverlap_site_change D hN _ _
  have prod (σ : E) : |appendRestMoment X false σ - appendRestMoment X true σ| ≤ 8 / (D.N : ℝ) := by
    change |term false X.first σ * term false X.second σ -
      term true X.first σ * term true X.second σ| ≤ _
    exact (site_product_change (boundRest X.first σ hμ₁) (boundFull X.second σ)
      (diff X.first σ hμ₁) (diff X.second σ hμ₂)).trans_eq (by ring)
  rw [raw false,← hFull,← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ σ, (8 / (D.N : ℝ) : ℝ) ∂P :=
      integral_mono Integrable.of_finite (integrable_const _) prod
    _ = _ := by simp

end
end SKSharp
