module
public import UActualScalarEndpoint
public import SKUpper.Assemblies.III.RouteTaylorZeroScalarContact
import all SKUpper.Assemblies.III.RouteTaylorZeroScalarLaw
import all SKUpper.W.K_III_2_3_scalar_b8f4401cb671.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup SKUpper
open FiniteTerminalGenealogy SKUpper.Route
open scoped ENNReal NNReal

namespace SKSharp
noncomputable section

open private clock_of_geometry scalarRow scalarRow_admissible freshEdge_scalar_map
  from SKUpper.W.K_III_2_3_scalar_b8f4401cb671.Main
open private probe_bond probe_clock imageProfile_eq_clock scalar_retimed_edge measurable_probeRecords
  probe_continuation probe_scalar_rowGibbs probeRecords_spin scalar_root_map
  from SKUpper.Assemblies.III.RouteTaylorZeroScalarLaw

theorem actualZeroProbeRecord_law {D : Trial}
    (clock : VarianceClockGeometry D)
    {k : ℕ} (G : OriginalTree k) (color : Fin 2) :
    (rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree).map
      (Prod.map (fun _ => (0 : Couplings 1)) (probeRecords (probeSite D color) G.tree)) =
      rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree := by
  have continuousPotential := Marked.rowPotentialJointContinuity
  let R := twoProbeRow D (sourceFace 0 0)
  let i := probeSite D color
  let A := responseScalarRow D
  let S := scalarRow R i
  have hR : AdmissibleRow R :=
    (rows_of_clockGeometry D clock).1 _
  obtain ⟨hspeed, τ, hτ, hclock⟩ := clock_of_geometry D clock
  have hS : AdmissibleRow S := scalarRow_admissible hR i
  have hA : AdmissibleRow A := by
    refine ⟨hR.1, ?_, fun _ => le_rfl, fun j => ⟨?_, ?_, ?_⟩⟩
    · change imageProfile D ∈ scalarFloor D.s
      rw [imageProfile_eq_clock D τ hτ]
      exact HexagonPaper.scalarClockMeasure_floor τ D.profile.val D.s D.profile.property
    · simp [A, responseScalarRow]
    · exact fun p q hpq => mul_le_mul_of_nonneg_left hpq hspeed.le
    · exact ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp (LipschitzWith.subtype_val _)⟩
  have hSc (j : Fin 1) (q : Level) : S.clock j q = scalarSpeed D * (τ q : ℝ) :=
    (probe_clock D color q).trans (hclock q)
  have hk := Marked.normalizedRowLawsV3.1
  let q := G.level
  let r := τ ∘ G.level
  have hq := G.schedule.1
  have hr : Antitone r := τ.monotone.comp_antitone hq
  have hr₀ : r 0 = 1 := by simp only [r, Function.comp_apply, G.schedule.2.1,
    HexagonPaper.scalarClock_one]
  have hRq : Marked.RecordKernelsOn R q :=
    Marked.recordKernelsOn_of_rowKernel R q hk hR G.schedule.2.1 hq
  have hAr : Marked.RecordKernelsOn A r :=
    Marked.recordKernelsOn_of_rowKernel A r hk hA hr₀ hr
  have hκ (g : Couplings ((D.N - 1) + 2)) :
      (treeContinuation R g q G.tree 0).map (probeRecords i G.tree) =
        treeContinuation A 0 r G.tree 0 := by
    apply probe_continuation R A q r hq i hRq hAr (fun d => hSc 0 (q d))
    · exact fun g x => probe_scalar_rowGibbs R A i g (probe_bond D color g) x
    · intro g x d hd
      exact (freshEdge_scalar_map continuousPotential hk R hR i g (probe_bond D color g)
        (q (d + 1)) (q d) hd x).trans
        (scalar_retimed_edge D S hS hA τ hτ hspeed rfl rfl hSc continuousPotential _ _ _)
  let F := fun g => treeContinuation R g q G.tree 0
  let B := fun v => treeContinuation A v r G.tree 0
  have hF : Measurable F := (hRq G.tree).1.comp (measurable_id.prodMk measurable_const)
  have hB : Measurable B := (hAr G.tree).1.comp (measurable_id.prodMk measurable_const)
  rw [← funext hτ]
  change (rawLaw R q G.tree).map (Prod.map (fun _ => 0) (probeRecords i G.tree)) = rawLaw A r G.tree
  rw [rawLaw, rawLaw, map_bind_record _ F B _ _ measurable_const (measurable_probeRecords i G.tree)
    hF hB (fun _ => (hRq G.tree).2 _ _) (fun _ => (hAr G.tree).2 _ _) hκ,
    scalar_root_map R A (hk _ R hR).1 (hk _ A hA).1]

theorem actualZeroProbeTerminal_law {D : Trial}
    (clock : VarianceClockGeometry D)
    {k : ℕ} (G : OriginalTree k) (color : Fin 2) :
    (rawLaw (twoProbeRow D (sourceFace 0 0)) G.level G.tree).map (fun z j =>
      spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (S := SourceSpin D)
        (G.labels j) z.2 (probeSite D color)) =
    (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree).map (fun z j =>
      spinAt (E := VectorBrownianSample 1) (S := Configuration 1) (G.labels j) z.2 0) := by
  let f := Prod.map (fun _ : Couplings ((D.N - 1) + 2) => (0 : Couplings 1))
    (probeRecords (probeSite D color) G.tree)
  have hf : Measurable f := measurable_const.prodMap (measurable_probeRecords _ G.tree)
  let read := fun (z : Couplings 1 × Records (VectorBrownianSample 1) (Configuration 1) G.tree)
    (j : Fin k) => spinAt (E := VectorBrownianSample 1) (G.labels j) z.2 0
  have hread : Measurable read := Measurable.of_eval fun j => (measurable_pi_apply (0 : Fin 1)).comp
    ((measurable_observationLeafSpin G.tree (G.labels j)).comp measurable_snd)
  rw [← actualZeroProbeRecord_law clock G color,
    Measure.map_map hread hf]
  congr 1
  funext z j
  exact (probeRecords_spin (probeSite D color) G.tree (G.labels j) z.2).symm

theorem actualZeroProbePairBlock_eq_response {D : Trial}
    (clock : VarianceClockGeometry D)
    {k : ℕ} (G : OriginalTree k) (color : Fin 2)
    (pair : Fin 3 → Fin k × Fin k) (B : Finset (Fin 3)) :
    zeroProbePairBlock D G color pair B = responseProbePairBlock D G pair B := by
  let R := twoProbeRow D (sourceFace 0 0)
  let A := responseScalarRow D
  let source := rawLaw R G.level G.tree
  let response := rawLaw A (varianceMap D ∘ G.level) G.tree
  let readSource := fun (z : Couplings ((D.N - 1) + 2) ×
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree) (j : Fin k) =>
    spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels j) z.2 (probeSite D color)
  let readResponse := fun (z : Couplings 1 ×
      Records (VectorBrownianSample 1) (Configuration 1) G.tree) (j : Fin k) =>
    spinAt (E := VectorBrownianSample 1) (G.labels j) z.2 0
  have hSource : Measurable readSource := Measurable.of_eval fun j =>
    (measurable_pi_apply (probeSite D color)).comp
      ((measurable_observationLeafSpin G.tree (G.labels j)).comp measurable_snd)
  have hResponse : Measurable readResponse := Measurable.of_eval fun j =>
    (measurable_pi_apply (0 : Fin 1)).comp
      ((measurable_observationLeafSpin G.tree (G.labels j)).comp measurable_snd)
  have htest : Measurable (probePairTest pair B) := measurable_of_finite _
  change (∫ z, probePairTest pair B (readSource z) ∂source) =
    ∫ z, probePairTest pair B (readResponse z) ∂response
  rw [← integral_map hSource.aemeasurable htest.aestronglyMeasurable,
    ← integral_map hResponse.aemeasurable htest.aestronglyMeasurable,
    show source.map readSource = response.map readResponse from
      actualZeroProbeTerminal_law clock G color]

theorem actualZeroProbeCumulant_eq_scalar {D : Trial}
    (clock : VarianceClockGeometry D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (color : Fin 2) (left right : Fin k) :
    zeroProbeCumulant D X color left right = scalarSourceCumulant D X left right := by
  have block (B : Finset (Fin 3)) :
      zeroProbePairBlock D X.history.original color (X.pair left right) B =
        scalarPairMoment D X left right B :=
    actualZeroProbePairBlock_eq_response clock _ _ _ _
  simp only [zeroProbeCumulant, block, scalarSourceCumulant]

end
end SKSharp
