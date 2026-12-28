module
public import UActualIncidentPrice
public import SKUpper.Route.Marked.SupportingClockTransport
import all SKUpper.Route.Marked.ClockFlatRecordTransport
import all SKUpper.Route.Marked.ClockContractedNativeAtom
import all SKUpper.Route.Marked.ClockNativeRecordScore
import all SKUpper.Route.Marked.ClockContractedAtom
import all SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory SKUpper FourPapersCommon QuantitativePaper
  FiniteTerminalGenealogy FiniteCascadeGenealogy SKUpper.Marked SKUpper.Marked.FiveScore
  SKUpper.Marked.ClockRetained SKUpper.Marked.IncidentSpatial SKUpper.Route.MarkedHeat SpinGlass.AT
open scoped Classical Topology BigOperators

namespace SKSharp
noncomputable section

open private clockReference_scaling from SKUpper.Route.Marked.ClockFlatRecordTransport
open private clockRecordCofactor_congr from SKUpper.Route.Marked.ClockNativeRecordScore
open private measurable_terminalSamplesV4 from SKUpper.MarkedAdapters.FiniteGaussianNumeratorContinuityV4
open private clockRow_at_base from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private row_at_entered_parameter from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem actualSupportingClockTransport (D : Trial) (clock : VarianceClockGeometry D) :
    SupportingClockContactTransportOn D := by
  intro k H hk η color σ j
  have hR := admissible_rounded _
    ((rows_of_clockGeometry D clock).1 η) (sourceMesh H.original) j
  exact clockSupportingIntegral_eq_originalRows D H hk (twoProbeRow D η) j hR color σ
    (clockObservedContactScore_eq_originalPhysical D H (twoProbeRow D η) rfl rfl j hR color
      (incidentVariance D))

private theorem actualClockAtomTrace_eq_contracted (D : Trial) (clock : VarianceClockGeometry D) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    (hTop : G.level 1 = 1) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    finiteClockAtomTrace D H G ζ color σ j x = finiteContractedClockAtom D H G ζ color σ j x := by
  classical
  let M := sourceMesh H.original
  let R := M.row (compensatingOnlyRow D ζ color 1) j
  let a := fun p => Paper.parisiCDF R.μ (G.level (p+1))
  let A := fun p => rowGaussianInput R (G.level (p+1)) (G.level p)
  let Q := fun p => incidentVariance D * extendedMean D (G.level p)
  let i := probeSite D color
  let F := finiteClockSiteFeature i
  have hr : AdmissibleRow R := admissible_rounded _
    (actualPartialRows_admissible .clock D clock ζ color 1) M j
  have ha (p : ℕ) : 0 < a p := hr.1.1.trans_le
    (scalarFloor_cdf_lower hr.2.1 (G.level (p+1)).property.1)
  have h₀ : a 0 = 1 := by
    dsimp only [a,Nat.zero_add]
    rw [hTop]
    exact Paper.parisiCDF_eq_one_of_one_le _ le_rfl
  have hF (σ : SourceSpin D) : F σ * F σ = 1 := by
    change Paper.spinSign (σ i)*Paper.spinSign (σ i) = 1
    rw [← pow_two,Paper.spinSign_sq]
  have hQ : Antitone Q := fun _ _ h => mul_le_mul_of_nonneg_left
    ((actualExtendedMean_regular D clock).1 (G.schedule.1 h)) (incidentVariance_nonneg D)
  have ht : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h := congrArg Neg.neg (clockSplitProductTrace_eq_contracted (rowEnergy R 0 0) a ha h₀ R.s G.tree A
    (rowBondGaussianInput R) (finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)) i F hF Q hQ (1-x) ht)
  have hGain (p : ℕ) : Q p-Q (p+1) = incidentVariance D *
      (extendedMean D (G.level p)-extendedMean D (G.level (p+1))) := by
    dsimp only [Q]
    ring
  simpa only [finiteClockAtomTrace,finiteContractedClockAtom,hGain,R,M,a,A,i,F] using h

private theorem actualContractedClockAtom_eq_native (D : Trial) (clock : VarianceClockGeometry D) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (σ : Fin k → SourceSpin D) (j : ℕ)
    (support : ∀ i < G.depth, Disjoint (range ((sourceMesh H.original).round j))
      (Ioo (G.level (i+1)) (G.level i))) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    let R := (sourceMesh H.original).row (compensatingOnlyRow D ζ color x) j
    let F := finiteClockSiteFeature (probeSite D color)
    let Q := fun p => incidentVariance D * extendedMean D (G.level p)
    let W := fun z : RawSample ((D.N-1)+2) G.tree =>
      sourceSpinAtomV4 D σ (fun i => observationLeafSpin G.tree (G.labels i) z.2)
    finiteContractedClockAtom D H G ζ color σ j x =
      -((1/2 : ℝ) * (rootNormalizer R * ∫ z,
        W z * clockNativeRecordCofactor R G.level G.tree F Q z ∂rawLaw R G.level G.tree)) := by
  intro R F Q W
  let M := sourceMesh H.original
  let R₁ := M.row (compensatingOnlyRow D ζ color 1) j
  let a := fun p => Paper.parisiCDF R₁.μ (G.level (p+1))
  let A := fun p => rowGaussianInput R₁ (G.level (p+1)) (G.level p)
  let t := 1-x
  let i := probeSite D color
  let B := rowBondGaussianInput R₁
  let V := rowEnergy R₁ 0 0
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  let C := fun τ : TerminalSpins (SourceSpin D) G.tree => P (terminalSamplesV4 G.tree τ)
  let L := fun p => finiteStateGaussianSumMap (A p) (Real.sqrt t • finiteStateClockRankOne i F (Q p-Q (p+1)))
  let Φ := clockFiniteRecordCofactor V a R₁.s G.tree L F Q
  let S := fun z : FiniteStateField (SourceSpin D) × Records (FiniteStateField (SourceSpin D)) (SourceSpin D) G.tree =>
    C (finiteCascadeRecordTerminalSpins G.tree z.2) * Φ z
  let Z := FiniteStateGaussianInput (Edge ((D.N-1)+2) ⊕
    GaussianCoordinateIndex (Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) G.tree)
  let mask := clockReferenceMask (J:=Edge ((D.N-1)+2)) G.tree
    (Sum.elim (fun _ : Fin ((D.N-1)+2) => false) (fun _ : Fin ((D.N-1)+2) => true))
  have hR : AdmissibleRow R := admissible_rounded _
    (actualPartialRows_admissible .clock D clock ζ color x) M j
  have hm (p : ℕ) (hp : p < G.depth) : (R.μ : Measure Level) (Ioo (G.level (p+1)) (G.level p)) = 0 :=
    roundedProfile_zero_openCellV3 M _ j _ _ (support p hp)
  have ha (p : ℕ) : 0 ≤ a p := Paper.parisiCDF_nonneg _ _
  have hP : Measurable P := (show Measurable (sourceSpinAtomV4 D σ) from Measurable.of_discrete).comp
    (Measurable.of_eval fun l => measurable_eval G.tree.asGenealogy (genealogySpinAddress G.tree (G.labels l)))
  have hC : Measurable C := hP.comp (measurable_terminalSamplesV4 G.tree)
  have hBound (τ : TerminalSpins (SourceSpin D) G.tree) : ‖C τ‖ ≤ 1 := by
    unfold C P finiteProfileLabeledTestV4 sourceSpinAtomV4
    split <;> simp
  have hS : Measurable S := (hC.comp ((measurable_finiteCascadeRecordTerminalSpins G.tree).comp measurable_snd)).mul
    (clockFiniteRecordCofactor_control V a ha R₁.s G.tree L F Q).1
  have hL (p : ℕ) : finiteClockSplitFieldMapV5 D ζ color (G.level (p+1)) (G.level p) x = L p := by
    rw [clockTrace_fieldMap_eq_split D ζ color _ _ hx.2]
    have he : Q p-Q (p+1) = incidentVariance D * (extendedMean D (G.level p)-extendedMean D (G.level (p+1))) := by
      dsimp [Q]
      ring
    simp only [L,A,t,i,F,he]
    rfl
  have hCov (p : ℕ) (τ π : SourceSpin D) :
      finiteStateSpectralCovariance (rowGaussianInput R (G.level (p+1)) (G.level p)) τ π =
        finiteStateSpectralCovariance (L p) τ π := by
    rw [← hL p]
    exact actualClockTrace_covariance D clock ζ color (G.schedule.1 (Nat.le_succ p)) τ π hx
  have hW (z : RawSample ((D.N-1)+2) G.tree) : S (finiteProfileRootRecordV5 R G.level G.tree z) =
      W z * clockNativeRecordCofactor R G.level G.tree F Q z := by
    change C (finiteCascadeRecordTerminalSpins G.tree (finiteProfileRootRecordV5 R G.level G.tree z).2) *
      Φ (finiteProfileRootRecordV5 R G.level G.tree z) = _
    have hRead : C (finiteCascadeRecordTerminalSpins G.tree (finiteProfileRootRecordV5 R G.level G.tree z).2) = W z := by
      unfold C P W finiteProfileLabeledTestV4
      congr 1
      funext l
      rw [eval_terminalSamples_eq_leaf,observationLeafTerminalSpin_record,finiteProfileRootRecord_spinV5]
    rw [hRead]
    congr 1
    exact clockFiniteRecordCofactor_eq_native R hR G.level G.schedule.2.1 G.schedule.1 G.tree hm L hCov F Q z
  have hNative := finiteProfile_flatRecord_integral_of_covarianceV5 R hR G.level G.schedule.2.1 G.schedule.1 G.tree
    G.schedule.2.2 hm L hCov S hS
  have hSum := sum_clockContractedScore_eq_flat V a ha R₁.s G.tree A B t i F Q C hC 1 zero_le_one hBound
  change -(∑ τ : TerminalSpins (SourceSpin D) G.tree, C τ * ∫ z : Z,
      clockContractedRecordScore V a R₁.s G.tree A B τ t (gaussianSelectedScale mask t z) i F Q
      ∂stdGaussian Z) = _
  rw [hSum]
  have he (z : Z × TerminalSpins (SourceSpin D) G.tree) :
      (C z.2 * Φ (finiteCascadeTreeReferenceRootFlatRecord L G.tree B 0 z)) =
        S (finiteCascadeTreeReferenceRootFlatRecord L G.tree B 0 z) := by
    unfold S
    rw [finiteCascadeRecordTerminalSpins_referenceRoot]
  let μ := finiteCascadeTreeGaussianFlatReferenceMeasure (S:=SourceSpin D)
    (I:=Fin ((D.N-1)+2) ⊕ Fin ((D.N-1)+2)) (J:=Edge ((D.N-1)+2)) G.tree
  let w := fun z : Z × TerminalSpins (SourceSpin D) G.tree =>
    Real.exp (finiteGaussianFlatLogWeightV4 V a L R₁.s G.tree B z)
  let Y := finiteCascadeTreeReferenceRootFlatRecord L G.tree B 0
  change rootNormalizer R * (∫ z, S (finiteProfileRootRecordV5 R G.level G.tree z) ∂rawLaw R G.level G.tree) =
    ∫ z, w z * S (Y z) ∂μ at hNative
  apply congrArg (fun v : ℝ => -((1/2 : ℝ)*v))
  calc
    (∫ z, w z * (C z.2 * Φ (Y z)) ∂μ) = ∫ z, w z * S (Y z) ∂μ :=
      integral_congr_ae (.of_forall fun z => congrArg (fun r => w z*r) (he z))
    _ = rootNormalizer R * ∫ z, S (finiteProfileRootRecordV5 R G.level G.tree z) ∂rawLaw R G.level G.tree :=
      hNative.symm
    _ = _ := congrArg (fun v => rootNormalizer R*v) (integral_congr_ae (.of_forall hW))

theorem actualFiniteClockPrice (D : Trial) (clock : VarianceClockGeometry D) : FiniteClockPriceOn D := by
  intro k H hk ζ color σ j x hx
  let C := sourceClockRefinement H.original j
  let G := C.refine H.original
  let M := sourceMesh H.original
  let E := roundedTrialV5 D M j
  let η := sourceAxis ζ color x
  let P := sourceSpinAtomV4 D σ
  let R := M.row (twoProbeRow D η) j
  obtain ⟨ht,hm,hs⟩ := sourceClockRefinement_support H.original j
  refine ⟨G,ht,hm,hs,?_⟩
  have hη : (η color : ℝ) = x := by
    simp only [η,sourceAxis,Function.update_self,sourceParameter,projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
  have hrow : compensatingOnlyRow D η color x = twoProbeRow D η := by
    conv_lhs => rw [← hη]
    exact clockRow_at_base D η color
  have hr : AdmissibleRow R := admissible_rounded _ ((rows_of_clockGeometry D clock).1 η) M j
  have hc := actualContractedClockAtom_eq_native D clock H G η color σ j hs (Ioo_subset_Icc_self hx)
  dsimp only at hc
  rw [hrow] at hc
  change finiteContractedClockAtom D H G η color σ j x =
    -((1/2:ℝ) * (rootNormalizer R * clockSupportingIntegral D R H j P color)) at hc
  have ht := actualSupportingClockTransport D clock H hk η color σ j
  change clockSupportingIntegral D R H j P color =
    incidentVariance D * (D.s * rowTestValue D R H.original P + clockNativeContactIntegral D E R H P color) at ht
  have hp := (clockNativeContactIntegral_eq_nativeFive D H hk j R hr P color (gridSource D H j) (gridSource_geometry D H j)).2
  have hg : G.level 1 = 1 := (sourceClockRefinement_support H.original j).1
  rw [actualClockAtomTrace_eq_contracted D clock H G η color σ j hg hx,hc,ht,hp]
  ring

theorem actualFiniteTraceBalance (D : Trial) (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D) :
    NativeFiniteTraceBalance D := by
  intro k H hk ζ color σ j x hx
  let M := sourceMesh H.original
  let η := sourceAxis ζ color x
  let R := M.row (twoProbeRow D η) j
  let A := gridSource D H j
  let P := sourceSpinAtomV4 D σ
  have hη : (η color : ℝ) = x := by
    simp only [η,sourceAxis,Function.update_self,sourceParameter,projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
  have hrow : incidentOnlyRow D η color x = twoProbeRow D η := by
    conv_lhs => rw [← hη]
    exact row_at_entered_parameter D η color
  obtain ⟨G,top,meets,support,hc⟩ := actualFiniteClockPrice D clock H hk ζ color σ j x hx
  refine ⟨G,top,meets,support,?_⟩
  have hi := actualFiniteIncidentAtomTrace_nativePrice D hN clock H hk η color σ j x (Ioo_subset_Icc_self hx)
  dsimp only at hi
  rw [hrow] at hi
  have hr : AdmissibleRow R := admissible_rounded _ ((rows_of_clockGeometry D clock).1 η) M j
  have hcl : NativePayIntegrable A (clockGraftValue D R P color) := by
    have hfun := funext (clockGraftValue_eq_observation D R P color (H := H))
    rw [hfun]
    exact nativePayIntegrable_graftMeetObservation D M j H hk R hr A (gridSource_geometry D H j) _
  have sub := nativeFiveDefect_eq_incident_sub_clock D A R hr P color hi.1 hcl
  rw [hi.2,hc,sub]
  ring

end
end SKSharp
