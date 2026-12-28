module
public import SKUpper.Route.Marked.ClockObservedContactMeasurability
public import SKUpper.Route.Marked.ClockTransportReceiver
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked SKUpper.Marked.ClockRetained SKUpper.Marked.FiveScore SKUpper.Marked.IncidentSpatial

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem clockSupportingIntegral_eq_originalRows (D : Trial) {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (R₀ : CascadeRow ((D.N-1)+2)) (j : ℕ)
    (hr : AdmissibleRow ((sourceMesh H.original).row R₀ j))
    (color : Fin 2) (σ : Fin k → SourceSpin D)
    (rows : ∀ z : RowRecord ((D.N-1)+2) k H,
      let M := sourceMesh H.original
      let R := M.row R₀ j
      let E := roundedTrialV5 D M j
      let C := sourceClockRefinement H.original j
      let G := C.refine H.original
      let charges := finiteCascadeVertexCharges (fun p => Paper.parisiCDF R.μ (G.level (p+1))) R.s G.tree
      let v := fun p : Fin charges.length => charges[p.val].2
      let a := fun p => C.vertexAddress H H.original.tree [] (v p)
      clockObservedContactScore D R G color (incidentVariance D) (z.1,
        (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2),
        (fun i => sourceAddressField R H (a i) z)) =
        incidentVariance D * (D.s + fivePhysicalContacts E H.skeleton (clockRecordContacts D R H color z))) :
    let M := sourceMesh H.original
    let R := M.row R₀ j
    let E := roundedTrialV5 D M j
    let P := sourceSpinAtomV4 D σ
    clockSupportingIntegral D R H j P color =
      incidentVariance D * (D.s * rowTestValue D R H.original P + clockNativeContactIntegral D E R H P color) := by
  let m := (D.N-1)+2
  let M := sourceMesh H.original
  let R := M.row R₀ j
  let E := roundedTrialV5 D M j
  let C := sourceClockRefinement H.original j
  let G := C.refine H.original
  let P := sourceSpinAtomV4 D σ
  let α := incidentVariance D
  let Q := fun n => α * extendedMean D (G.level n)
  let F := finiteClockSiteFeature (probeSite D color)
  let charges := finiteCascadeVertexCharges (fun p => Paper.parisiCDF R.μ (G.level (p+1))) R.s G.tree
  let v := fun p : Fin charges.length => charges[p.val].2
  let a := fun p => C.vertexAddress H H.original.tree [] (v p)
  let S := clockObservedContactScore D R G color α
  let observeFine : RawSample m G.tree → ObservedTreeSample m k charges.length := fun z => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2),
    (fun i => (nativeGraftEntranceV4 R G.level (v i) z).2))
  let observeOld : RowRecord m k H → ObservedTreeSample m k charges.length := fun z => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (H.original.labels i) z.2),
    (fun i => sourceAddressField R H (a i) z))
  let W : ObservedTreeSample m k charges.length → ℝ := fun z => P z.2.1 * S z
  let W₀ : RowRecord m k H → ℝ := fun z => readTreeTest D H.original P z.2
  let Payoff : RowRecord m k H → ℝ := fun z => fivePhysicalContacts E H.skeleton (clockRecordContacts D R H color z)
  let μ := rawLaw R H.original.level H.original.tree
  obtain ⟨htop,_,support⟩ := sourceClockRefinement_support H.original j
  have hMass (i : ℕ) (hi : i < G.depth) : (R.μ : Measure Level) (Ioo (G.level (i+1)) (G.level i)) = 0 :=
    roundedProfile_zero_openCellV3 M _ j _ _ (support i hi)
  have hP : Measurable P := Measurable.of_discrete
  have hW : Measurable W := (hP.comp measurable_snd.fst).mul (measurable_clockObservedContactScore D R hr G color α)
  have h₀ : Measurable W₀ := hP.comp (Measurable.of_eval fun i =>
    (measurable_observationLeafSpin H.original.tree (H.original.labels i)).comp measurable_snd)
  let := (normalizedRowLawsV3.1 m R hr).2.2.2.2.2.2.2 _ H.original.level H.original.tree
    H.original.schedule.2.1 H.original.schedule.1 H.original.schedule.2.2
  have hI₀ : Integrable W₀ μ := (integrable_const (1 : ℝ)).mono' h₀.aestronglyMeasurable
    (.of_forall fun z => by unfold W₀ readTreeTest P sourceSpinAtomV4; split <;> simp)
  have hI : Integrable (fun z => W₀ z * Payoff z) μ :=
    (clockNativeContactIntegral_eq_nativeFive D H hk j R hr P color (gridSource D H j) (gridSource_geometry D H j)).1
  have hFine (z : RawSample m G.tree) : W (observeFine z) =
      P (fun i => observationLeafSpin G.tree (G.labels i) z.2) * clockNativeRecordCofactor R G.level G.tree F Q z := by
    have h := clockObservedContactScore_eq_native D R hr G htop hMass color α z
    exact congrArg (fun r => P (fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2)*r) h
  have hOld (z : RowRecord m k H) : W (observeOld z) =
      α * (D.s * W₀ z + W₀ z*Payoff z) := by
    have h := rows z
    change S (observeOld z) = α*(D.s+Payoff z) at h
    change W₀ z * S (observeOld z) = _
    rw [h]
    ring
  change clockSupportingIntegral D R H j P color =
    α * (D.s * rowTestValue D R H.original P + clockNativeContactIntegral D E R H P color)
  calc
    _ = ∫ z, W (observeFine z) ∂rawLaw R G.level G.tree :=
      integral_congr_ae (.of_forall fun z => (hFine z).symm)
    _ = ∫ z, W (observeOld z) ∂μ := sourceClockRefinement_sourceAddressFields_integral R hr H j v W hW
    _ = ∫ z, α * (D.s * W₀ z + W₀ z*Payoff z) ∂μ := integral_congr_ae (.of_forall hOld)
    _ = _ := by
      rw [integral_const_mul,integral_add (hI₀.const_mul D.s) hI,integral_const_mul]
      rfl

theorem supportingClockContactTransport_of_originalRows (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag)
    (rows : ∀ {k : ℕ} (H : HistoryTree k), 0 < k → ∀ (η : SourceParameters) (color : Fin 2) (j : ℕ)
      (z : RowRecord ((D.N-1)+2) k H),
      let M := sourceMesh H.original
      let R := M.row (twoProbeRow D η) j
      let E := roundedTrialV5 D M j
      let C := sourceClockRefinement H.original j
      let G := C.refine H.original
      let charges := finiteCascadeVertexCharges (fun p => Paper.parisiCDF R.μ (G.level (p+1))) R.s G.tree
      let v := fun p : Fin charges.length => charges[p.val].2
      let a := fun p => C.vertexAddress H H.original.tree [] (v p)
      clockObservedContactScore D R G color (incidentVariance D) (z.1,
        (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2),
        (fun i => sourceAddressField R H (a i) z)) =
        incidentVariance D * (D.s + fivePhysicalContacts E H.skeleton (clockRecordContacts D R H color z))) :
    SupportingClockContactTransportOn D := by
  intro k H hk η color σ j
  have hr := admissible_rounded _
    ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 η) (sourceMesh H.original) j
  exact clockSupportingIntegral_eq_originalRows D H hk (twoProbeRow D η) j hr color σ
    (rows H hk η color j)

end SKUpper.Route.MarkedHeat
