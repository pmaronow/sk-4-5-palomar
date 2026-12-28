module
public import SKUpper.Assemblies.III.RouteSingleForkSiteSupportedMeets
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.Assemblies.III.PhysicalSourceEndpointClosedV3
public import SKUpper.Assemblies.III.RouteSingleForkScalarProduct
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import all SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
import all SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup FiniteTerminalGenealogy

set_option maxHeartbeats 820000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open private PairedSiteWithinMoveAEV6.mono supported_mean terminal_not_supported
  from SKUpper.Assemblies.III.PairedProtectedQuadraticSiteV6
open private site_product_change sourceRestOverlap_site_change
  from SKUpper.Assemblies.III.PairedProtectedSiteReplacementV5

theorem singleForkSiteMoment_cost
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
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
    (Marked.rawNormalizationV4 D K tag dom.2.1 dom.2.2 ζ).2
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
  obtain ⟨hOverlap,hLaw,_⟩ := physicalSourceEndpointClosedV3 D K tag dom
    X.arity G (Fin.pos X.first.1) 1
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
      abs_vectorOverlap_le_one (by have := dom.2.1; omega : 0 < D.N-1) _ _
    exact (abs_sub _ _).trans ((add_le_add rest (mean ab)).trans_eq (by norm_num))
  have diff (ab : Fin X.arity × Fin X.arity) (σ : E)
      (hμ : extendedMean D (pairMeet G ab) = expectedSelfOverlap D (pairMeet G ab)) :
      |term false ab σ - term true ab σ| ≤ 2 / (D.N : ℝ) := by
    simp only [term,restoredDefect,ite_true,Bool.false_eq_true,ite_false,sourceDefect,hμ,
      sub_sub_sub_cancel_right]
    exact sourceRestOverlap_site_change D dom.2.1 _ _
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

theorem singleForkSiteWeighted_cost
    (contact : OrdinaryContactStatement) (slope : PenalizedSlopeStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (dom : sourceTestDomain D K tag)
    {p : Level} (hp : prescribedOriginal D p) (packet : singleForkAppendsChoice D p) :
    let A := packet.val
    PairedSiteWithinMoveAEV6 D A.base (fun u =>
      PairedSiteWithinMoveAEV6 D (u.apply A.first).after (fun v =>
        let X := A.summand u v
        |scalarSourceCumulant D X 0 1 *
          originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X false) -
          scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ 48 / (D.N : ℝ))) := by
  intro A
  have hterminal := terminal_not_supported contact slope dom
  have sr := PrivateForkGeometry.privateForkScalarRowOnV6_of_variance Marked.trialVarianceTransportV4 dom.2.2
  refine (singleForkSite_supportedMeets hp packet).mono fun u hu => hu.mono fun v ⟨h₁,h₂⟩ => ?_
  let X := A.summand u v
  have mom (B : Finset (Fin 3)) : |scalarPairMoment D X 0 1 B| ≤ 1 :=
    PrivateForkGeometry.privateForkScalarMoment_abs_le_oneV6 D sr.admissible sr.monotone sr.zero sr.one X 0 1 B
  let s : Set (Fin 1) := {0}
  have hs : s.Subsingleton := fun a _ b _ => Subsingleton.elim a b
  have scalar : |scalarSourceCumulant D X 0 1| ≤ 6 := by
    exact (scalarCumulant_variation_of_blocks s (fun B _ => scalarPairMoment D X 0 1 B)
      (fun B _ _ => mom B) (fun B => by rw [eVariationOn.subsingleton _ hs]; norm_num)).1
        0 (mem_singleton _)
  have site := singleForkSiteMoment_cost dom X
    (supported_mean D _ (Or.inr h₁) hterminal) (supported_mean D _ (Or.inr h₂) hterminal)
  change |scalarSourceCumulant D X 0 1 *
    originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X false) -
    scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ _
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul scalar site (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end SKUpper.Route
