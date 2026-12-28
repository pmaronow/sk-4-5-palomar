module
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
public import SKUpper.Assemblies.III.CrossedReusePhysical
public import SKUpper.Statements.III.SingleForkRankChartsV4
public import SKUpper.Marked.SourceBindingV2
import all SKUpper.Assemblies.III.SingleForkRankChartsV4
import all SKUpper.MarkedAdapters.SingleForkMaskedBoundsV4
import all SKUpper.Route.BothFreshReusedPair
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory QuantitativePaper

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route
open RouteSingleForkPhysicalState (replicaDefectSquare)

open private l2_product_integral_abs_le from SKUpper.Assemblies.III.SingleForkRankChartsV4
open private physicalRawPair_abs_bound from SKUpper.MarkedAdapters.SingleForkMaskedBoundsV4
open private replicaSquare_le from SKUpper.Route.BothFreshReusedPair

theorem physicalSourceMoment_one_abs_le_replicaDefects
    (endpoint : PhysicalSourceEndpointStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (left right : Fin k)
    (hfirst : X.first.1 ≠ X.first.2) (hsecond : X.second.1 ≠ X.second.2) :
    |physicalSourceMoment D X left right (fun _ => 1)| ≤
      Real.sqrt (singleForkReplicaDefectV4 D (pairMeet X.history.original X.first)) *
      Real.sqrt (singleForkReplicaDefectV4 D (pairMeet X.history.original X.second)) := by
  let G := X.history.original
  let Ω := ObservedTreeSample D.N X.arity 3
  let P : Measure Ω := physicalSummandLaw D X left right
  let _ : IsProbabilityMeasure P := by
    have hraw := (Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
    exact Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw
  let read (ab : Fin X.arity × Fin X.arity) (ω : Ω) := (ω.2.1 ab.1,ω.2.1 ab.2)
  let raw (ab : Fin X.arity × Fin X.arity) (ω : Ω) := physicalRawPair D G ab ω.2.1
  have pair (ab : Fin X.arity × Fin X.arity) (hne : ab.1 ≠ ab.2) :
      MemLp (raw ab) 2 P ∧
      (∫ ω, raw ab ω ^ 2 ∂P) ≤ singleForkReplicaDefectV4 D (pairMeet G ab) := by
    let z := pairMeet G ab
    let f (s : Configuration D.N × Configuration D.N) := overlap D.N s.1 s.2 - expectedSelfOverlap D z
    have hread : Measurable (read ab) :=
      ((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply ab.2).comp measurable_snd.fst)
    have hf : Measurable f := measurable_of_finite _
    have hraw : Measurable (raw ab) := hf.comp hread
    have hbnd : ∀ᵐ ω ∂P, -(2 : ℝ) ≤ raw ab ω ∧ raw ab ω ≤ 2 :=
      .of_forall fun ω => abs_le.mp (physicalRawPair_abs_bound D G ab ω.2.1)
    refine ⟨memLp_of_bounded hbnd hraw.aestronglyMeasurable 2, ?_⟩
    have hlaw : P.map (read ab) = (replicaLaw D z).map Prod.snd :=
      observedPhysical_pair_marginal endpoint domain (Fin.pos X.first.1) G _ _ ab.1 ab.2 hne
    change (∫ ω, f (read ab ω) ^ 2 ∂P) ≤ singleForkReplicaDefectV4 D z
    rw [← integral_map hread.aemeasurable (hf.pow_const 2).aestronglyMeasurable, hlaw]
    exact replicaSquare_le D hρ z
  obtain ⟨hf,hf₂⟩ := pair X.first hfirst
  obtain ⟨hg,hg₂⟩ := pair X.second hsecond
  change |∫ ω, 1 * raw X.first ω * raw X.second ω ∂P| ≤ _
  simp only [one_mul]
  exact (l2_product_integral_abs_le hf hg).trans (mul_le_mul (Real.sqrt_le_sqrt hf₂)
    (Real.sqrt_le_sqrt hg₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end SKUpper.Route
