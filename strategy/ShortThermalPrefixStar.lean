module
public import ShortThermalPrefixResponse
public import ShortThermalStarScalarRead

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

theorem prefixForestPhysicalResponse_realize (D : Trial) (ht : 0 < D.ρ) (p q : Level)
    (H : NativeMarkedSample D → ℝ) (s : CompactForestShape FourNames) (r : forestClocks s) :
    prefixForestPhysicalResponse D ht p q H (realizeForest s r) =
      ∫ ω, H ω * (∫ σ, thermalSpinTest (expectedSelfOverlap D q) (readName (.fork s) σ) ∂
        forestKernel (trialCompleted D ht) D.profile.val p s r (trialState D ht p ω)) ∂trialNativeLaw D ht := by
  let F (e : (t : CompactForestShape FourNames) ×' forestClocks t) : ℝ :=
    ∫ ω, H ω * (∫ σ, thermalSpinTest (expectedSelfOverlap D q) (readName (.fork e.1) σ) ∂
      forestKernel (trialCompleted D ht) D.profile.val p e.1 e.2 (trialState D ht p ω)) ∂trialNativeLaw D ht
  exact congrArg F (forestShapeOf_realize s r)

theorem starForestKernel_map (D : Trial) (ht : 0 < D.ρ) (q : Level) (U : Fin 5 → Option Level)
    (v : AnisotropicObservationState D.N) :
    let S := indexedForestShape (fun k => pairedArmShape k (U k))
    let c := indexedForestClocks (fun k => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k))
    (forestKernel (trialCompleted D ht) D.profile.val q S c v).map (starRead U) = starKernel D ht q U v := by
  intro S c
  have h := indexedForest_map (trialCompleted D ht) D.profile.val q
    (fun k => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k))
    (fun k => pairedArmRead k (U k)) (fun k => pairedArmRead_measurable k (U k)) v
  rw [finitePiKernel_apply]
  refine h.trans (congrArg Measure.pi (funext fun k => ?_))
  rw [← Kernel.map_apply _ (pairedArmRead_measurable k (U k)),pairedArmKernel_map]

set_option maxHeartbeats 900000 in
theorem finiteStar_prefixPhysical (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) (U : Fin 5 → Option Level) (hU : ∀ k u, u ∈ U k → p ≤ u) (a b : Fin 5) (hab : a ≠ b)
    (H : Sample D → ℝ) (hH : Measurable H) :
    prefixPhysicalNamedResponse D ht p p (H ∘ standardSKMarkedCompression) (finiteStarTree p U a b) =
      ∫ z, H z * starPhysicalResponse D p U a b z ∂physicalLaw D := by
  let S := indexedForestShape (fun k => pairedArmShape k (U k))
  let c : forestClocks S := indexedForestClocks (fun k => pairedArmShape k (U k)) (fun k => pairedArmClocks k (U k))
  let e := starSelected a b
  let M := trialCompleted D ht
  let μ := D.profile.val
  let f := forkOverlapTest (n := D.N) a b (expectedSelfOverlap D p)
  change prefixForestPhysicalResponse D ht p p (H ∘ standardSKMarkedCompression)
    (realizeForest (decorateForestShape e S) (decorateForestClocks e S c)) = _
  rw [prefixForestPhysicalResponse_realize]
  have hval (v : AnisotropicObservationState D.N) :
      (∫ σ, thermalSpinTest (expectedSelfOverlap D p) (readName (.fork (decorateForestShape e S)) σ) ∂
        forestKernel M μ p (decorateForestShape e S) (decorateForestClocks e S c) v) =
      ∫ σ, f σ ∂starKernel D ht p U v := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) (decorateForestShape e S)
    have hm : Measurable (fun σ : ForestOutcome (Configuration D.N) (decorateForestShape e S) =>
        thermalSpinTest (expectedSelfOverlap D p) (readName (.fork (decorateForestShape e S)) σ)) := measurable_of_finite _
    have hf : Measurable f := measurable_of_finite _
    rw [← forestKernel_decorateShape M μ p e S c, Kernel.map_apply _ (decorateForestOutcome e S).measurable,
      integral_map (decorateForestOutcome e S).measurable.aemeasurable hm.aestronglyMeasurable]
    have hmap := congrArg (fun ν => ∫ σ, f σ ∂ν) (starForestKernel_map D ht p U v)
    change (∫ σ, f σ ∂(forestKernel M μ p S c v).map (starRead U)) = _ at hmap
    rw [← hmap]
    have hread : (∫ σ, f σ ∂(forestKernel M μ p S c v).map (starRead U)) =
        ∫ σ, f (starRead U σ) ∂forestKernel M μ p S c v :=
      integral_map (starRead_measurable U).aemeasurable hf.aestronglyMeasurable
    rw [hread]
    apply integral_congr_ae
    filter_upwards with σ
    change namedOverlapTest (0:Fin 6) 2 3 4 5 (expectedSelfOverlap D p) (selectedStarShape U a b)
      ((decorateOutcome (S := Configuration D.N) (starSelected a b) (starShape U)) σ) = _
    have hs (i : Fin 6) := selectedStar_read U a b (show Outcome (Configuration D.N) (starShape U) from σ) i
    simp only [namedOverlapTest,hs]
    have hr (k : Fin 5) (b : Bool) := starNamed_read U
      (show Outcome (Configuration D.N) (starShape U) from σ) k b
    simp only [starSource,hr]
    rfl
  change (∫ ω, (H ∘ standardSKMarkedCompression) ω * (∫ σ,
    thermalSpinTest (expectedSelfOverlap D p) (readName (.fork (decorateForestShape e S)) σ) ∂
      forestKernel M μ p (decorateForestShape e S) (decorateForestClocks e S c) (trialState D ht p ω))
        ∂trialNativeLaw D ht) = _
  simp only [hval]
  exact star_sharedLeaf_weightedPath D hN ht p U hU a b hab H hH

end
end SKSharp.Thermal
