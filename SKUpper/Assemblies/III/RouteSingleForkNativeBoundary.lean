module
public import SKUpper.Assemblies.III.RouteSingleForkFinalReadout
public import SKUpper.Assemblies.III.RouteSingleForkNativeAmplitude
import all SKUpper.Assemblies.III.RouteSingleForkClockCoefficient
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set
open scoped Classical ENNReal

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route

open Marked.NativeSchedule
open private clockCell_image_ordered from SKUpper.Assemblies.III.RouteSingleForkClockCoefficient

variable {D : Trial} {choices : SourceChoices D} (g : AllGeometry choices)
  (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

theorem singleForkFlatPayoff_supported_on_clockCell
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ) :
    let t := reservedRankAppendV4 _ _ (x,y)
    let S : Set Level := Subtype.val '' singleForkScheduledClockCell J
      (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y)
    S.indicator (fun q => singleForkScheduledFlatPayoff g J q t) =
      fun q => singleForkScheduledFlatPayoff g J q t := by
  intro t S
  funext q
  by_cases hq : q ∈ S
  · rw [indicator_of_mem hq]
  rw [indicator_of_notMem hq]
  by_contra hn
  have he : q ∈ physicalInterior := by
    by_contra hi
    apply hn
    simp [singleForkScheduledFlatPayoff,hi]
  let Q : SingleForkExterior := ⟨q,he⟩
  let z := shapePoint Q J.shapeKey.1 J.shapeKey.2 t
  have hz : z ∈ J.occupied := by
    by_contra hzn
    apply hn
    have hn' : z ∉ (J.row g).occupied := hzn
    rw [singleForkScheduledFlatPayoff,dite_eq_left he,RowIndex.payoff]
    change 0 = sourcePrefactor D false * (J.row g).occupied.indicator _ z
    rw [indicator_of_notMem hn',mul_zero]
  have hp : Q ∈ singleForkScheduledClockCell J
      (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y) := by
    refine ⟨J.lift ⟨z,hz⟩,(J.flatten_lift ⟨z,hz⟩).trans ?_⟩
    exact shapePoint_append Q J.shapeKey.1 J.shapeKey.2 x y
  exact hq ⟨Q,hp,rfl⟩

theorem singleForkNativeSingletonCell_variation
    (endpoint : PhysicalSourceEndpointStatement) {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (nonempty : J.occupied.Nonempty)
    {first second : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount)}
    (origins : singleForkNativeRankOrigins g J first second)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (tied : (singleForkScheduledClockCell J (shapeParams J.shapeKey.1 x)
      (shapeParams J.shapeKey.2 y)).Subsingleton) :
    let t := reservedRankAppendV4 _ _ (x,y)
    eVariationOn (fun q => singleForkScheduledFlatPayoff g J q t) univ ≤
      ENNReal.ofReal ((768 * |sourcePrefactor D false|) * singleForkNamedRankPrice D first second t) := by
  intro t
  let S : Set Level := Subtype.val '' singleForkScheduledClockCell J
    (shapeParams J.shapeKey.1 x) (shapeParams J.shapeKey.2 y)
  let f := fun q => singleForkScheduledFlatPayoff g J q t
  let A := (384 * |sourcePrefactor D false|) * singleForkNamedRankPrice D first second t
  have hA : 0 ≤ A := by
    have := singleForkNamedRankPrice_nonneg D first second t
    dsimp [A]
    positivity
  have supported : S.indicator f = f := singleForkFlatPayoff_supported_on_clockCell g J x y
  have hS : S.Subsingleton := tied.image _
  have hOrd : S.OrdConnected :=
    clockCell_image_ordered (singleForkScheduledClockCell_ordered g J nonempty _ _)
  have amp (q : Level) : |f q| ≤ A := singleForkNativeAmplitude endpoint domain hρ clock mass g J origins q t
  have zero : eVariationOn f S = 0 := eVariationOn.subsingleton _ hS
  have hVar := (singleForkOrderedCell_indicator_variation hOrd f hA (le_refl (0 : ℝ))
    (fun q _ => amp q) (by simp [zero])).2
  rw [supported,zero_add] at hVar
  convert hVar using 2
  dsimp [A]
  ring

end SKUpper.Route
