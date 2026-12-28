module
public import HeatTwoLater
public import MovingForecastPair
public import EnergyMixedLaterPair

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

open SKSharp.Moving SKSharp.Path

def laterTest (q : Level) (σ τ : Configuration D.N) :=
  QuantitativePaper.overlap D.N σ τ - expectedSelfOverlap D q

theorem laterArm (hN : 2≤D.N) (ht : 0<D.ρ) (p : Level)
    (T : CompactTree X) (hT : T.forward p) (ho : T.orderedForks) (hd : T.labels.Nodup)
    {x y : X} (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hS : ¬T.shareLeaf x y) :
    compactArm D p T (fun v => laterTest D (T.sharedLevel x y)
      (readName (shapeOf T).1 v x) (readName (shapeOf T).1 v y))
      =ᵐ[physicalLaw D] forecast hN ht p (T.sharedLevel x y) := by
  let q := T.sharedLevel x y
  let F (z : PairSpin D) := laterTest D q z.1 z.2
  refine (compactArm_pair D hN ht p T hT ho hd hxy hx hy hS F).trans ?_
  have h : pathPairRead D q F =ᵐ[law D] fluctuation D q := Energy.readPairX_eq_fluctuation D ht q
  exact (condExp_congr_ae (m := past D p) h).trans (forecast_ae hN ht (forward_sharedLevel_le T p hT x y)).symm

theorem laterArmDelta (hN : 2≤D.N) (ht : 0<D.ρ) {p p' : Level} (hpp : p≤p')
    (S : Spine X) (T : Fin k → CompactTree X) (r : Fin k)
    (hT : (T r).forward p') (ho : (T r).orderedForks) (hd : (T r).labels.Nodup)
    (hB : (forestLabels (indexedForest T)).Nodup)
    {x y : X} (hxy : x ≠ y) (hx : x ∈ (T r).labels) (hy : y ∈ (T r).labels)
    (hS : ¬(T r).shareLeaf x y) (ζ : SideOutcome D.N S) :
    armDelta D S T r x y (laterTest D ((T r).sharedLevel x y)) ζ p p'
      =ᵐ[physicalLaw D] forecastDiff hN ht p p' ((T r).sharedLevel x y) := by
  have hl := (activeChild_some T hB x r).mpr hx
  have hr := (activeChild_some T hB y r).mpr hy
  have e : armPair D S T r x y (laterTest D ((T r).sharedLevel x y)) ζ = fun v =>
      laterTest D ((T r).sharedLevel x y) (readName (shapeOf (T r)).1 v x)
        (readName (shapeOf (T r)).1 v y) := by
    funext v
    simp only [armPair,armSpin,ite_eq_left hl,ite_eq_left hr]
  unfold armDelta
  rw [e]
  exact (laterArm D hN ht p' (T r) hT ho hd hxy hx hy hS).sub
    (laterArm D hN ht p (T r) (forward_mono hpp hT) ho hd hxy hx hy hS)

end
end SKSharp.Heat.Cubic
