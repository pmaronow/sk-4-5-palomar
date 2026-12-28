module
public import HeatFarSlot
public import PlacementStrictMeasure

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

variable {a c x y : X} {T : CompactTree X} {n : ℕ} {q : Level}

open Placement
variable {L : List Level} {γ : Z × Times → Times} {lo hi : Z → Level} {m j : ℕ} {w : ℝ}

theorem weightedSlot_measurable (D : Trial) (ht : 0<D.ρ) (w : ℝ) (m j : ℕ) (a c x y : X)
    (htm : Measurable t) (T : CompactTree X) (hm : Measurable γ) (h₁ : ∀ z, γ z 1=1) :
    Measurable (fun z : Z × Times => weightedSlot D ht w m j a c x y (t z.1) T (γ z)) := by
  let f (z : Z × Times) : EndpointObservable D.N X := fun s _ σ =>
    localPower D (t z.1) w m (readName s σ a, readName s σ c) *
      localPower D (γ z (T.sharedLevel x y)) 1 j (readName s σ x, readName s σ y)
  have hf := endpointValue_family_measurable (trialCompleted D ht) D.profile.val D.s f
    (fun s σ => (show Measurable (fun p : (Z × Times) × clocks s =>
      localPower D (t p.1.1) w m (readName s σ a, readName s σ c)) from
      (localPower_continuous D w m _).measurable.comp
        (htm.comp (measurable_fst.comp measurable_fst))).mul
      ((localPower_continuous D 1 j _).measurable.comp
        ((measurable_pi_apply (T.sharedLevel x y)).comp (hm.comp measurable_fst))))
  have h := (((times_family_eval _ hf T).comp (measurable_id.prodMk hm)).indicator
    ((measurableSet_strict_zero T).preimage hm))
  convert h using 1
  funext z
  by_cases ho : StrictAt 0 (T.retimeClocks (γ z))
  · rw [Set.indicator_of_mem (show z∈γ ⁻¹' {σ | StrictAt 0 (T.retimeClocks σ)} from ho),
      weightedSlot,ite_eq_left ho]
    dsimp only [Function.comp_apply,id_eq,endpointValue,weightedPair,namedEval,f]
    rw [mapClocks_id,CompactShape.clip_eq _ _ _ (Sites.forward 0 _ (Deletion.from_strict ho.2)),
      retime_sharedLevel _ (h₁ z)]
  rw [Set.indicator_of_notMem (show z∉γ ⁻¹' {σ | StrictAt 0 (T.retimeClocks σ)} from ho),
    weightedSlot,ite_eq_right ho]

end
end SKSharp.Heat.Spine
