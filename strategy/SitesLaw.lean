module
public import SitesTree

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

variable (D : Trial)

def initial : Measure (VectorState D.N) :=
  (vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s).map (vectorTrialObservation D 0)

lemma initial_preserving (π : Equiv.Perm (Fin D.N)) : (initial D).map (state π) = initial D := by
  have he : state π ∘ vectorTrialObservation D 0 = vectorTrialObservation D 0 ∘ siteSamplePermutation π := by
    funext z
    refine Prod.ext rfl ?_
    exact (vectorMeasureState_site_permutation D.profile.val π D.β (oldTime D) (oldTimeBound D)
      ((0:Level):ℝ).toNNReal (by norm_num) z).symm
  rw [initial,Measure.map_map (state_meas π) (vectorTrialObservation_measurable D 0),he,
    ← Measure.map_map (vectorTrialObservation_measurable D 0) (siteSamplePermutation π).measurable,
    (measurePreserving_siteSamplePermutation_tilt D.profile.val π D.β (oldTime D) D.s (oldTimeBound D)).map_eq]

theorem trialLaw (ht : 0 < D.ρ) (t : CompactShape X) (q : clocks t) (h : clockOrdered 0 t q) :
    spinLaw (trialCompleted D ht) D.profile.val D.s t q =
      (trialTreeKernel D 0 t q) ∘ₘ initial D := by
  let K := kernel (trialCompleted D ht) D.profile.val 0 t q
  let L := trialTreeKernel D 0 t q
  let ψ : Sample D → VectorState D.N := vectorTrialObservation D 0 ∘ Prod.fst
  have hψ : Measurable ψ := (vectorTrialObservation_measurable D 0).comp measurable_fst
  have e := forkComp_eq_trialComp D ht 0 K (L.comap ψ hψ) (by
    refine .of_forall fun z => ?_
    unfold K
    rw [trialTreeKernel_completed D ht _ _ _ h,Kernel.comap_apply,Kernel.comap_apply,
      trialCompletedState_path]
    rfl)
  rw [anisotropicObservationTransition_same_time,Measure.id_comp,comap_apply] at e
  have he : (physicalLaw D).map ψ = initial D := by
    rw [show ψ = vectorTrialObservation D 0 ∘ Prod.fst from rfl,
      ← Measure.map_map (vectorTrialObservation_measurable D 0) measurable_fst]
    exact congrArg (Measure.map (vectorTrialObservation D 0))
      (measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D)).map_eq
  rw [he] at e
  exact e

theorem trialLaw_map (ht : 0 < D.ρ) (π : Equiv.Perm (Fin D.N)) (t : CompactShape X)
    (q : clocks t) (h : clockOrdered 0 t q) :
    (spinLaw (trialCompleted D ht) D.profile.val D.s t q).map (act π t) =
      spinLaw (trialCompleted D ht) D.profile.val D.s t q := by
  rw [trialLaw D ht t q h,Measure.map_comp _ _ (act_meas π t),
    tree_map D π _ _ _ h,comap_apply,initial_preserving]

end
end SKSharp.Heat.Sites
