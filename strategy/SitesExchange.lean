module
public import WeakClock
public import SitesLaw
public import SitesRead
public import HeatPruneEndpoint
public import HeatTrialExpansion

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

variable (D : Trial) (ht : 0 < D.ρ)

theorem exchange (hN : D.N=n) (π : Equiv.Perm (Fin n)) (t : CompactShape X) (q : clocks t)
    (h : clockOrdered 0 t q) (M : Finset X) (hc : ∀ x ∈ M, (shapeLabels t).count x = 1)
    (F : Assignment (Configuration n) M → ℝ) :
    let P := spinLaw (standardSKAnisotropicModel n D.β (oldTime D) D.positiveBeta.ne'
      (by unfold oldTime; linarith)) D.profile.val D.s t q
    (∫ σ, F (permute π (readNames M t σ)) ∂P) =
      ∫ σ, F (readNames M t σ) ∂P := by
  subst n
  dsimp only
  let _ := outcomeSingleton (S := Configuration D.N) t
  have e := integral_map (μ := spinLaw (trialCompleted D ht) D.profile.val D.s t q)
    (act_meas π t).aemeasurable (f := fun σ => F (readNames M t σ))
    (measurable_of_finite _).aestronglyMeasurable
  rw [trialLaw_map D ht π t q h] at e
  simp only [readNames_eq π M _ hc] at e
  exact e.symm

open CompactRow

theorem namedExchange (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1) (π : Equiv.Perm (Fin (n+1))) (M : Finset X)
    (F : Assignment (Configuration (n+1)) M → ℝ) (T : CompactTree X)
    (hc : ∀ x ∈ M, T.labels.count x = 1) :
    (ofTrial D hn hρ clock).namedEndpoint D.profile.val M (fun w => F (permute π w)) T =
    (ofTrial D hn hρ clock).namedEndpoint D.profile.val M F T := by
  unfold namedEndpoint endpointValue
  dsimp only
  simp only [mapClocks_id]
  apply exchange D hρ.1 hN π _ _ (clip_ordered 0 _ _) M _ F
  rwa [← labels_realize,realize_shapeOf]

end
end SKSharp.Heat.Sites
