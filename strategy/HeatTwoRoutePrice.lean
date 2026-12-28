module
public import HeatTwoRouteDelta

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

variable {a b : Name O} {A V : CompactTree (Name O)}
  {u v : Level} {σ : Times}

open SKSharp.Scalar

variable {R : Route (Name O)} {L M N : CompactForest (Name O)}
  {e f l z c d : Level}

variable {τ : Times} {hn : 0<n} {hρ : D.ρ∈Ioo (0:ℝ) 1}
  {clock : WeakClock D} {mass : VarianceClockMassTransport D}
  {a₀ b₀ : O} {G : (O → Configuration D.N) → ℝ}

variable {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {g : Z → (O → Configuration D.N) → ℝ} {t : Z → Level} {γ : Z × Times → Times}
    {q : Level} {l₀ : List (Name O × ClockLevel)} {C K : ℝ}

variable {Ξ : Z → Times}

theorem pairMovement_integrable (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hC : 0≤C) (hg : ∀ x z, |g x z|≤C) (hgm : ∀ z, Measurable (fun x => g x z))
    (i j : ℕ) (hR : R∈routes q l₀ A) (p : Level) (htm : Measurable t) (hΞ : Measurable Ξ) :
    Integrable (fun x => integrateSlots (freeMeasure D)
      (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots (Ξ x)) χ := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  obtain ⟨M,hm,hB⟩ := pairMovement_bound D ht Q a₀ b₀ hC hg hR i j p
  have hF := pairMovement_measurable D ht Q a₀ b₀ hgm R i j p htm (γ:=Prod.snd) measurable_snd
  have hI := (measurable_integrateSlots_family (freeMeasure D) R.freeSlots _ hF).comp
    (measurable_id.prodMk hΞ)
  exact Integrable.of_bound hI.aestronglyMeasurable ((freeMeasure D).real univ^R.freeSlots.length*M)
    (.of_forall fun x => integrateSlots_norm_le _ _ _ hm (hB x _) _)

variable [Fintype O] {K₁ K₂ : ℝ}

theorem pairRoute_le (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hC : 0≤C) (hg : ∀ x z, |g x z|≤C) (hgm : ∀ z, Measurable (fun x => g x z))
    (i j : ℕ) (hU : Unused q A l₀) (hR : R∈routes q l₀ A)
    (hp : p∈A.forkNodes) (htm : Measurable t) (hΞ : Measurable Ξ)
    (h₁ : (∫ x, |integrateSlots (freeMeasure D)
      (routeResidual D ht Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots (Ξ x)| ∂χ) ≤ K₁)
    (h₂ : (∫ x, |integrateSlots (freeMeasure D)
      (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots (Ξ x)| ∂χ) ≤ K₂) :
    (∫ x, |pairRoute D ht Q a₀ b₀ (g x) i j R (Function.update (Ξ x) p (t x))-
      pairRoute D ht Q a₀ b₀ (g x) i j R (Ξ x)| ∂χ) ≤ K₁+K₂ := by
  let V (x : Z) := integrateSlots (freeMeasure D)
    (routeResidual D ht Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots (Ξ x)
  let W (x : Z) := integrateSlots (freeMeasure D)
    (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots (Ξ x)
  have hW : Integrable W χ := pairMovement_integrable D ht Q a₀ b₀ hC hg hgm i j hR p htm hΞ
  have hΔ := (pairRoute_integrable (χ:=χ) D ht Q a₀ b₀ hC hg hgm i j hR
    ((measurable_update' (a:=p)).comp (hΞ.prodMk htm))).sub
      (pairRoute_integrable D ht Q a₀ b₀ hC hg hgm i j hR hΞ)
  have hV : Integrable V χ := by
    apply (hΔ.sub hW).congr
    filter_upwards with x
    exact sub_eq_of_eq_add (pairRoute_delta D ht Q _ _ _ hU hR _ _ hp _ _)
  have hM := (Majorant.of_abs hV h₁).add (Majorant.of_abs hW h₂)
  simp_rw [pairRoute_delta D ht Q a₀ b₀ _ hU hR i j hp]
  exact (hM.mono (.of_forall (fun x => abs_add_le (V x) (W x)))).bound
    (.of_forall fun _ => abs_nonneg _)

end
end SKSharp.Heat.Sites
