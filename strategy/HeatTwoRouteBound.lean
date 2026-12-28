module
public import HeatTwoStampedRun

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

theorem pairRoute_integrable (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hC : 0≤C) (hg : ∀ x z, |g x z|≤C) (hgm : ∀ z, Measurable (fun x => g x z))
    (i j : ℕ) (hR : R∈routes q l₀ A) (hΞ : Measurable Ξ) :
    Integrable (fun x => pairRoute D ht Q a₀ b₀ (g x) i j R (Ξ x)) χ := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  have : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  let F (z : Z × Times) := R.panel w (pairTest D ht Q a₀ b₀ (g z.1) i j) z.2
  have hf : Measurable F := R.panel_family_measurable
    (CompactWeights.ofFree_left_measurable D.s (freeMeasure D))
    (CompactWeights.ofFree_right_measurable D.s (freeMeasure D)) _ (pairTest_meas D ht Q a₀ b₀ hgm i j)
  have hI := (measurable_integrateSlots_family w.free R.freeSlots F hf).comp (measurable_id.prodMk hΞ)
  let W := (1+(1+((A.size+2*l₀.length:ℕ):ℝ))*(‖D.s‖+(freeMeasure D).real univ))^l₀.length
  let M := W*(cumulantBound {i,j}*(C*2^({i,j}:Labels).card))
  have hM : 0≤M := by unfold M W cumulantBound; positivity
  have hb (x : Z) (τ : Times) : ‖F (x,τ)‖ ≤ M := by
    have hw : ‖R.factor w τ‖≤W := by
      rw [Route.factor_eq]
      split
      · exact route_coeff_bound (CompactWeights.ofFree_bounded D.s (freeMeasure D)) hR _
      · rw [norm_zero]
        unfold W
        positivity
    unfold F Route.panel
    rw [norm_mul]
    exact mul_le_mul hw (pairTest_bound D ht Q a₀ b₀ hC (hg x) i j _) (norm_nonneg _) ((norm_nonneg _).trans hw)
  exact Integrable.of_bound hI.aestronglyMeasurable (w.free.real univ^R.freeSlots.length*M)
    (.of_forall fun x => integrateSlots_norm_le _ _ _ hM (hb x) _)

end
end SKSharp.Heat.Sites
