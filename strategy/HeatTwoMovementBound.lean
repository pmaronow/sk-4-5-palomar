module
public import HeatTwoPanel
public import HeatCubicTrialFamily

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

omit [MeasurableSpace Z] in
theorem pairMovement_bound (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hC : 0≤C) (hg : ∀ x z, |g x z| ≤ C)
    (hR : R∈routes q l₀ A) (i j : ℕ) (p : Level) :
    ∃ K≥0, ∀ x p' σ, ‖pairMovement D ht Q a₀ b₀ (g x) R i j p p' σ‖≤K := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let B := (1+(1+((A.size+2*l₀.length:ℕ):ℝ))*(‖D.s‖+(freeMeasure D).real univ))^l₀.length
  let I : Labels := {i,j}
  have hB : 0≤B := by unfold B; positivity
  have hk : 0≤cumulantBound I := by unfold cumulantBound; positivity
  refine ⟨B*cumulantBound I*(C*2^I.card+C*2^I.card),by positivity,?_⟩
  intro x p' σ
  have hF (τ : Times) : ‖panelCoefficient D Q a₀ b₀ I R τ‖≤B*cumulantBound I := by
    rw [panelCoefficient,norm_mul,Real.norm_eq_abs (scalarFactor _ _ _ _ _)]
    exact mul_le_mul (route_coeff_bound (CompactWeights.ofFree_bounded D.s (freeMeasure D)) hR _)
      (abs_scalarFactor Q _ _ (fun z => (pair_abs a₀ b₀ z).le) I _) (abs_nonneg _) hB
  have hG (τ : Times) (h : StrictAt 0 (R.tree.retimeClocks τ)) :
      ‖productMoment D ht (g x) I (R.tree.retimeClocks τ)‖≤C*2^I.card := by
    have he := endpointProductMoment_bound D ht id zero_le_two hC (fun _ h => h) (g x) (hg x) I (R.tree.retimeClocks τ)
    rw [endpointProductMoment_ordered D ht _ _ _ _ h.2] at he
    exact he
  unfold pairMovement
  dsimp only
  split
  · rename_i ho
    rw [norm_mul]
    exact mul_le_mul (hF _) ((norm_sub_le _ _).trans (add_le_add (hG _ ho.2) (hG _ ho.1)))
      (norm_nonneg _) (by positivity)
  rw [norm_zero]
  positivity

end
end SKSharp.Heat.Sites
