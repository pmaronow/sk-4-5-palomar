module
public import HeatTwoPanel
public import PlacementStrictMeasure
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

theorem panelCoefficient_measurable (Q : CompactRow n) (a₀ b₀ : O) (I : Labels) (R : Route (Name O)) :
    Measurable (panelCoefficient D Q a₀ b₀ I R) := by
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  refine (R.multiplier_meas (CompactWeights.ofFree_left_measurable D.s (freeMeasure D))
    (CompactWeights.ofFree_right_measurable D.s (freeMeasure D))).mul (times_eval _ ?_ _)
  intro t
  exact ((scalar_admissible Q D.profile.val (pair a₀ b₀) (fun z => (pair_abs _ _ z).le) I).meas t).comp
    measurable_snd

theorem pairMovement_measurable (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hg : ∀ z, Measurable (fun x => g x z)) (R : Route (Name O)) (i j : ℕ)
    (p : Level) (htm : Measurable t) (hγ : Measurable γ) :
    Measurable (fun z => pairMovement D ht Q a₀ b₀ (g z.1) R i j p (t z.1) (γ z)) := by
  let γ' (z : Z × Times) := Function.update (γ z) p (t z.1)
  have hγ' : Measurable γ' :=
    (measurable_update' (a:=p)).comp (hγ.prodMk (htm.comp measurable_fst))
  let f (z : Z×Times) := endpointProductMoment D ht id (g z.1) {i,j} (R.tree.retimeClocks z.2)
  have hf : Measurable f := times_family_eval _ (endpointProductMoment_measurable D ht id measurable_id g hg {i,j}) _
  let U := {z | StrictAt 0 (R.tree.retimeClocks (γ z)) ∧ StrictAt 0 (R.tree.retimeClocks (γ' z))}
  have hu : MeasurableSet U := ((measurableSet_strict_zero _).preimage hγ).inter
    ((measurableSet_strict_zero _).preimage hγ')
  have h := (((panelCoefficient_measurable D Q a₀ b₀ {i,j} R).comp hγ').mul
    ((hf.comp (measurable_fst.prodMk hγ')).sub (hf.comp (measurable_fst.prodMk hγ)))).indicator hu
  convert h using 1
  symm
  funext z
  by_cases hz : z∈U
  · rw [Set.indicator_of_mem hz,pairMovement]
    change StrictAt 0 (R.tree.retimeClocks (γ z)) ∧ StrictAt 0 (R.tree.retimeClocks (Function.update (γ z) p (t z.1))) at hz
    rw [ite_eq_left hz]
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,f,γ',
      endpointProductMoment_ordered D ht id (g z.1) {i,j} _ hz.1.2,
      endpointProductMoment_ordered D ht id (g z.1) {i,j} _ hz.2.2,productMoment,id_eq]
  rw [Set.indicator_of_notMem hz,pairMovement]
  exact (ite_eq_right hz).symm

end
end SKSharp.Heat.Sites
