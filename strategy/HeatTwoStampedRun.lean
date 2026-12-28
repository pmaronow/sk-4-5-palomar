module
public import HeatCombAssigned
public import HeatTwoStamp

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

variable [Fintype O] {bs : Observations (Name O)} {I : Labels}

def offResponse (ht : 0<D.ρ) (Q : CompactRow n) (a b : O)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (u : Level) (V : CompactTree (Name O)) : ℝ :=
  gatedProductRun D ht Q G (pair a b) {i,j} u (offGates O i j) V (tags marks {i,j})

def pairRoute (ht : 0<D.ρ) (Q : CompactRow n) (a b : O)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (R : Route (Name O)) (σ : Times) :=
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  integrateSlots w.free (R.panel w (pairTest D ht Q a b G i j)) R.freeSlots σ

omit [Fintype O] in
theorem pairTest_meas (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hg : ∀ z,Measurable (fun x => g x z)) (i j : ℕ) :
    TreeTestMeasurable (fun x => pairTest D ht Q a₀ b₀ (g x) i j) :=
  endpointCubicTest_measurable D ht Q id measurable_id _ hg _ (fun z => (pair_abs _ _ z).le) _

omit [Fintype O] in
theorem pairTest_bound (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hC : 0≤C) (hG : ∀ z,|G z|≤C) (i j : ℕ) (V : CompactTree (Name O)) :
    ‖pairTest D ht Q a₀ b₀ G i j V‖ ≤ cumulantBound {i,j}*(C*2^({i,j}:Labels).card) :=
  endpointCubicTest_bound D ht Q id zero_le_two hC (fun _ h => h) _ hG _
    (fun z => (pair_abs _ _ z).le) _ _

theorem offResponse_routes (ht : 0<D.ρ) (Q : CompactRow n) (hν : ∀ q, freeMeasure D {q}=0)
    (H : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hσ : Assigned a₀ b₀ p q bs σ)
    (G : (O → Configuration D.N) → ℝ) :
    let A := historyTree a₀ b₀ p bs
    offResponse D ht Q a₀ b₀ G i j (σ p) (A.retimeClocks σ) =
      ((routes q l₀ A).map fun R => if OffPair R.tree p {i,j} then
        pairRoute D ht Q a₀ b₀ G i j R σ else 0).sum := by
  intro A
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  have : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (freeMeasure D))
  let f := pairTest D ht Q a₀ b₀ G i j
  have hf : TreeTestMeasurable (fun _ : Unit => f) :=
    pairTest_meas D ht Q a₀ b₀ (g:=fun _ : Unit => G) (fun _ => measurable_const) i j
  obtain ⟨C,hC,hG⟩ := finite_bound G
  have hb := pairTest_bound D ht Q a₀ b₀ hC hG i j
  have hs := run_eq_stamped w hν (CompactWeights.ofFree_bounded D.s (freeMeasure D))
    (CompactWeights.ofFree_left_measurable D.s (freeMeasure D))
    (CompactWeights.ofFree_right_measurable D.s (freeMeasure D))
    q l₀ A H.fresh σ hσ.top p history_pivot H.fresh_top hσ.unique
    (offGates O i j) f hf _ (by unfold cumulantBound; positivity) hb
  rw [hσ.start,H.tags_eq] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · unfold offResponse gatedProductRun
    apply Sites.run_congr (keep := fun _ => False) _ (fun _ _ => id) _ _ hσ.strict.2
    intro W hW _ _
    simp only [f,pairTest,endpointCubicTest,endpointProductMoment_ordered D ht id G {i,j} _ hW,
      productMoment,id_eq]
  unfold stampedRun
  exact congrArg List.sum (List.map_congr_left fun R _ => off_stamp D ht Q w R σ)

end
end SKSharp.Heat.Sites
