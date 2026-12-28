module
public import HeatTwoSum
public import ShortMixedStampedLinear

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

def routeResidual (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : (O → Configuration D.N) → ℝ) (R : Route (Name O)) (i j : ℕ)
    (p p' : Level) (σ : Times) : ℝ :=
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let F := R.panel w (pairTest D ht Q a₀ b₀ G i j)
  F (Function.update σ p p')-F σ-pairMovement D ht Q a₀ b₀ G R i j p p' σ

variable [Fintype O]

theorem pairMovement_regular (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : (O → Configuration D.N) → ℝ) (hR : R∈routes q l₀ A)
    (i j : ℕ) (p p' : Level) : Regular (pairMovement D ht Q a₀ b₀ G R i j p p') := by
  obtain ⟨C,hC,hG⟩ := finite_bound G
  have hm := pairMovement_measurable D ht Q a₀ b₀ (g:=fun _ : Unit => G) (fun _ => measurable_const) R i j p
    (t:=fun _ => p') measurable_const (γ:=Prod.snd) measurable_snd
  obtain ⟨K,hK,h⟩ := pairMovement_bound D ht Q a₀ b₀ hC (g:=fun _ : Unit => G) (fun _ => hG) hR i j p
  exact ⟨hm.comp ((measurable_const (a:=())).prodMk measurable_id),K,hK,h () p'⟩

theorem pairRoute_delta (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : (O → Configuration D.N) → ℝ) (hU : Unused q A l₀) (hR : R∈routes q l₀ A)
    (i j : ℕ) (hp : p∈A.forkNodes) (p' : Level) (σ : Times) :
    pairRoute D ht Q a₀ b₀ G i j R (Function.update σ p p')-pairRoute D ht Q a₀ b₀ G i j R σ =
      integrateSlots (freeMeasure D) (routeResidual D ht Q a₀ b₀ G R i j p p') R.freeSlots σ +
      integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ G R i j p p') R.freeSlots σ := by
  let ν := freeMeasure D
  have : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  let w := CompactWeights.ofFree D.s ν
  let F := R.panel w (pairTest D ht Q a₀ b₀ G i j)
  obtain ⟨C,hC,hG⟩ := finite_bound G
  have hf : Regular F := Route.regular_panel (CompactWeights.ofFree_bounded D.s ν)
    (CompactWeights.ofFree_left_measurable D.s ν) (CompactWeights.ofFree_right_measurable D.s ν)
    (pairTest_meas D ht Q a₀ b₀ (g:=fun _ : Unit => G) (fun _ => measurable_const) i j)
    (by unfold cumulantBound; positivity) (pairTest_bound D ht Q a₀ b₀ hC hG i j) hR
  have hslot : p∉R.freeSlots := fun he => freeSlots_disjoint hU hR he (Finset.mem_insert_of_mem hp)
  let U := fun τ => F (Function.update τ p p')
  let M := pairMovement D ht Q a₀ b₀ G R i j p p'
  change integrateSlots ν F _ _ - integrateSlots ν F _ _ =
    integrateSlots ν (fun τ => U τ-F τ-M τ) _ _ + integrateSlots ν M _ _
  rw [integrateSlots_sub ν _ _ _ (regular_sub (regular_update hf p p') hf)
    (pairMovement_regular D ht Q a₀ b₀ G hR i j p p') σ,
    sub_add_cancel,integrateSlots_sub ν _ _ _ (regular_update hf p p') hf,
    integrateSlots_update ν _ _ hslot]

end
end SKSharp.Heat.Sites
