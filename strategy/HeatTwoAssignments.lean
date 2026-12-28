module
public import HeatTwoRoutePrice
public import HeatShiftMotion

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

variable {U : Finset O}

variable {H : Z → Point D → ℝ} {J E P ε : ℝ} {B : Set Level}

variable {lo hi : Z → Level} {δ : ℝ}

omit [Fintype O] [IsFiniteMeasure χ] in
theorem assigned_motion (hm : ShiftMotion q p (historyTree a₀ b₀ p bs) χ Ξ t lo hi δ)
    (ht : ∀ᵐ x ∂χ, t x<1) (σ : Times) :
    let γ (x : Z) := rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) σ
    ∀ᵐ x ∂χ, Assigned a₀ b₀ p q bs (γ x) ∧ Assigned a₀ b₀ p q bs (Function.update (γ x) p (t x)) := by
  intro γ
  filter_upwards [hm.valid,ht] with x hx ht
  have h₀ : γ x q=0 := hm.rootPanelAt_root _ _
  have h₁ : γ x 1=1 := hm.rootPanelAt_top _ _
  have hp : γ x p=Ξ x p := panelAt_of_mem _ _ _ hm.pivot
  have h₂ : Function.update (γ x) p (t x) q=0 :=
    (Function.update_of_ne hm.pivot_ne_root.symm ..).trans h₀
  obtain ⟨hu,hv,_⟩ := hm.orders x hx σ
  exact ⟨⟨h₀,h₁,hp.trans_lt (hx.forward.trans_lt ht),h₀ ▸ hu⟩,
    ⟨h₂,(Function.update_of_ne hm.pivot_ne_top.symm ..).trans h₁,by rw [Function.update_self]; exact ht,h₂ ▸ hv⟩⟩

omit [Fintype O] [IsFiniteMeasure χ] in
theorem measurable_motion (hm : ShiftMotion q p A χ Ξ t lo hi δ) (σ : Times) :
    Measurable (fun x => rootPanelAt q A (Ξ x) σ) :=
  (panelAt_measurable A Ξ hm.measurable).comp (measurable_id.prodMk measurable_const)

end
end SKSharp.Heat.Sites
