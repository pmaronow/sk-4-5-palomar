module
public import HeatTwoMovementPrice
public import HeatCubicRunActual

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

theorem pairMovement_root_price (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hC : 0≤C) (hg : ∀ x z, |g x z| ≤ C) (hgm : ∀ z, Measurable (fun x => g x z))
    (hU : Unused q A l₀) (hR : R∈routes q l₀ A) (hTop : (1:Level)∉R.freeSlots)
    (i j : ℕ) (p : Level) (htm : Measurable t) (hΞ : Measurable Ξ)
    {L : List Level} (hL : L.Nodup) (hsub : L ⊆ R.freeSlots) (σ : Times)
    (hb : ∀ τ, Majorant χ (fun x => |integrateSlots (freeMeasure D)
      (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) L (rootPanelAt q A (Ξ x) τ)|) K) :
    (∫ x, |integrateSlots (freeMeasure D)
      (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) R.freeSlots (rootPanelAt q A (Ξ x) σ)| ∂χ) ≤ K := by
  let γ (z : Z × Times) := rootPanelAt q A (Ξ z.1) z.2
  have hγ : Measurable γ :=
    (panelAt_measurable A Ξ hΞ).comp (measurable_fst.prodMk ((measurable_update' (a := q)).comp
      (measurable_snd.prodMk measurable_const)))
  have hF (u) (hu : u∈R.freeSlots) : u∉insert q A.forkNodes ∧ u≠1 :=
    ⟨freeSlots_disjoint hU hR hu,fun e => hTop (e ▸ hu)⟩
  have hP (τ : Times) : Majorant χ (fun x => |integrateSlots (freeMeasure D)
      (fun π => pairMovement D ht Q a₀ b₀ (g x) R i j p (t x) (γ (x,π))) L τ|) K := by
    refine (hb τ).mono (.of_forall fun x => ?_)
    exact le_of_eq (congrArg abs (integrateSlots_rootPanelAt (freeMeasure D)
      (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) q A L (fun u hu => hF u (hsub hu)) (Ξ x) τ))
  have h := pairMovement_outer_price D ht Q a₀ b₀ hC hg hgm hU hR i j p htm hγ hL hsub σ hP
  refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun x => ?_))) h
  exact (congrArg abs (integrateSlots_rootPanelAt (freeMeasure D)
    (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x)) q A R.freeSlots hF (Ξ x) σ)).symm

end
end SKSharp.Heat.Sites
