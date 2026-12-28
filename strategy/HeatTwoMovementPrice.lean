module
public import HeatTwoMovementMeas
public import HeatTwoMovementBound
public import PlacementInnerPrice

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

theorem pairMovement_outer_price (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (hC : 0≤C) (hg : ∀ x z, |g x z| ≤ C) (hgm : ∀ z, Measurable (fun x => g x z))
    (hU : Unused q A l₀) (hR : R∈routes q l₀ A) (i j : ℕ) (p : Level)
    (htm : Measurable t) (hγ : Measurable γ)
    {L : List Level} (hL : L.Nodup) (hsub : L ⊆ R.freeSlots) (σ : Times)
    (hb : ∀ τ, Majorant χ (fun x => |integrateSlots (freeMeasure D)
      (fun π => pairMovement D ht Q a₀ b₀ (g x) R i j p (t x) (γ (x,π))) L τ|) K) :
    (∫ x, |integrateSlots (freeMeasure D)
      (fun π => pairMovement D ht Q a₀ b₀ (g x) R i j p (t x) (γ (x,π))) R.freeSlots σ| ∂χ) ≤ K := by
  obtain ⟨M,hm,hB⟩ := pairMovement_bound D ht Q a₀ b₀ hC hg hR i j p
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  exact integrateSlots_inner_price (Moving.subprob (D:=D) le_rfl)
    (pairMovement_measurable D ht Q a₀ b₀ hgm R i j p htm hγ) hm
    (fun z => hB z.1 _ _) (freeSlots_unique hU hR) hL hsub σ hb

end
end SKSharp.Heat.Sites
