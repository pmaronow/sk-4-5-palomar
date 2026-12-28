module
public import UQMixedSlot

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity MarkedNames
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

variable {O Z : Type} [Fintype O] [MeasurableSpace Z] {k n : ℕ}
  {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)}
  {R : Route (Name O)} {i j : ℕ} {r s : Fin k} {a : Name O}
  {q p : Level} {a₀ b₀ : O} {bs : Observations (Name O)} {l₀ : List (Name O × Level)}
  {χ : Measure Z} [IsFiniteMeasure χ] {t : Z → Level} {Ξ : Z → Times}

theorem pairMovement_mixed_prescribed_price (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (hν : ∀ q, freeMeasure D {q}=0) (Q : CompactRow n)
    (H₀ : CombPanel a₀ b₀ p q bs l₀ {i,j}) (hR : R ∈ routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hrs : r ≠ s) (he : OutsideOne S T i r a) (hl : Inside T j s)
    (hOld : exteriorDeparture 0 S a ∈ (historyTree a₀ b₀ p bs).forkNodes)
    (g : Z → (O → Configuration D.N) → ℝ) (U : Finset O)
    {L K B v : ℝ} (hL : 0 ≤ L) (hg : ∀ x z, |g x z| ≤ L)
    (hgm : ∀ z, Measurable (fun x => g x z)) (hK : 0 ≤ K)
    (hBound : ∀ γ, |panelCoefficient D Q a₀ b₀ {i,j} R γ| ≤ K)
    (hTm : Measurable t) (hΞ : Measurable Ξ)
    (hPrior : ∀ᵐ x ∂χ, Ξ x p ≤ t x ∧ PriorTest a₀ b₀ U (g x) ∧ t x ∈ cutoffBand v)
    (hThermal : Majorant χ (fun x => √(physicalThermalSquare D (Ξ x (exteriorDeparture 0 S a)))) B)
    (τ : Times) :
    (∫ x, |integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ (g x) R i j p (t x))
        R.freeSlots (rootPanelAt q (historyTree a₀ b₀ p bs) (Ξ x) τ)| ∂χ) ≤
      (4*K*L*√(bandScoreEnergy D v))*B := by
  let A := historyTree a₀ b₀ p bs
  let u := internalTime (T s) j
  let C := 4*K*L*√(bandScoreEnergy D v)
  have hp : p ∈ A.forkNodes := history_pivot
  have hu : u ∈ R.freeSlots := hf.slot hR (frame_slot hf hl)
  have hSub : [u] ⊆ R.freeSlots := by
    intro w hw
    simpa only [List.mem_singleton.mp hw] using hu
  refine pairMovement_root_price D ht Q a₀ b₀ hL hg hgm H₀.fresh hR (H₀.route_top hR) i j p
    hTm hΞ (List.nodup_singleton u) hSub τ ?_
  intro σ
  let γ (x : Z) := rootPanelAt q A (Ξ x) σ
  have hγp (x : Z) : γ x p = Ξ x p := panelAt_of_mem A _ _ hp
  have hγa (x : Z) : γ x (exteriorDeparture 0 S a) = Ξ x (exteriorDeparture 0 S a) :=
    panelAt_of_mem A _ _ hOld
  apply (hThermal.scale (show 0 ≤ C by unfold C; positivity)).mono
  filter_upwards [hPrior] with x hx
  have hqp := (hγp x).trans_le hx.1
  have hTest := hx.2.1.side D (H₀.exterior D hf hx.2.1 (γ x))
  have hEarlier (hqa : γ x (exteriorDeparture 0 S a) ≤ γ x p) :
      (∫ w, (terminalIncrement D (γ x p) (t x) w)^2 ∂Path.branchLaw D (γ x (exteriorDeparture 0 S a))) ≤
        4*physicalThermalSquare D (Ξ x (exteriorDeparture 0 S a)) := by
    rw [← hγa x]
    exact terminalIncrement_earlier_thermal D hN ht hqa hqp
  have hPrice := pairMovement_mixed_slot_price D hN ht hν Q a₀ b₀ hf hp (γ x) hqp
    (g x) hTest hL (hg x) hrs he hl hK hBound hx.2.2 hEarlier
  refine hPrice.trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show √(4:ℝ)=2 by norm_num]
  unfold C
  ring

end
end SKSharp.Heat.Sites
