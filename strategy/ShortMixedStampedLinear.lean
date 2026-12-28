module
public import ShortMixedStampedRun
public import HeatCubicSlotSum
public import ShortMixedGates

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape Sites
variable {X : Type}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem integrateSlots_sub (ν : Measure ClockLevel) [IsFiniteMeasure ν] (l : List ClockLevel)
    (F G : Times → ℝ) (hF : Regular F) (hG : Regular G) (σ : Times) :
    integrateSlots ν (fun σ => F σ-G σ) l σ = integrateSlots ν F l σ-integrateSlots ν G l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    simp only [integrateSlots]
    simp_rw [ih]
    exact integral_sub ((hF.integrateSlots ν l).integrable σ u) ((hG.integrateSlots ν l).integrable σ u)

theorem stampedRun_sub (w : CompactWeights) [IsFiniteMeasure w.free]
    {b m : ℝ} (hw : w.Bounded b m) (hL : Measurable w.left) (hR : Measurable w.right)
    (a : ClockLevel) (xs : List (X×ClockLevel)) (T : CompactTree X) (σ : Times) (u : ClockLevel)
    (gs : List (ClockGate X)) (F G : CompactTree X → ℝ) (hF : Admissible F) (hG : Admissible G) :
    stampedRun w a xs T σ u gs (fun U => F U-G U)=
      stampedRun w a xs T σ u gs F-stampedRun w a xs T σ u gs G := by
  obtain ⟨C,hC,hCb⟩ := hF.bdd
  obtain ⟨E,hE,hEb⟩ := hG.bdd
  unfold stampedRun
  have hTerm (R : Route X) (hR' : R∈routes a xs T) :
      integrateSlots w.free (R.panel w (fun U => F U-G U)) R.freeSlots σ =
        integrateSlots w.free (R.panel w F) R.freeSlots σ - integrateSlots w.free (R.panel w G) R.freeSlots σ := by
    rw [show R.panel w (fun U => F U-G U) = fun τ => R.panel w F τ-R.panel w G τ from by
      funext τ
      simp only [Route.panel,mul_sub]]
    exact integrateSlots_sub w.free R.freeSlots _ _
      (R.regular_panel hw hL hR hF.scalar_treeMeasurable hC hCb hR')
      (R.regular_panel hw hL hR hG.scalar_treeMeasurable hE hEb hR') σ
  rw [List.map_congr_left (fun R hR' => congrArg (clockGateProduct (hardClockGate u) gs R.tree * ·) (hTerm R hR'))]
  simp only [mul_sub]
  clear hTerm
  generalize routes a xs T = l
  induction l with
  | nil => simp
  | cons R l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

end
end SKSharp.Heat.Placement
