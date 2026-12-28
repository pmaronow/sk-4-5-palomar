module
public import LowerForkHistory

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

abbrev ForkPoint (D : Trial) := Sample D × (MomentBranch D × MomentBranch D)

def stateMean (D : Trial) (q : Level) (p : VectorState D.N) : Field D.N :=
  (Real.sqrt (D.N:ℝ))⁻¹ • vectorMeasureGradient D.profile.val D.β (oldTime D) q p.1 p.2

theorem stateMean_measurable (D : Trial) (q : Level) : Measurable (stateMean D q) := by
  let s : Configuration D.N := fun _ => false
  have hf : Measurable (fun p : VectorState D.N => (p,s)) :=
    measurable_id.prodMk measurable_const
  change Measurable (fun p : VectorState D.N => branchMean D q (p,s))
  exact (branchMean_measurable D q).comp hf

theorem stateMean_entrance (D : Trial) (q : Level) (ω : Point D) :
    stateMean D q (entranceState D q ω) = x D q ω := rfl

def atypicalMotion {E : Type*} [NormedAddCommGroup E] (H : ℝ) (x y : E) : Prop :=
  H < ‖y-x‖^2 ∨ H < |‖y‖^2-‖x‖^2|

theorem atypicalMotion_preimage {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    {H : ℝ} {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y) :
    MeasurableSet {ω | atypicalMotion H (X ω) (Y ω)} := by
  have h₁ : MeasurableSet {ω | H < ‖Y ω-X ω‖^2} :=
    measurableSet_lt measurable_const ((hY.sub hX).norm.pow_const 2)
  have h₂ : MeasurableSet {ω | H < |‖Y ω‖^2-‖X ω‖^2|} :=
    measurableSet_lt measurable_const (((hY.norm.pow_const 2).sub (hX.norm.pow_const 2)).abs)
  exact h₁.union h₂

theorem fork_motion_events {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level}
    (hab : a ≤ b) (H : ℝ) :
    let P := momentForkLaw D a b
    let A := (law D) {ω | atypicalMotion H (x D a ω) (x D b ω)}
    P {w | atypicalMotion H (x D a w.1) (branchMean D b w.2.1)} = A ∧
    P {w | atypicalMotion H (x D a w.1) (branchMean D b w.2.2)} = A := by
  let P := momentForkLaw D a b
  let B : Set (VectorState D.N × MomentBranch D) := {z |
    atypicalMotion H (stateMean D a z.1) (branchMean D b z.2)}
  let F₁ (w : ForkPoint D) := (entranceState D a w.1,w.2.1)
  let F₂ (w : ForkPoint D) := (entranceState D a w.1,w.2.2)
  have hB : MeasurableSet B := atypicalMotion_preimage
    ((stateMean_measurable D a).comp measurable_fst)
    ((branchMean_measurable D b).comp measurable_snd)
  have hF₁ : Measurable F₁ := ((entranceState_measurable D a).comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd)
  have hF₂ : Measurable F₂ := ((entranceState_measurable D a).comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd)
  have hJoint : ((physicalLaw D).map
      (fun ω => (entranceState D a ω,physicalBranchRecord D b ω))) B =
      (law D) {ω | atypicalMotion H (x D a ω) (x D b ω)} := by
    rw [Measure.map_apply ((entranceState_measurable D a).prodMk
      (physicalBranchRecord_measurable D b)) hB]
    rfl
  constructor
  · change P (F₁ ⁻¹' B) = _
    rw [← Measure.map_apply hF₁ hB]
    exact (congrArg (fun μ => μ B) (forkHistory_first hN hρ hab)).trans hJoint
  · change P (F₂ ⁻¹' B) = _
    rw [← Measure.map_apply hF₂ hB]
    exact (congrArg (fun μ => μ B) (forkHistory_second hN hρ hab)).trans hJoint

theorem fork_entrance_event {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level}
    (hab : a ≤ b) (H : ℝ) :
    momentForkLaw D a b {w | H < |‖x D a w.1‖^2-expectedSelfOverlap D a|} =
      (law D) {ω | H < |‖x D a ω‖^2-expectedSelfOverlap D a|} := by
  let J := physicalLaw D
  let c := expectedSelfOverlap D a
  let K := momentBranchKernel D a b
  have : IsMarkovKernel K := (forkEntrance D hN hρ a b hab).1
  have : IsProbabilityMeasure J := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hX : Measurable (fun z : Sample D => x D a z) := by
    change Measurable (fun z : Sample D => stateMean D a (entranceState D a z))
    exact (stateMean_measurable D a).comp (entranceState_measurable D a)
  let S : Set (Sample D) := {z | H < |‖x D a z‖^2-c|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ((hX.norm.pow_const 2).sub_const c).abs
  change (J ⊗ₘ (K ×ₖ K)) (Prod.fst ⁻¹' S) = _
  rw [← Measure.map_apply measurable_fst hS,← Measure.fst,Measure.fst_compProd]
  rfl

end
end SKSharp.Path
