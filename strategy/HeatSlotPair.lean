module
public import HeatSpineTwoSlots
import all SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Path FourPapersCommon
open private projection_eq_raw from SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main

variable {X : Type} (D : Trial)

set_option backward.isDefEq.respectTransparency false in
theorem trialSlotKernel_apply (q : Level) (T : CompactTree X) (z : Sample D) :
    trialSlotKernel D q T z = trialTreeKernel D q (shapeOf T).1 (shapeOf T).2 (vectorTrialObservation D q z.1) := by
  let _ := trialTreeKernel_markov D q (shapeOf T).1 (shapeOf T).2
  let _ : IsMarkovKernel (Kernel.const (VectorState D.N) (Measure.dirac ())) := inferInstance
  let J := trialTreeKernel D q (shapeOf T).1 (shapeOf T).2
  let V := Kernel.const (VectorState D.N) (Measure.dirac ())
  let f : Sample D → VectorState D.N := vectorTrialObservation D q ∘ Prod.fst
  let hf : Measurable f := (vectorTrialObservation_measurable D q).comp measurable_fst
  let K : Kernel (Sample D) (Outcome (Configuration D.N) (shapeOf T).1 × Unit) := (J ×ₖ V).comap f hf
  change (K.map Prod.fst) z = J (f z)
  rw [Kernel.map_apply _ measurable_fst]
  unfold K
  rw [Kernel.comap_apply, Kernel.prod_apply, Measure.map_fst_prod]
  simp only [measure_univ,one_smul]

theorem trialSlot_twig (q : Level) (x : X) (z : Sample D) :
    trialSlotKernel D q (CompactTree.twig x) z = draw D q z := by
  rw [trialSlotKernel_apply]
  rfl

abbrev pairSlot (q : Level) (x y : X) : CompactTree X := .fork q (two x y)

theorem pairSlot_ordered {u q : Level} (hu : u≤q) (x y : X) :
    clockOrdered u (shapeOf (pairSlot q x y)).1 (shapeOf (pairSlot q x y)).2 := ⟨hu,trivial,trivial,trivial⟩

abbrev pairSlot_eval (q : Level) (x y : X) (F : PairSpin D → ℝ)
    (z : Outcome (Configuration D.N) (shapeOf (pairSlot q x y)).1) : ℝ := F (z.1,z.2.1)

set_option backward.isDefEq.respectTransparency false in
theorem trialSlot_pair_read (u q : Level) (x y : X) (F : PairSpin D → ℝ) (z : Sample D) :
    (∫ τ, pairSlot_eval D q x y F τ ∂trialSlotKernel D u (pairSlot q x y) z) =
      ∫ v, statePairRead D q F v ∂vectorTrialTransition D u q (vectorTrialObservation D u z.1) := by
  rw [trialSlotKernel_apply]
  let T := leafSideForest [x,y]
  let V := trialForestKernel D q T (leafSideClocks [x,y])
  let _ := forestOutcomeSingleton (S := Configuration D.N) T
  let _ : IsMarkovKernel V := trialForestKernel_markov D q T (leafSideClocks [x,y])
  let _ : IsMarkovKernel (vectorTrialTransition D u q) := isMarkovKernel_independentNoiseKernel _ _
    (vectorObserveAdvance_measurable D.profile.val D.β (oldTime D) (oldTimeBound D) u q)
  change (∫ τ, pairSlot_eval D q x y F τ ∂(V ∘ₖ vectorTrialTransition D u q) (vectorTrialObservation D u z.1)) = _
  rw [Kernel.integral_comp Integrable.of_finite]
  apply integral_congr_ae (.of_forall fun v => ?_)
  let J := stateDraw D q
  let U := Kernel.const (VectorState D.N) (Measure.dirac ())
  let _ : IsMarkovKernel J := inferInstance
  let _ : IsMarkovKernel U := inferInstance
  change (∫ τ, F (τ.1,τ.2.1) ∂(J ×ₖ (J ×ₖ U)) v) = statePairRead D q F v
  unfold statePairRead
  simp only [Kernel.prod_apply]
  rw [integral_prod _ Integrable.of_finite,integral_prod _ Integrable.of_finite]
  apply integral_congr_ae (.of_forall fun τ => ?_)
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem trialSlot_pair_projection (hN : 2≤D.N) (hρ : 0<D.ρ) {u q : Level} (hu : u≤q)
    (x y : X) (F : PairSpin D → ℝ) :
    (fun ω : Point D => ∫ τ, pairSlot_eval D q x y F τ ∂trialSlotKernel D u (pairSlot q x y) ω) =ᵐ[law D]
      (law D)[pathPairRead D q F | past D u] := by
  let G := statePairRead D q F
  let C := ∑ τ : PairSpin D, ‖F τ‖
  have hC (τ : PairSpin D) : ‖F τ‖≤C := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)
  have hb (v) : ‖G v‖≤C := statePairRead_bound D q F hC v
  have hm : Measurable G := statePairRead_measurable D q F
  let f (ω : Sample D) := G (vectorTrialObservation D q ω.1)
  have hf : Measurable f := hm.comp ((vectorTrialObservation_measurable D q).comp measurable_fst)
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hi : Integrable f (physicalLaw D) := Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun _ => hb _)
  have hp := (vectorTrialTransition_condExp D hu G hm C hb).symm.trans
    (projection_eq_raw D u (native.spin.1 D hN hρ).1 hf hi)
  show ∀ᵐ ω : Sample D ∂physicalLaw D, _
  filter_upwards [hp] with ω hω
  rw [trialSlot_pair_read,hω]
  have he : f = pathPairRead D q F := funext fun ω => (pathPairRead_state D q F ω).symm
  rw [← he]
  rfl

end
end SKSharp.Heat.Spine
