module
public import HeatSpineTerminal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal

variable {X : Type} (D : Trial)

abbrev slot (p : Level) (T : CompactTree X) (S : Spine X) : Spine X :=
  .fork p .nil S (.cons T .nil)

abbrev twoSlots (p q : Level) (T U : CompactTree X) : Spine X := slot p T (slot q U .hole)

private theorem twoSlots_clockOrdered {p q : Level} (hpq : p≤q) (T U : CompactTree X)
    (hT : clockOrdered p (shapeOf T).1 (shapeOf T).2) (hU : clockOrdered q (shapeOf U).1 (shapeOf U).2) (A : Multiset X) :
    clockOrdered 0 (shapeOf ((twoSlots p q T U).plug (.leaf A))).1
      (shapeOf ((twoSlots p q T U).plug (.leaf A))).2 := by
  rw [clockOrdered_plug]
  exact ⟨⟨p.property.1,hpq,trivial⟩,⟨trivial,⟨hT,trivial⟩,trivial,⟨hU,trivial⟩,trivial⟩,trivial⟩

abbrev trialSlotKernel (q : Level) (T : CompactTree X) : Kernel (Sample D) (Outcome (Configuration D.N) (shapeOf T).1) :=
  (trialPathForest D q (forestShapeOf (.cons T .nil)).1 (forestShapeOf (.cons T .nil)).2).map Prod.fst

theorem trialSlotKernel_markov (q : Level) (T : CompactTree X) : IsMarkovKernel (trialSlotKernel D q T) := by
  let _ := trialPathForest_markov D q (forestShapeOf (.cons T .nil)).1 (forestShapeOf (.cons T .nil)).2
  exact Kernel.IsMarkovKernel.map _ measurable_fst

abbrev slotOneRead (p q : Level) (T U : CompactTree X) (y : SideOutcome D.N (twoSlots p q T U)) :
    Outcome (Configuration D.N) (shapeOf T).1 := y.2.1.1

abbrev slotTwoRead (p q : Level) (T U : CompactTree X) (y : SideOutcome D.N (twoSlots p q T U)) :
    Outcome (Configuration D.N) (shapeOf U).1 := y.2.2.2.1.1

set_option backward.isDefEq.respectTransparency false in
theorem twoSlots_kernel_integral (p q : Level) (T U : CompactTree X) (ω : Sample D)
    (f : Outcome (Configuration D.N) (shapeOf T).1 → Outcome (Configuration D.N) (shapeOf U).1 → ℝ) :
    (∫ y, f (slotOneRead D p q T U y) (slotTwoRead D p q T U y) ∂(twoSlots p q T U).trialSideKernel D ω) =
      ∫ τ, ∫ υ, f τ υ ∂trialSlotKernel D q U ω ∂trialSlotKernel D p T ω := by
  let L := forestShapeOf (.cons T .nil)
  let R := forestShapeOf (.cons U .nil)
  let K := trialPathForest D p L.1 L.2
  let J := trialPathForest D q R.1 R.2
  let V := Kernel.const (Sample D) (Measure.dirac ())
  let _ := forestOutcomeSingleton (S := Configuration D.N) L.1
  let _ := forestOutcomeSingleton (S := Configuration D.N) R.1
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf T).1
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf U).1
  let _ : IsMarkovKernel K := trialPathForest_markov D p L.1 L.2
  let _ : IsMarkovKernel J := trialPathForest_markov D q R.1 R.2
  let _ : IsMarkovKernel V := inferInstance
  let _ := trialSlotKernel_markov D p T
  let _ := trialSlotKernel_markov D q U
  change (∫ z, f z.2.1.1 z.2.2.2.1.1 ∂(V ×ₖ (K ×ₖ (V ×ₖ (J ×ₖ V)))) ω) = _
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  unfold trialSlotKernel
  change _ = ∫ τ, (fun τ => ∫ υ, f τ υ ∂(J.map Prod.fst) ω) τ ∂(K.map Prod.fst) ω
  rw [Kernel.map_apply _ measurable_fst,integral_map measurable_fst.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  apply integral_congr_ae (.of_forall fun τ => ?_)
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  exact (integral_map (μ := J ω) measurable_fst.aemeasurable
      (measurable_of_finite (f τ.1)).aestronglyMeasurable).symm.trans
    (by rw [Kernel.map_apply _ measurable_fst]; rfl)

set_option backward.isDefEq.respectTransparency false in

theorem twoSlots_endpoint (hρ : 0<D.ρ) {p q : Level} (hpq : p≤q) (T U : CompactTree X)
    (hT : clockOrdered p (shapeOf T).1 (shapeOf T).2) (hU : clockOrdered q (shapeOf U).1 (shapeOf U).2)
    (A : Multiset X) (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (hM : ∀ x∈M, ((twoSlots p q T U).plug (.leaf A)).labels.count x=1)
    (G : Configuration D.N → Outcome (Configuration D.N) (shapeOf T).1 → Outcome (Configuration D.N) (shapeOf U).1 → ℝ)
    (hF : ∀ ω y, F (readNames M ((twoSlots p q T U).sideSpinShape A) ((twoSlots p q T U).readPhysicalLeaf D A (ω,y))) =
      G ω.2 (slotOneRead D p q T U y) (slotTwoRead D p q T U y)) :
    namedTrialEndpoint D hρ M F ((twoSlots p q T U).plug (.leaf A)) =
      ∫ ω, ∫ τ, ∫ υ, G ω.2 τ υ ∂trialSlotKernel D q U ω ∂trialSlotKernel D p T ω ∂physicalLaw D := by
  let S := twoSlots p q T U
  let _ : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  let f := fun z : Outcome (Configuration D.N) (S.sideSpinShape A) => F (readNames M (S.sideSpinShape A) z)
  have hi : Integrable (f ∘ S.readPhysicalLeaf D A) (physicalLaw D ⊗ₘ S.trialSideKernel D) :=
    (Integrable.of_finite (μ := (physicalLaw D ⊗ₘ S.trialSideKernel D).map (S.readPhysicalLeaf D A)) (f := f)).comp_measurable
      (S.readPhysicalLeaf_measurable D A)
  rw [S.trialSide_endpoint D hρ A M F (twoSlots_clockOrdered hpq T U hT hU A) hM]
  change (∫ z, (f ∘ S.readPhysicalLeaf D A) z ∂_) = _
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (∫ y, F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,y))) ∂S.trialSideKernel D ω) = _
  refine (integral_congr_ae (.of_forall (hF ω))).trans ?_
  exact twoSlots_kernel_integral D p q T U ω (G ω.2)

end
end SKSharp.Heat.Spine
