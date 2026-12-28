module
public import HeatSlotNames
public import HeatSlotGeometry

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal

variable {X : Type} (D : Trial)

set_option backward.isDefEq.respectTransparency false in
theorem slot_kernel_integral (p : Level) (T : CompactTree X) (S : Spine X) (ω : Sample D)
    (f : Outcome (Configuration D.N) (shapeOf T).1 → SideOutcome D.N S → ℝ) :
    (∫ y : SideOutcome D.N (slot p T S), f y.2.1.1 y.2.2 ∂(slot p T S).trialSideKernel D ω) =
      ∫ τ, ∫ σ, f τ σ ∂S.trialSideKernel D ω ∂trialSlotKernel D p T ω := by
  let L := forestShapeOf (.cons T .nil)
  let K := trialPathForest D p L.1 L.2
  let V := Kernel.const (Sample D) (Measure.dirac ())
  let J := S.trialSideKernel D
  let _ := forestOutcomeSingleton (S := Configuration D.N) L.1
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf T).1
  let _ : IsMarkovKernel K := trialPathForest_markov D p L.1 L.2
  let _ : IsMarkovKernel J := S.trialSideKernel_markov D
  let _ : IsMarkovKernel V := inferInstance
  change (∫ z, f z.2.1.1 z.2.2 ∂(V ×ₖ (K ×ₖ J)) ω) = _
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  rw [Kernel.prod_apply,integral_prod _ Integrable.of_finite]
  change _ = ∫ τ, (fun τ => ∫ σ, f τ σ ∂J ω) τ ∂(K.map Prod.fst) ω
  rw [Kernel.map_apply _ measurable_fst,integral_map measurable_fst.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  rfl

abbrev threeSlots (p q u : Level) (T U V : CompactTree X) : Spine X := slot p T (twoSlots q u U V)

private theorem threeSlots_clockOrdered {p q u : Level} (hpq : p≤q) (hqu : q≤u) (T U V : CompactTree X)
    (hT : clockOrdered p (shapeOf T).1 (shapeOf T).2) (hU : clockOrdered q (shapeOf U).1 (shapeOf U).2)
    (hV : clockOrdered u (shapeOf V).1 (shapeOf V).2) (A : Multiset X) :
    clockOrdered 0 (shapeOf ((threeSlots p q u T U V).plug (.leaf A))).1
      (shapeOf ((threeSlots p q u T U V).plug (.leaf A))).2 := by
  rw [clockOrdered_plug]
  exact ⟨⟨p.property.1,hpq,hqu,trivial⟩,⟨trivial,⟨hT,trivial⟩,trivial,⟨hU,trivial⟩,trivial,⟨hV,trivial⟩,trivial⟩,trivial⟩

abbrev slotHead (p : Level) (T : CompactTree X) (S : Spine X) (y : SideOutcome D.N (slot p T S)) :
    Outcome (Configuration D.N) (shapeOf T).1 := y.2.1.1

abbrev slotTail (p : Level) (T : CompactTree X) (S : Spine X) (y : SideOutcome D.N (slot p T S)) :
    SideOutcome D.N S := y.2.2

set_option backward.isDefEq.respectTransparency false in
theorem threeSlots_endpoint (hρ : 0<D.ρ) {p q u : Level} (hpq : p≤q) (hqu : q≤u) (T U V : CompactTree X)
    (hT : clockOrdered p (shapeOf T).1 (shapeOf T).2) (hU : clockOrdered q (shapeOf U).1 (shapeOf U).2)
    (hV : clockOrdered u (shapeOf V).1 (shapeOf V).2) (A : Multiset X) (M : Finset X)
    (F : Assignment (Configuration D.N) M → ℝ)
    (hM : ∀ x∈M, ((threeSlots p q u T U V).plug (.leaf A)).labels.count x=1)
    (G : Configuration D.N → Outcome (Configuration D.N) (shapeOf T).1 → Outcome (Configuration D.N) (shapeOf U).1 →
      Outcome (Configuration D.N) (shapeOf V).1 → ℝ)
    (hF : ∀ ω (y : SideOutcome D.N (threeSlots p q u T U V)),
      F (readNames M ((threeSlots p q u T U V).sideSpinShape A) ((threeSlots p q u T U V).readPhysicalLeaf D A (ω,y))) =
        G ω.2 (slotHead D p T (twoSlots q u U V) y)
          (slotOneRead D q u U V (slotTail D p T (twoSlots q u U V) y))
          (slotTwoRead D q u U V (slotTail D p T (twoSlots q u U V) y))) :
    namedTrialEndpoint D hρ M F ((threeSlots p q u T U V).plug (.leaf A)) =
      ∫ ω, ∫ τ, ∫ σ, ∫ υ, G ω.2 τ σ υ ∂trialSlotKernel D u V ω ∂trialSlotKernel D q U ω
        ∂trialSlotKernel D p T ω ∂physicalLaw D := by
  let S := threeSlots p q u T U V
  let _ : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  let f := fun z : Outcome (Configuration D.N) (S.sideSpinShape A) => F (readNames M (S.sideSpinShape A) z)
  have hi : Integrable (f ∘ S.readPhysicalLeaf D A) (physicalLaw D ⊗ₘ S.trialSideKernel D) :=
    (Integrable.of_finite (μ := (physicalLaw D ⊗ₘ S.trialSideKernel D).map (S.readPhysicalLeaf D A)) (f := f)).comp_measurable
      (S.readPhysicalLeaf_measurable D A)
  rw [S.trialSide_endpoint D hρ A M F (threeSlots_clockOrdered hpq hqu T U V hT hU hV A) hM]
  change (∫ z, (f ∘ S.readPhysicalLeaf D A) z ∂_) = _
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change (∫ y, F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,y))) ∂S.trialSideKernel D ω) = _
  refine (integral_congr_ae (.of_forall (hF ω))).trans ?_
  let H τ σ := G ω.2 τ (slotOneRead D q u U V σ) (slotTwoRead D q u U V σ)
  change (∫ y : SideOutcome D.N (slot p T (twoSlots q u U V)), H y.2.1.1 y.2.2
      ∂(slot p T (twoSlots q u U V)).trialSideKernel D ω) = _
  rw [slot_kernel_integral D p T (twoSlots q u U V) ω H]
  exact integral_congr_ae (.of_forall fun τ => twoSlots_kernel_integral D q u U V ω (G ω.2 τ))

end
end SKSharp.Heat.Spine
