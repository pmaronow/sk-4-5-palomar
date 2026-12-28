module
public import EnergySpineEndpoint
public import HeatChartSquare

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal

variable {X : Type} (D : Trial)

def readPhysicalLeaf (S : Spine X) (A : Multiset X) :
    Sample D × SideOutcome D.N S → Outcome (Configuration D.N) (S.sideSpinShape A) :=
  fun y => (y.2,y.1.2,())

theorem readPhysicalLeaf_measurable (S : Spine X) (A : Multiset X) : Measurable (S.readPhysicalLeaf D A) :=
  measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_const)

set_option backward.isDefEq.respectTransparency false in
theorem trialSide_named_integral (hρ : 0 < D.ρ) (S : Spine X) (hS : S.ordered 0) (hSide : S.sideOrdered)
    (A : Multiset X) (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (hM : ∀ x∈M, (S.plug (.leaf A)).labels.count x=1) :
    let T := shapeOf (S.plug (.leaf A))
    (∫ σ, F (readNames M T.1 σ) ∂spinLaw (trialCompleted D hρ) D.profile.val D.s T.1 T.2) =
      ∫ y, F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A y)) ∂(physicalLaw D ⊗ₘ S.trialSideKernel D) := by
  let _ := S.trialSideKernel_markov D
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  let f := fun z => F (readNames M (S.sideSpinShape A) z)
  have hf : Measurable f := measurable_of_finite _
  dsimp only
  rw [S.namedSideSpin_integral (trialCompleted D hρ) D.profile.val D.s hS A M F hM]
  have h := S.trialSideSpinLaw_compression D hρ (S.trialSideKernel D)
    (.of_forall (S.trialSideKernel_completed D hρ hSide))
  change (∫ y, (f ∘ S.readSideSpin A) y ∂S.sideSpinLaw (trialCompleted D hρ) D.profile.val D.s) =
    ∫ y, (f ∘ S.readPhysicalLeaf D A) y ∂(physicalLaw D ⊗ₘ S.trialSideKernel D)
  rw [← h,integral_map ((measurable_standardSKMarkedCompression (n := D.N)).prodMap measurable_id).aemeasurable
    (hf.comp (S.readPhysicalLeaf_measurable D A)).aestronglyMeasurable]
  rfl

theorem trialSide_endpoint (hρ : 0 < D.ρ) (S : Spine X) (A : Multiset X)
    (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (hClock : clockOrdered 0 (shapeOf (S.plug (.leaf A))).1 (shapeOf (S.plug (.leaf A))).2)
    (hM : ∀ x∈M, (S.plug (.leaf A)).labels.count x=1) :
    namedTrialEndpoint D hρ M F (S.plug (.leaf A)) =
      ∫ y, F (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A y)) ∂(physicalLaw D ⊗ₘ S.trialSideKernel D) := by
  let T := shapeOf (S.plug (.leaf A))
  have hs := (S.clockOrdered_plug 0 (.leaf A)).mp hClock
  unfold namedTrialEndpoint endpointValue
  dsimp only
  rw [clip_eq _ _ _ hClock,mapClocks_id]
  exact S.trialSide_named_integral D hρ hs.1 hs.2.1 A M F hM

set_option backward.isDefEq.respectTransparency false in
theorem readPhysicalLeaf_side (S : Spine X) (A : Multiset X) (M : Finset X)
    (x : X) (hx : x∈M) (hS : x∈S.labels) (hc : (S.plug (.leaf A)).labels.count x=1)
    (z : Sample D × SideOutcome D.N S) :
    readAssignment (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A z)) x = S.readSide z.2 x := by
  rw [read_mem _ hx]
  have hcnt : (shapeLabels (S.sideSpinShape A)).count x≤1 := by rw [sideSpinShape_labels,hc]
  have hmem : x ∈ shapeLabels (.fork S.sideShape) := by simpa only [shapeLabels,sideShape_labels] using hS
  exact readName_leftChild _ _ _ x hmem hcnt

set_option backward.isDefEq.respectTransparency false in
theorem readPhysicalLeaf_pivot (S : Spine X) (A : Multiset X) (M : Finset X)
    (x : X) (hx : x∈M) (hS : x∈A) (hc : (S.plug (.leaf A)).labels.count x=1)
    (z : Sample D × SideOutcome D.N S) :
    readAssignment (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A z)) x = z.1.2 := by
  rw [read_mem _ hx]
  have hcnt : (shapeLabels (S.sideSpinShape A)).count x≤1 := by rw [sideSpinShape_labels,hc]
  exact readName_of_occurs _ _ _ hcnt (.inr (.inl ⟨hS,rfl⟩))

end
end SKSharp.Heat.Spine
