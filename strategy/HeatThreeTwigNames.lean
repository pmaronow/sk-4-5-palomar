module
public import HeatSpineThreeSlots

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper Multiset
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Path

variable {X : Type} (D : Trial)

abbrev threeTwigs (p q u : Level) (a b c : X) : Spine X :=
  threeSlots p q u (CompactTree.twig a) (CompactTree.twig b) (CompactTree.twig c)

set_option backward.isDefEq.respectTransparency false in
theorem threeTwigs_named (hρ : 0<D.ρ) {p q u : Level} (hpq : p≤q) (hqu : q≤u) (a b c x : X)
    (M : Finset X) (ha : a∈M) (hb : b∈M) (hc : c∈M) (hx : x∈M)
    (hM : ∀ k∈M, ((threeTwigs p q u a b c).plug (CompactTree.twig x)).labels.count k=1)
    (F : Configuration D.N → Configuration D.N → Configuration D.N → Configuration D.N → ℝ) :
    namedTrialEndpoint D hρ M (fun v => F (readAssignment v x) (readAssignment v a) (readAssignment v b) (readAssignment v c))
      ((threeTwigs p q u a b c).plug (CompactTree.twig x)) =
      ∫ ω, ∫ τ, ∫ σ, ∫ υ, F ω.2 τ σ υ ∂draw D u ω ∂draw D q ω ∂draw D p ω ∂physicalLaw D := by
  let S := threeTwigs p q u a b c
  let A : Multiset X := {x}
  let J := fun v : Assignment (Configuration D.N) M => F (readAssignment v x) (readAssignment v a) (readAssignment v b) (readAssignment v c)
  have hN (k : X) (hk : k∈M) : (shapeLabels (S.sideSpinShape A)).count k≤1 := by
    rw [sideSpinShape_labels]
    exact (hM k hk).le
  have hRead (ω : Sample D) (y : SideOutcome D.N S) :
      J (readNames M (S.sideSpinShape A) (S.readPhysicalLeaf D A (ω,y))) = F ω.2 y.2.1.1 y.2.2.2.1.1 y.2.2.2.2.2.1.1 := by
    let z := S.readPhysicalLeaf D A (ω,y)
    have ha' : readAssignment (readNames M (S.sideSpinShape A) z) a = y.2.1.1 := by
      rw [read_mem _ ha]
      exact readName_of_occurs _ _ _ (hN a ha) (.inl (.inr (.inl (.inl ⟨mem_cons_self ..,rfl⟩))))
    have hb' : readAssignment (readNames M (S.sideSpinShape A) z) b = y.2.2.2.1.1 := by
      rw [read_mem _ hb]
      exact readName_of_occurs _ _ _ (hN b hb) (.inl (.inr (.inr (.inr (.inl (.inl ⟨mem_cons_self ..,rfl⟩))))))
    have hc' : readAssignment (readNames M (S.sideSpinShape A) z) c = y.2.2.2.2.2.1.1 := by
      rw [read_mem _ hc]
      exact readName_of_occurs _ _ _ (hN c hc) (.inl (.inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨mem_cons_self ..,rfl⟩))))))))
    have hx' := S.readPhysicalLeaf_pivot D A M x hx (mem_singleton_self x) (hM x hx) (ω,y)
    change J (readNames M (S.sideSpinShape A) z) = _
    unfold J
    rw [ha',hb',hc']
    rw [show readAssignment (readNames M (S.sideSpinShape A) z) x = ω.2 from hx']
  change namedTrialEndpoint D hρ M J (S.plug (.leaf A)) = _
  rw [threeSlots_endpoint D hρ hpq hqu (CompactTree.twig a) (CompactTree.twig b) (CompactTree.twig c)
    trivial trivial trivial A M J hM F hRead]
  simp_rw [trialSlot_twig]
  rfl

end
end SKSharp.Heat.Spine
