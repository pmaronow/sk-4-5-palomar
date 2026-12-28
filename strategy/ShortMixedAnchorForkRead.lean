module
public import ShortMixedForkWeighted
public import ShortMixedTrimAnchorPick
public import ShortMixedAnchorReady

@[expose] public section

open MeasureTheory ProbabilityTheory Set Paper QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape SKSharp.Scalar Thermal
variable {X : Type} {n : ℕ}
local infixr:65 " +++ " => CompactForest.append

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem CompactTree.anchoredNamed_at_fork (D : AnisotropicSpinModel n) (μ : Paper.ParisiMeasure)
    (s : ℝ) (S : Spine X) (q : ClockLevel) (P : CompactForest X) (x : X) (hx : x∈CompactTree.forestLabels P)
    (hT : (S.plug (.fork q P)).forward 0) (hn : (S.plug (.fork q P)).labels.Nodup)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ z∈M,(S.plug (.fork q P)).labels.count z=1)
    (W : AnisotropicDisorderBrownianSample n → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration n (q:ℝ).toNNReal] W) {C : ℝ} (hB : ∀ ω,‖W ω‖≤C) :
    (S.plug (.fork q P)).anchoredNamed D μ s x M F W =
      ∫ y, W y.1*F (readNames M (S.continuationShape (.fork q P)) (S.readFork q P y)) ∂S.forkLaw D μ s q P := by
  obtain ⟨k,B,rfl⟩ := P.exists_indexedForest
  obtain ⟨j,hj⟩ := (mem_indexedForest_labels B x).mp hx
  obtain ⟨L,R,hP⟩ := Placement.index_cut B j
  have hn' : (B j).labels.Nodup := by
    have h := hn
    rw [Spine.plug_labels,hP,CompactTree.labels,Spine.append_labels,CompactTree.forestLabels] at h
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp (Multiset.nodup_add.mp h).2.1).2.1).1
  obtain ⟨A,hA,he,hxA,_⟩ := (B j).focus_of_nodup x hn' hj
  let Q := S.attach (.fork q L A.stem R)
  have hEq : S.plug (.fork q (indexedForest B))=Q.plug (.leaf A.terminal) := by
    rw [show Q=S.attach (.fork q L A.stem R) from rfl,Spine.attach_plug,hP,he]
    rfl
  have hFocus : (S.plug (.fork q (indexedForest B))).focus x=some ⟨Q,A.terminal⟩ := by
    rw [hEq]
    exact Q.focus_plug x A.terminal hxA (Q.omitsOutside_of_plug_nodup (.leaf A.terminal) (hEq ▸ hn) hxA)
  have hClock := (S.clockOrdered_plug 0 (.fork q (indexedForest B))).mp hT
  have hQ : S.cut 0≤q := hClock.2.2.1
  have hForward : (indexedForest B).forward q := hClock.2.2.2
  rw [hP] at hForward hM ⊢
  have hB' : (B j).forward q := by
    apply ((Spine.forestClockOrdered_shape_append q L (.cons (B j) R)).mp hForward).2.1
  have hA' : A.stem.ordered q := (A.stem.clockOrdered_plug q (.leaf A.terminal)).mp (he ▸ hB') |>.1
  have he' : (S.plug (.fork q (L +++ .cons (B j) R))).focus x=some ⟨Q,A.terminal⟩ := hP ▸ hFocus
  rw [CompactTree.anchoredNamed,he',Option.elim_some]
  have hM' : ∀ z∈M,(S.plug (.fork q (L +++ .cons (A.stem.plug (.leaf A.terminal)) R))).labels.count z=1 :=
    he ▸ hM
  let eval (U : CompactTree X) :=
    ∫ y, W y.1*F (readNames M (S.continuationShape (.fork q (L +++ .cons U R))) (S.readFork q (L +++ .cons U R) y))
      ∂S.forkLaw D μ s q (L +++ .cons U R)
  have hv := S.anchoredNamed_forkLaw D μ s A.stem q L R A.terminal hClock.1 hQ hA' M F W hW hB hM'
  exact hv.trans (congrArg eval he.symm)

end
end SKSharp.Heat
