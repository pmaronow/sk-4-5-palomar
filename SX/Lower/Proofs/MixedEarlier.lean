module
public import SX.Lower.Statements.Mixed
import ShortMixedJointFork
import ShortMixedAnchorForkRead
import EnergySpineNamedPlacement
import EnergyForestTrialMarginal
import EnergyMixedRead
import PathPartner
import PlacementWindow
import ShortThermalLaterGate
import KSpineRetainedLocality
import EnergySpineStemKernel
import ShortMixedAnchorPriceRead
import HeatFarNormal

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal InnerProductSpace
open Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Heat.Sites
open SKSharp.Scalar SKSharp.Thermal

noncomputable section

private theorem test_congr {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) :
    ∀ (s : History.Word) (x : ℝ) (w w' : JointName s.length → Configuration X.D.N),
      (∀ k b, w (some k, b) = w' (some k, b)) → X.test s x w = X.test s x w'
  | [], _, _, _, _ => rfl
  | e :: s, x, w, w', h => by
    have ih := test_congr X s x (SKSharp.Low.Sample.prev w) (SKSharp.Low.Sample.prev w')
      (fun k b => h _ b)
    simp only [SKSharp.Low.Sample.test, SKSharp.Low.Sample.extend]
    rw [ih, h, h]

mutual
  private theorem clockOrd_tree {X : Type} (q : ClockLevel) : (T : CompactTree X) → T.orderedForks →
      (∀ r cs, T = .fork r cs → q ≤ r) →
        CompactShape.clockOrdered q (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
    | .leaf A, _, _ => by
      simp [CompactShape.shapeOf, CompactShape.clockOrdered]
    | .fork r cs, h, hr => by
      simp only [CompactShape.shapeOf, CompactShape.clockOrdered]
      exact ⟨hr r cs rfl, clockOrd_forest r cs h⟩

  private theorem clockOrd_forest {X : Type} (q : ClockLevel) : (cs : CompactForest X) →
      CompactTree.orderedForest q cs →
      CompactShape.forestClockOrdered q (CompactShape.forestShapeOf cs).1
        (CompactShape.forestShapeOf cs).2
    | .nil, _ => by
      simp [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
    | .cons t ts, h => by
      obtain ⟨h1, h2, h3⟩ := h
      simp only [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
      exact ⟨clockOrd_tree q t h2 (fun r cs e => (h1 r cs e).le), clockOrd_forest q ts h3⟩
end

private theorem ordered_forward_zero {X : Type} (T : CompactTree X) (h : T.orderedForks) :
    T.forward 0 :=
  clockOrd_tree 0 T h (fun r _ _ => by simp)

private theorem sep_of_notMem_left {X : Type} (x y : X) :
    (cs : CompactForest X) → x ∉ CompactTree.forestLabels cs → separatedAtFork x y cs
  | .nil, _ => trivial
  | .cons t ts, h => by
    simp only [CompactTree.forestLabels, Multiset.mem_add, not_or] at h
    exact ⟨fun h' => h.1 h'.1, sep_of_notMem_left x y ts h.2⟩

private theorem sep_of_notMem_right {X : Type} (x y : X) :
    (cs : CompactForest X) → y ∉ CompactTree.forestLabels cs → separatedAtFork x y cs
  | .nil, _ => trivial
  | .cons t ts, h => by
    simp only [CompactTree.forestLabels, Multiset.mem_add, not_or] at h
    exact ⟨fun h' => h.1 h'.2, sep_of_notMem_right x y ts h.2⟩

private theorem sep_append {X : Type} (x y : X) :
    (l m : CompactForest X) → separatedAtFork x y l → separatedAtFork x y m →
      separatedAtFork x y (l.append m)
  | .nil, _, _, hm => hm
  | .cons _ ts, m, hl, hm => ⟨hl.1, sep_append x y ts m hl.2 hm⟩

private theorem forest_labels {X : Type} (P : CompactForest X) :
    forestShapeLabels (forestShapeOf P).1 = forestLabels P := by
  rw [← labels_realizeForest _ (forestShapeOf P).2, realize_forestShapeOf]

private theorem fork_shared_ge {X : Type} (S : Spine X) (p : ClockLevel) (Dp : CompactForest X)
    (hT : (S.plug (.fork p Dp)).forward 0) (hn : (S.plug (.fork p Dp)).labels.Nodup)
    {x y : X} (hx : x ∈ forestLabels Dp) (hy : y ∈ forestLabels Dp) :
    p ≤ (S.plug (.fork p Dp)).sharedLevel x y := by
  have hy' : y ∈ (CompactTree.fork p Dp).labels := hy
  have hx' : x ∈ (CompactTree.fork p Dp).labels := hx
  rw [Spine.sharedLevel_plug S (.fork p Dp) x y hx' hy'
    (S.omitsOutside_of_plug_nodup (.fork p Dp) hn hy')]
  have h := (S.clockOrdered_plug 0 (.fork p Dp)).mp hT
  exact Spine.sharedLevelForest_ge_clock x y p Dp h.2.2.2

private theorem shareLeaf_append {X : Type} (x y : X) (t : CompactTree X)
    (ht : t.shareLeaf x y) :
    (l r : CompactForest X) → CompactTree.shareLeafForest x y (l.append (.cons t r))
  | .nil, _ => Or.inl ht
  | .cons _ ts, r => Or.inr (shareLeaf_append x y t ht ts r)

private theorem shareLeaf_terminal {X : Type} (x y : X) (A : Multiset X) (hx : x ∈ A)
    (hy : y ∈ A) : (Q : Spine X) → (Q.plug (.leaf A)).shareLeaf x y
  | .hole => ⟨hx, hy⟩
  | .fork _ l s r => shareLeaf_append x y _ (shareLeaf_terminal x y A hx hy s) l r

private theorem readSideName_left (D : Trial) {X : Type} (a : Level) (L R : CompactForest X)
    (S : Spine X) (v : Spine.SideOutcome D.N (.fork a L S R)) (x : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf L).1)
    (hc : (forestShapeLabels (Spine.fork a L S R).sideShape).count x ≤ 1) :
    Spine.readSideName D (.fork a L S R) v x =
      forestReadName (Configuration D.N) (forestShapeOf L).1 x v.1 := by
  have hL : (forestShapeLabels (forestShapeOf L).1).count x ≤ 1 := by
    simp only [Spine.sideShape, forestShapeLabels, shapeLabels, Multiset.count_add] at hc
    omega
  obtain ⟨σ, hσ⟩ := occursForest_exists x (forestShapeOf L).1 v.1 hx
  exact (readName_of_occurs (.fork (Spine.fork a L S R).sideShape) v x hc (.inl hσ)).trans
    (readName_of_occurs (.fork (forestShapeOf L).1) v.1 x hL hσ).symm

private theorem readSideName_right (D : Trial) {X : Type} (a : Level) (L R : CompactForest X)
    (S : Spine X) (v : Spine.SideOutcome D.N (.fork a L S R)) (x : X)
    (hx : x ∈ forestShapeLabels (forestShapeOf R).1)
    (hc : (forestShapeLabels (Spine.fork a L S R).sideShape).count x ≤ 1) :
    Spine.readSideName D (.fork a L S R) v x =
      forestReadName (Configuration D.N) (forestShapeOf R).1 x v.2.1 := by
  have hR : (forestShapeLabels (forestShapeOf R).1).count x ≤ 1 := by
    simp only [Spine.sideShape, forestShapeLabels, shapeLabels, Multiset.count_add] at hc
    omega
  obtain ⟨σ, hσ⟩ := occursForest_exists x (forestShapeOf R).1 v.2.1 hx
  exact (readName_of_occurs (.fork (Spine.fork a L S R).sideShape) v x hc (.inr (.inl hσ))).trans
    (readName_of_occurs (.fork (forestShapeOf R).1) v.2.1 x hR hσ).symm

private theorem readSideName_next (D : Trial) {X : Type} (a : Level) (L R : CompactForest X)
    (S : Spine X) (v : Spine.SideOutcome D.N (.fork a L S R)) (x : X)
    (hx : x ∈ forestShapeLabels S.sideShape)
    (hc : (forestShapeLabels (Spine.fork a L S R).sideShape).count x ≤ 1) :
    Spine.readSideName D (.fork a L S R) v x = Spine.readSideName D S v.2.2 x := by
  have hS : (forestShapeLabels S.sideShape).count x ≤ 1 := by
    simp only [Spine.sideShape, forestShapeLabels, shapeLabels, Multiset.count_add] at hc
    omega
  obtain ⟨σ, hσ⟩ := occursForest_exists x S.sideShape v.2.2 hx
  exact (readName_of_occurs (.fork (Spine.fork a L S R).sideShape) v x hc (.inr (.inr hσ))).trans
    (readName_of_occurs (.fork S.sideShape) v.2.2 x hS hσ).symm

private theorem side_count {X : Type} (Q : Spine X) (A : Multiset X)
    (hn : (Q.plug (.leaf A)).labels.Nodup) (y : X) :
    (forestShapeLabels Q.sideShape).count y ≤ 1 := by
  rw [Spine.sideShape_labels]
  have h := hn
  rw [Spine.plug_labels] at h
  exact Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_add.mp h).1 y

private theorem side_marginal (D : Trial) (hρ : 0 < D.ρ) {X : Type} (A : Multiset X) (x y : X)
    (hx : x ∈ A) (Q : Spine X) (hy : y ∈ Q.labels) (hn : (Q.plug (.leaf A)).labels.Nodup)
    (hQ : Q.sideOrdered) :
    ∀ᵐ ω ∂Path.law D, (Q.trialSideKernel D ω).map (fun v => Spine.readSideName D Q v y) =
      Path.draw D ((Q.plug (.leaf A)).sharedLevel x y) ω := by
  induction Q with
  | hole => exact absurd hy (by simp [Spine.labels])
  | fork q l s r ih =>
    have hc := side_count (.fork q l s r) A hn y
    have hn' := hn
    simp only [Spine.plug, CompactTree.labels, Spine.append_labels, CompactTree.forestLabels,
      Multiset.nodup_add] at hn'
    have hxs : x ∈ (s.plug (.leaf A)).labels := s.mem_plug (.leaf A) hx
    have hxl : x ∉ forestLabels l := fun h => Multiset.disjoint_left.mp hn'.2.2 h
      (Multiset.mem_add.mpr (Or.inl hxs))
    have hxr : x ∉ forestLabels r := fun h => Multiset.disjoint_left.mp hn'.2.1.2.2 hxs h
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf l).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf r).1
    let _ := forestOutcomeSingleton (S := Configuration D.N) s.sideShape
    let _ := trialPathForest_markov D q (forestShapeOf l).1 (forestShapeOf l).2
    let _ := trialPathForest_markov D q (forestShapeOf r).1 (forestShapeOf r).2
    let _ := s.trialSideKernel_markov D
    simp only [Spine.labels, Multiset.mem_add] at hy
    rcases hy with (hyl | hys) | hyr
    ·
      have hyN : y ∉ (s.plug (.leaf A)).labels := fun h => Multiset.disjoint_left.mp hn'.2.2 hyl
        (Multiset.mem_add.mpr (Or.inl h))
      have hlev : ((Spine.fork q l s r).plug (.leaf A)).sharedLevel x y = q := by
        apply Thermal.sharedLevel_forest_separate
        exact sep_append x y l _ (sep_of_notMem_left x y l hxl)
          ⟨fun h => hyN h.2, sep_of_notMem_left x y r hxr⟩
      rw [hlev]
      have hyl' : y ∈ forestShapeLabels (forestShapeOf l).1 := by rwa [forest_labels]
      have hcl : (forestShapeLabels (forestShapeOf l).1).count y = 1 := by
        apply le_antisymm _ (Multiset.one_le_count_iff_mem.mpr hyl')
        simp only [Spine.sideShape, forestShapeLabels, shapeLabels, Multiset.count_add] at hc
        omega
      filter_upwards [trialPathForest_readName_marginal D hρ q (forestShapeOf l).1
        (forestShapeOf l).2 hQ.1 y hcl] with ω hω
      rw [← hω]
      change ((trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ×ₖ
        (trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ×ₖ s.trialSideKernel D)) ω).map
          (fun v => Spine.readSideName D (.fork q l s r) v y) = _
      rw [Kernel.prod_apply]
      have hf : (fun v => Spine.readSideName D (.fork q l s r) v y) =
          (fun u => forestReadName (Configuration D.N) (forestShapeOf l).1 y u) ∘ Prod.fst := by
        funext v
        exact readSideName_left D q l r s v y hyl' hc
      have hm := Measure.map_map
        (μ := (trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ω).prod
          ((trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ×ₖ s.trialSideKernel D) ω))
        (measurable_of_finite (fun u => forestReadName (Configuration D.N) (forestShapeOf l).1 y u))
        measurable_fst
      rw [hf]
      refine hm.symm.trans ?_
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    ·
      have hys' : y ∈ (s.plug (.leaf A)).labels := by
        rw [Spine.plug_labels]
        exact Multiset.mem_add.mpr (Or.inl hys)
      have hyl : y ∉ forestLabels l := fun h => Multiset.disjoint_left.mp hn'.2.2 h
        (Multiset.mem_add.mpr (Or.inl hys'))
      have hyr : y ∉ forestLabels r := fun h => Multiset.disjoint_left.mp hn'.2.1.2.2 hys' h
      have hlev : ((Spine.fork q l s r).plug (.leaf A)).sharedLevel x y =
          (s.plug (.leaf A)).sharedLevel x y :=
        Spine.sharedLevel_plug (Spine.fork q l .hole r) (s.plug (.leaf A)) x y hxs hys'
          ⟨hyl, trivial, hyr⟩
      rw [hlev]
      have hysS : y ∈ forestShapeLabels s.sideShape := by rwa [Spine.sideShape_labels]
      filter_upwards [ih hys hn'.2.1.1 hQ.2.2] with ω hω
      rw [← hω]
      change ((trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ×ₖ
        (trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ×ₖ s.trialSideKernel D)) ω).map
          (fun v => Spine.readSideName D (.fork q l s r) v y) = _
      rw [Kernel.prod_apply, Kernel.prod_apply]
      have hf : (fun v => Spine.readSideName D (.fork q l s r) v y) =
          ((fun u => Spine.readSideName D s u y) ∘ Prod.snd) ∘ Prod.snd := by
        funext v
        exact readSideName_next D q l r s v y hysS hc
      have hm1 := Measure.map_map
        (μ := (trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ω).prod
          ((trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ω).prod
            (s.trialSideKernel D ω)))
        ((measurable_of_finite (fun u => Spine.readSideName D s u y)).comp measurable_snd)
        measurable_snd
      have hm2 := Measure.map_map
        (μ := (trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ω).prod
            (s.trialSideKernel D ω))
        (measurable_of_finite (fun u => Spine.readSideName D s u y)) measurable_snd
      rw [hf]
      refine hm1.symm.trans ?_
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      refine hm2.symm.trans ?_
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    ·
      have hyN : y ∉ (s.plug (.leaf A)).labels := fun h => Multiset.disjoint_left.mp hn'.2.1.2.2 h hyr
      have hlev : ((Spine.fork q l s r).plug (.leaf A)).sharedLevel x y = q := by
        apply Thermal.sharedLevel_forest_separate
        exact sep_append x y l _ (sep_of_notMem_left x y l hxl)
          ⟨fun h => hyN h.2, sep_of_notMem_left x y r hxr⟩
      rw [hlev]
      have hyr' : y ∈ forestShapeLabels (forestShapeOf r).1 := by rwa [forest_labels]
      have hcr : (forestShapeLabels (forestShapeOf r).1).count y = 1 := by
        apply le_antisymm _ (Multiset.one_le_count_iff_mem.mpr hyr')
        simp only [Spine.sideShape, forestShapeLabels, shapeLabels, Multiset.count_add] at hc
        omega
      filter_upwards [trialPathForest_readName_marginal D hρ q (forestShapeOf r).1
        (forestShapeOf r).2 hQ.2.1 y hcr] with ω hω
      rw [← hω]
      change ((trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ×ₖ
        (trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ×ₖ s.trialSideKernel D)) ω).map
          (fun v => Spine.readSideName D (.fork q l s r) v y) = _
      rw [Kernel.prod_apply, Kernel.prod_apply]
      have hf : (fun v => Spine.readSideName D (.fork q l s r) v y) =
          ((fun u => forestReadName (Configuration D.N) (forestShapeOf r).1 y u) ∘ Prod.fst) ∘
            Prod.snd := by
        funext v
        exact readSideName_right D q l r s v y hyr' hc
      have hm1 := Measure.map_map
        (μ := (trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ω).prod
          ((trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ω).prod
            (s.trialSideKernel D ω)))
        ((measurable_of_finite
          (fun u => forestReadName (Configuration D.N) (forestShapeOf r).1 y u)).comp measurable_fst)
        measurable_snd
      have hm2 := Measure.map_map
        (μ := (trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ω).prod
            (s.trialSideKernel D ω))
        (measurable_of_finite (fun u => forestReadName (Configuration D.N) (forestShapeOf r).1 y u))
        measurable_fst
      rw [hf]
      refine hm1.symm.trans ?_
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      refine hm2.symm.trans ?_
      rw [Measure.map_fst_prod, measure_univ, one_smul]

section Anchored

variable {O : Type}
local instance : DecidableEq (Name O) := Classical.decEq _

private abbrev aRead (D : Trial) (Q : Spine (Name O)) (A : Multiset (Name O))
    (M : Finset (Name O)) :=
  fun v : AnchoredOutcome D Q => readNames M (Q.sideSpinShape A) (Q.readSideSpin A v)

private abbrev fRead (D : Trial) (S : Spine (Name O)) (p : Level) (Dp : CompactForest (Name O))
    (M : Finset (Name O)) :=
  fun v : Spine.ForkSample D.N S Dp =>
    readNames M (S.continuationShape (.fork p Dp)) (S.readFork p Dp v)

private theorem measurable_aRead (D : Trial) (Q : Spine (Name O)) (A : Multiset (Name O))
    (M : Finset (Name O)) : Measurable (aRead D Q A M) := by
  let _ := outcomeSingleton (S := Configuration D.N) (Q.sideSpinShape A)
  exact (measurable_of_finite (readNames M (Q.sideSpinShape A) :
    Outcome (Configuration D.N) _ → _)).comp (Q.readSideSpin_measurable A)

private theorem measurable_fRead (D : Trial) (S : Spine (Name O)) (p : Level)
    (Dp : CompactForest (Name O)) (M : Finset (Name O)) : Measurable (fRead D S p Dp M) := by
  let _ := outcomeSingleton (S := Configuration D.N) (S.continuationShape (.fork p Dp))
  exact (measurable_of_finite (readNames M (S.continuationShape (.fork p Dp)) :
    Outcome (Configuration D.N) _ → _)).comp (S.readFork_measurable p Dp)

private theorem anchor_eval (D : Trial) (ht : 0 < D.ρ) (Q : Spine (Name O))
    (A : Multiset (Name O)) (a : Name O) (ha : a ∈ A) (hn : (Q.plug (.leaf A)).labels.Nodup)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ (Q.plug (.leaf A)).labels)
    (F : Assignment (Configuration D.N) M → ℝ) (W : AnisotropicDisorderBrownianSample D.N → ℝ)
    (hW : Measurable W) {K : ℝ} (hb : ∀ ω, ‖W ω‖ ≤ K) :
    (Q.plug (.leaf A)).anchoredNamed (trialCompleted D ht) D.profile.val D.s a M F W =
      ∫ v, W v.1.1 * F (aRead D Q A M v) ∂anchoredLaw D ht Q := by
  have hf := Q.focus_plug a A ha (Q.omitsOutside_of_plug_nodup (.leaf A) hn ha)
  have hc (x : Name O) (hx : x ∈ M) : (Q.plug (.leaf A)).labels.count x = 1 :=
    Multiset.count_eq_one_of_mem hn (hM x hx)
  rw [CompactTree.anchoredNamed, hf, Option.elim_some]
  exact Q.anchoredNamed_sideLaw (trialCompleted D ht) D.profile.val D.s A M F W hW hb hc

private def readIndicator {V : Type} (a v : V) : ℝ :=
  if v = a then 1 else 0

private theorem integrate_finite_read {Ω E V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype V] [MeasurableSingletonClass V] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → E) (read : Ω → V) (hm : Measurable read) (H : E → V → ℝ)
    (hH : ∀ a, Measurable (fun z => H (path z) a)) {K : ℝ} (hK : ∀ z a, ‖H (path z) a‖ ≤ K) :
    (∫ z, H (path z) (read z) ∂μ) =
      ∑ a, ∫ z, H (path z) a * readIndicator a (read z) ∂μ := by
  let f (a : V) (z : Ω) := H (path z) a * readIndicator a (read z)
  have hi (a : V) : Integrable (f a) μ := by
    refine Integrable.of_bound ((hH a).mul (show Measurable (fun z => readIndicator a (read z)) from
      Measurable.ite (hm (measurableSet_singleton a)) measurable_const measurable_const)).aestronglyMeasurable
      K (.of_forall (fun z => ?_))
    by_cases he : read z = a
    · simpa [f, readIndicator, he] using hK z a
    · simpa [f, readIndicator, he] using (norm_nonneg (H (path z) a)).trans (hK z a)
  have he (z : Ω) : H (path z) (read z) = ∑ a, f a z := by
    rw [Finset.sum_eq_single (read z)]
    · simp [f, readIndicator]
    · intro a _ ha
      simp [f, readIndicator, ha.symm]
    · simp
  simp_rw [he]
  exact integral_finsetSum _ (fun a _ => hi a)

private theorem anchor_fork_integral (D : Trial) (ht : 0 < D.ρ) (T : CompactTree (Name O))
    (Q : Spine (Name O)) (A : Multiset (Name O)) (a : Name O) (hTQ : T = Q.plug (.leaf A))
    (ha : a ∈ A) (S : Spine (Name O)) (p : Level) (Dp : CompactForest (Name O))
    (hTS : T = S.plug (.fork p Dp)) (haD : a ∈ forestLabels Dp)
    (hT : T.forward 0) (hn : T.labels.Nodup)
    (M : Finset (Name O)) (hM : ∀ x ∈ M, x ∈ T.labels)
    (H : AnisotropicDisorderBrownianSample D.N → Assignment (Configuration D.N) M → ℝ)
    (hH : ∀ a, Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => H ω a))
    {K : ℝ} (hK : ∀ ω a, ‖H ω a‖ ≤ K) :
    (∫ v, H v.1.1 (aRead D Q A M v) ∂anchoredLaw D ht Q) =
      ∫ v, H v.1 (fRead D S p Dp M v) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p Dp := by
  let _ := anchoredLaw_probability D ht Q
  let _ := S.forkLaw_probability (trialCompleted D ht) D.profile.val D.s p Dp
  have hHm (a : Assignment (Configuration D.N) M) : Measurable (fun ω => H ω a) :=
    (hH a).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl
  have hmA : Measurable (fun v : AnchoredOutcome D Q => v.1.1) := measurable_fst.fst
  have hmF : Measurable (fun v : Spine.ForkSample D.N S Dp => v.1) := measurable_fst
  rw [integrate_finite_read (anchoredLaw D ht Q) _ _ (measurable_aRead D Q A M) H
      (fun a => (hHm a).comp hmA) (fun v a => hK v.1.1 a),
    integrate_finite_read (S.forkLaw (trialCompleted D ht) D.profile.val D.s p Dp)
      _ _ (measurable_fRead D S p Dp M) H (fun a => (hHm a).comp hmF) (fun v a => hK v.1 a)]
  apply Finset.sum_congr rfl
  intro b _
  let f := readIndicator b
  have hc (x : Name O) (hx : x ∈ M) : (S.plug (.fork p Dp)).labels.count x = 1 :=
    hTS ▸ Multiset.count_eq_one_of_mem hn (hM x hx)
  change (∫ v, H v.1.1 b * f (aRead D Q A M v) ∂anchoredLaw D ht Q) =
    ∫ v, H v.1 b * f (fRead D S p Dp M v) ∂S.forkLaw (trialCompleted D ht) D.profile.val D.s p Dp
  rw [← anchor_eval D ht Q A a ha (hTQ ▸ hn) M (fun x hx => hTQ ▸ hM x hx) f _ (hHm b)
    (fun ω => hK ω b), ← hTQ, hTS]
  exact CompactTree.anchoredNamed_at_fork (trialCompleted D ht) D.profile.val D.s
    S p Dp a haD (hTS ▸ hT) (hTS ▸ hn) M f hc _ (hH b) (fun ω => hK ω b)

private theorem read_a (D : Trial) (Q : Spine (Name O)) (A : Multiset (Name O))
    {M : Finset (Name O)} (v : AnchoredOutcome D Q) {x : Name O} (hx : x ∈ M) :
    readAssignment (aRead D Q A M v) x = anchoredSpins D Q A v x := read_mem _ hx

private theorem read_terminal (D : Trial) (Q : Spine (Name O)) (A : Multiset (Name O))
    (hn : (Q.plug (.leaf A)).labels.Nodup) (v : AnchoredOutcome D Q) {x : Name O} (hx : x ∈ A) :
    anchoredSpins D Q A v x = v.1.2 := by
  exact readName_of_occurs (Q.sideSpinShape A) (Q.readSideSpin A v) x
    (by rw [Q.sideSpinShape_labels A]; exact Multiset.nodup_iff_count_le_one.mp hn x)
    (.inr (.inl ⟨hx, rfl⟩))

private theorem read_side (D : Trial) (Q : Spine (Name O)) (A : Multiset (Name O))
    (hn : (Q.plug (.leaf A)).labels.Nodup) (v : AnchoredOutcome D Q) {y : Name O}
    (hy : y ∈ Q.labels) :
    anchoredSpins D Q A v y = Spine.readSideName D Q v.2 y := by
  have hyS : y ∈ forestShapeLabels Q.sideShape := by rwa [Spine.sideShape_labels]
  obtain ⟨s, hs⟩ := occursForest_exists y Q.sideShape v.2 hyS
  exact (readName_of_occurs (Q.sideSpinShape A) (Q.readSideSpin A v) y
    (by rw [Q.sideSpinShape_labels A]; exact Multiset.nodup_iff_count_le_one.mp hn y)
    (.inl hs)).trans
    (readName_of_occurs (.fork Q.sideShape) v.2 y (side_count Q A hn y) hs).symm

private theorem read_f_active (D : Trial) (S : Spine (Name O)) (p : Level)
    (Dp : CompactForest (Name O)) (hn : (S.plug (.fork p Dp)).labels.Nodup) {M : Finset (Name O)}
    (v : Spine.ForkSample D.N S Dp) {x : Name O} (hx : x ∈ M) (hF : x ∈ forestLabels Dp) :
    readAssignment (fRead D S p Dp M v) x =
      forestReadName (Configuration D.N) (forestShapeOf Dp).1 x v.2.2 := by
  rw [read_mem _ hx]
  exact S.readPhysicalFork_activeName D p Dp x (by rwa [forest_labels])
    (Multiset.nodup_iff_count_le_one.mp hn x)
    (standardSKMarkedCompression (v.1, default), v.2)

private theorem read_f_side (D : Trial) (S : Spine (Name O)) (p : Level)
    (Dp : CompactForest (Name O)) (hn : (S.plug (.fork p Dp)).labels.Nodup) {M : Finset (Name O)}
    (v : Spine.ForkSample D.N S Dp) {x : Name O} (hx : x ∈ M) (hS : x ∈ S.labels) :
    readAssignment (fRead D S p Dp M v) x = Spine.readSideName D S v.2.1 x := by
  rw [read_mem _ hx]
  exact S.readPhysicalFork_sideName D p Dp x (by rwa [Spine.sideShape_labels])
    (Multiset.nodup_iff_count_le_one.mp hn x)
    (standardSKMarkedCompression (v.1, default), v.2)

end Anchored

section Predictor

variable (D : Trial) (ht : 0 < D.ρ) (p : Level)

private theorem overlap_abs (σ τ : Configuration D.N) : |overlap D.N σ τ| ≤ 1 := by
  rw [← Path.spin_overlap D]
  exact (abs_real_inner_le_norm _ _).trans (by rw [Path.unitSpin_norm, Path.unitSpin_norm, one_mul])

private theorem overlap_symm (σ τ : Configuration D.N) : overlap D.N σ τ = overlap D.N τ σ := by
  rw [← Path.spin_overlap D, ← Path.spin_overlap D, real_inner_comm]

private theorem anchorPredictor_adapted :
    Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (anchorPredictor D ht p) :=
  (nativePairRead_measurable D ht p _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val p)

private def mRead (ω : AnisotropicDisorderBrownianSample D.N) (τ : Configuration D.N) : ℝ :=
  nativePairRead D ht p (fun s => overlap D.N τ s.1)
    (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω)

private theorem mRead_adapted (τ : Configuration D.N) :
    Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (fun ω => mRead D ht p ω τ) :=
  (nativePairRead_measurable D ht p _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val p)

private theorem mRead_measurable (τ : Configuration D.N) : Measurable (fun ω => mRead D ht p ω τ) :=
  (mRead_adapted D ht p τ).mono ((anisotropicBrownianFiltration D.N).le _) le_rfl

private theorem mRead_bound (ω : AnisotropicDisorderBrownianSample D.N) (τ : Configuration D.N) :
    ‖mRead D ht p ω τ‖ ≤ 1 := by
  let _ : IsMarkovKernel (nativeTerminal D ht p) := inferInstance
  have h := norm_integral_le_of_norm_le_const
    (μ := (nativeTerminal D ht p ×ₖ nativeTerminal D ht p)
      (anisotropicNativeObservation (trialCompleted D ht) D.profile.val p ω))
    (f := fun s : Path.PairSpin D => overlap D.N τ s.1) (C := 1)
    (.of_forall fun s => by rw [Real.norm_eq_abs]; exact overlap_abs D τ s.1)
  simpa only [mRead, nativePairRead, probReal_univ, mul_one] using h

private theorem mRead_ae : ∀ᵐ z ∂trialNativeLaw D ht, ∀ τ,
    mRead D ht p z.1 τ =
      pathPairRead D p (fun s => overlap D.N τ s.1) (standardSKMarkedCompression z) := by
  rw [ae_all_iff]
  intro τ
  filter_upwards [nativePairRead_path_ae D ht p (fun s => overlap D.N τ s.1)] with z hz
  exact hz

include ht in
private theorem pathRead_x : ∀ᵐ ω ∂Path.law D, ∀ τ,
    pathPairRead D p (fun s => overlap D.N τ s.1) ω = ⟪Path.unitSpin D τ, Path.x D p ω⟫_ℝ := by
  rw [ae_all_iff]
  intro τ
  filter_upwards [Energy.drawUnitSpin_eq_x D ht p] with ω hw
  unfold pathPairRead
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_const, probReal_univ, one_smul]
  simp_rw [← Path.spin_overlap D]
  rw [integral_inner Integrable.of_finite, hw]

private theorem partner_eq (ω : Path.Point D) (τ : Configuration D.N)
    (h : pathPairRead D p (fun s => overlap D.N τ s.1) ω = ⟪Path.unitSpin D τ, Path.x D p ω⟫_ℝ) :
    overlap D.N ω.2 τ - pathPairRead D p (fun s => overlap D.N τ s.1) ω =
      Path.partner D p (ω, τ) := by
  have he := Energy.X_sub_Xat_eq_partner D p p (ω, τ)
  simp only [Path.X, Path.Xat] at he
  rw [h, ← he]
  ring

end Predictor

section Square

variable {O : Type}
local instance : DecidableEq (Name O) := Classical.decEq _

private def hRes (D : Trial) (p : Level) (ω : Sample D) (τ : Configuration D.N) : ℝ :=
  (overlap D.N ω.2 τ - pathPairRead D p (fun s => overlap D.N τ s.1) ω) ^ 2

private theorem hRes_measurable (D : Trial) (p : Level) (τ : Configuration D.N) :
    Measurable (fun ω : Sample D => hRes D p ω τ) := by
  have h1 : Measurable (fun ω : Sample D => overlap D.N ω.2 τ) :=
    (measurable_of_finite (fun σ : Configuration D.N => overlap D.N σ τ)).comp measurable_snd
  have h2 : Measurable (fun ω : Sample D => pathPairRead D p (fun s => overlap D.N τ s.1) ω) := by
    have he : (fun ω : Sample D => pathPairRead D p (fun s => overlap D.N τ s.1) ω) =
        fun ω => statePairRead D p (fun s => overlap D.N τ s.1) (vectorTrialObservation D p ω.1) :=
      funext fun ω => pathPairRead_state D p _ ω
    rw [he]
    exact (statePairRead_measurable D p _).comp ((vectorTrialObservation_measurable D p).comp
      measurable_fst)
  exact (h1.sub h2).pow_const 2

private def G0 (D : Trial) (p : Level) (Q : Spine (Name O)) (y : Name O) (ω : Sample D) : ℝ :=
  ∫ v, hRes D p ω (Spine.readSideName D Q v y) ∂Q.trialSideKernel D ω

private theorem G0_measurable (D : Trial) (p : Level) (Q : Spine (Name O)) (y : Name O) :
    Measurable (G0 D p Q y) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) Q.sideShape
  let _ := Q.trialSideKernel_markov D
  have he : G0 D p Q y = fun ω => ∑ v, (Q.trialSideKernel D ω).real {v} •
      hRes D p ω (Spine.readSideName D Q v y) := by
    funext ω
    exact integral_fintype Integrable.of_finite
  rw [he]
  refine Finset.measurable_sum _ (fun v _ => ?_)
  exact ((Q.trialSideKernel D).measurable_coe (measurableSet_singleton v)).ennreal_toReal.smul
    (hRes_measurable D p _)

private theorem measurable_finite_read {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V]
    [Finite V] [MeasurableSingletonClass V] (read : Ω → V) (hm : Measurable read)
    (H : Ω → V → ℝ) (hH : ∀ v, Measurable (fun ω => H ω v)) :
    Measurable (fun ω => H ω (read ω)) := by
  intro E hE
  have he : (fun ω => H ω (read ω)) ⁻¹' E =
      ⋃ v, (read ⁻¹' {v}) ∩ ((fun ω => H ω v) ⁻¹' E) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨read ω, rfl, h⟩, fun ⟨v, hv, h⟩ => hv.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion (fun v => (hm (measurableSet_singleton v)).inter (hH v hE))

private theorem second_moment (D : Trial) (ht : 0 < D.ρ) (hN : 2 ≤ D.N) (p z : Level)
    (Q : Spine (Name O))
    (A : Multiset (Name O)) (xin xext : Name O) (hxin : xin ∈ A) (hext : xext ∈ Q.labels)
    (hn : (Q.plug (.leaf A)).labels.Nodup) (hQ : Q.sideOrdered)
    (hz : (Q.plug (.leaf A)).sharedLevel xin xext = z) :
    (∫ v, (overlap D.N (anchoredSpins D Q A v xin) (anchoredSpins D Q A v xext) -
        mRead D ht p v.1.1 (anchoredSpins D Q A v xext)) ^ 2 ∂anchoredLaw D ht Q) =
      ∫ y, (Path.partner D p y) ^ 2 ∂Path.branchLaw D z := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) Q.sideShape
  let _ := Q.trialSideKernel_markov D
  let _ := Q.sideKernel_markov (trialCompleted D ht) D.profile.val
  let _ := anchoredLaw_probability D ht Q
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  let rs : Spine.SideOutcome D.N Q → Configuration D.N := fun v => Spine.readSideName D Q v xext
  let g : (AnisotropicDisorderBrownianSample D.N × Configuration D.N) × Spine.SideOutcome D.N Q → ℝ :=
    fun v => (overlap D.N v.1.2 (rs v.2) - mRead D ht p v.1.1 (rs v.2)) ^ 2
  have h1 : (fun v : AnchoredOutcome D Q => (overlap D.N (anchoredSpins D Q A v xin)
      (anchoredSpins D Q A v xext) - mRead D ht p v.1.1 (anchoredSpins D Q A v xext)) ^ 2) = g := by
    funext v
    rw [read_terminal D Q A hn v hxin, read_side D Q A hn v hext]
  rw [h1]
  have hrs : Measurable rs := measurable_of_finite _
  have hgm : Measurable g := by
    refine measurable_finite_read
      (fun v : (AnisotropicDisorderBrownianSample D.N × Configuration D.N) ×
        Spine.SideOutcome D.N Q => rs v.2) (hrs.comp measurable_snd)
      (fun (v : (AnisotropicDisorderBrownianSample D.N × Configuration D.N) ×
        Spine.SideOutcome D.N Q) τ => (overlap D.N v.1.2 τ - mRead D ht p v.1.1 τ) ^ 2)
      (fun τ => ?_)
    exact (((measurable_of_finite (fun σ : Configuration D.N => overlap D.N σ τ)).comp
      measurable_fst.snd).sub ((mRead_measurable D ht p τ).comp measurable_fst.fst)).pow_const 2
  have hgb (v : (AnisotropicDisorderBrownianSample D.N × Configuration D.N) ×
      Spine.SideOutcome D.N Q) : ‖g v‖ ≤ 4 := by
    have h1 := overlap_abs D v.1.2 (rs v.2)
    have h2 := mRead_bound D ht p v.1.1 (rs v.2)
    rw [Real.norm_eq_abs] at h2 ⊢
    have h3 : |overlap D.N v.1.2 (rs v.2) - mRead D ht p v.1.1 (rs v.2)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    simp only [g, abs_pow]
    nlinarith [abs_nonneg (overlap D.N v.1.2 (rs v.2) - mRead D ht p v.1.1 (rs v.2))]
  have hgi : Integrable g (anchoredLaw D ht Q) :=
    Integrable.of_bound hgm.aestronglyMeasurable 4 (.of_forall hgb)
  have hlaw : anchoredLaw D ht Q = trialNativeLaw D ht ⊗ₘ
      ((Q.sideKernel (trialCompleted D ht) D.profile.val).comap Prod.fst measurable_fst) := rfl
  rw [hlaw] at hgi
  rw [hlaw, Measure.integral_compProd hgi]

  refine Eq.trans (integral_congr_ae
    (g := fun zz => G0 D p Q xext (standardSKMarkedCompression zz)) ?_) ?_
  · filter_upwards [mRead_ae D ht p] with zz hzz
    change (∫ v, g (zz, v) ∂(Q.sideKernel (trialCompleted D ht) D.profile.val zz.1)) = _
    rw [Q.trialSideKernel_completed D ht hQ zz]
    unfold G0
    apply integral_congr_ae
    refine .of_forall fun v => ?_
    simp only [g, hRes, hzz]
    rfl
  rw [← integral_map measurable_standardSKMarkedCompression.aemeasurable
    (G0_measurable D p Q xext).aestronglyMeasurable, trialNativeLaw_compression D ht,
    ← Energy.integral_measure_completion (physicalLaw D) _ (G0_measurable D p Q xext)]

  have hpm : Measurable (fun y : Path.Branch D => (Path.partner D p y) ^ 2) :=
    (Energy.partner_measurable D p hN ht).pow_const 2
  have hpi : Integrable (fun y : Path.Branch D => (Path.partner D p y) ^ 2) (Path.branchLaw D z) := by
    refine Integrable.of_bound hpm.aestronglyMeasurable 4 (.of_forall fun y => ?_)
    have h := Energy.partner_abs_le D p y
    rw [Real.norm_eq_abs, abs_pow]
    nlinarith [abs_nonneg (Path.partner D p y)]
  rw [Measure.integral_compProd hpi]
  apply integral_congr_ae
  filter_upwards [side_marginal D ht A xin xext hxin Q hext hn hQ, pathRead_x D ht p]
    with ω hm hx
  change (∫ v, hRes D p ω (rs v) ∂Q.trialSideKernel D ω) = _
  rw [← integral_map hrs.aemeasurable (measurable_of_finite _).aestronglyMeasurable, hm, hz]
  apply integral_congr_ae
  refine .of_forall fun σ => ?_
  simp only [hRes]
  rw [partner_eq D p ω σ (hx σ)]

end Square

end

public theorem MixedEarlier : SKSharp.Low.MixedEarlierStatement := by
  intro P c X hCh hPD hFk hRd hRc s B C σ F hz
  have ht : 0 < X.D.ρ := X.ht.1
  have hN : 2 ≤ X.D.N := by
    have h1 := X.hN
    have h2 := X.hn
    omega
  obtain ⟨S, Dp, hTS, hSide, hThr, hCur, hSep⟩ := hFk s B C σ F.live
  have hV := (hPD s B C).2.2.2 σ F.live
  have hn : (C.tree σ).labels.Nodup := hV.unique
  have hfw : (C.tree σ).forward 0 := ordered_forward_zero _ hV.strict.2
  have hmarks (b : Bool) : mark B.i b ∈ (C.tree σ).labels := by
    change mark B.i b ∈ (C.R.tree.retimeClocks σ).labels
    rw [CompactTree.retime_labels, route_names C.mem, C.fresh]
    cases b <;> simp [marks]
  obtain ⟨b, hb⟩ := hRc s B C σ F.live
  have hxinD : mark B.i b ∈ forestLabels Dp := (hThr _ (hmarks b)).mp hb
  have hzlev : (C.tree σ).sharedLevel (mark B.i b) (mark B.i (!b)) = B.z (C.tree σ) := by
    cases b
    · rfl
    · exact CompactTree.sharedLevel_symm _ _ _
  have hxextD : mark B.i (!b) ∉ forestLabels Dp := by
    intro h
    have hge := fork_shared_ge S B.p Dp (hTS ▸ hfw) (hTS ▸ hn) hxinD h
    rw [← hTS, hzlev] at hge
    exact absurd hz (not_lt.mpr hge)
  have hDnodup : (forestLabels Dp).Nodup := by
    have h := hn
    rw [hTS, Spine.plug_labels] at h
    exact (Multiset.nodup_add.mp h).2.1
  have hinT (x : SKSharp.Low.MixName s) (hx : x ∈ S.labels) : x ∈ (C.tree σ).labels := by
    rw [hTS, Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inl hx)
  have hinD (x : SKSharp.Low.MixName s) (hx : x ∈ forestLabels Dp) : x ∈ (C.tree σ).labels := by
    rw [hTS, Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inr hx)
  have hxextS : mark B.i (!b) ∈ S.labels := by
    have h := hmarks (!b)
    rw [hTS, Spine.plug_labels] at h
    rcases Multiset.mem_add.mp h with h | h
    · exact h
    · exact absurd h hxextD

  obtain ⟨hTF, hlabF⟩ := (C.tree σ).focus_facts F.label ⟨F.stem, F.last⟩ F.focus
  have hlabT : F.label ∈ (C.tree σ).labels := by
    rw [hTF]
    exact F.stem.mem_plug (.leaf F.last) hlabF
  have hlabD : F.label ∈ forestLabels Dp := (hThr _ hlabT).mp F.through

  obtain ⟨G, -, hTG, hxinG, -⟩ := (C.tree σ).focus_of_nodup (mark B.i b) hn (hmarks b)
  have hGside : G.stem.sideOrdered :=
    ((G.stem.clockOrdered_plug 0 (.leaf G.terminal)).mp (hTG ▸ hfw)).2.1
  have hxextG : mark B.i (!b) ∈ G.stem.labels := by
    have h := hmarks (!b)
    rw [hTG, Spine.plug_labels] at h
    rcases Multiset.mem_add.mp h with h | h
    · exact h
    · exfalso
      apply hV.off
      rw [hTG]
      exact shareLeaf_terminal _ _ G.terminal (by cases b <;> simpa using (by first | exact hxinG | exact h))
        (by cases b <;> simpa using (by first | exact h | exact hxinG)) G.stem
  have hP : Dp.forward B.p := ((S.clockOrdered_plug 0 (.fork B.p Dp)).mp (hTS ▸ hfw)).2.2.2
  have hμ : IsProbabilityMeasure F.μ := anchoredLaw_probability X.D ht F.stem
  refine ⟨fun w => mRead X.D ht B.p w.1.1 (F.spins w (mark B.i (!b))) -
    expectedSelfOverlap X.D (B.z (C.tree σ)), ?_, ?_, ?_⟩
  ·
    have hm : Measurable (fun w : F.Ω => mRead X.D ht B.p w.1.1 (F.spins w (mark B.i (!b))) -
        expectedSelfOverlap X.D (B.z (C.tree σ))) :=
      (measurable_finite_read (fun w : F.Ω => F.spins w (mark B.i (!b)))
        (anchoredSpins_measurable X.D F.stem F.last _) (fun w τ => mRead X.D ht B.p w.1.1 τ)
        (fun τ => (mRead_measurable X.D ht B.p τ).comp measurable_fst.fst)).sub_const _
    refine MemLp.of_bound hm.aestronglyMeasurable 2 (.of_forall fun w => ?_)
    have h1 := mRead_bound X.D ht B.p w.1.1 (F.spins w (mark B.i (!b)))
    have h2 := Path.mean01 X.D (B.z (C.tree σ))
    rw [Real.norm_eq_abs] at h1 ⊢
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h2.1]; linarith)
  ·
    let side : Finset (SKSharp.Low.MixName s) :=
      (SKSharp.Low.mixSide s).image (fun o => Sum.inl (Sum.inl o))
    let Mo : Finset (SKSharp.Low.MixName s) :=
      insert (B.current false) (insert (B.current true) (insert (mark B.i (!b)) side))
    have hcur0 : B.current false ∈ Mo := by simp [Mo]
    have hcur1 : B.current true ∈ Mo := by simp [Mo]
    have hex : mark B.i (!b) ∈ Mo := by simp [Mo]
    have hsideMo (k : Fin s.length) (e : Bool) :
        (Sum.inl (Sum.inl (some k, e)) : SKSharp.Low.MixName s) ∈ Mo := by
      simp [Mo, side, SKSharp.Low.mixSide]
    have hsideS (k : Fin s.length) (e : Bool) :
        (Sum.inl (Sum.inl (some k, e)) : SKSharp.Low.MixName s) ∈ S.labels :=
      hSide _ (by simp [SKSharp.Low.mixSide])
    have hMo : ∀ x ∈ Mo, x ∈ (C.tree σ).labels := by
      intro x hx
      simp only [Mo, side, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | rfl | rfl | ⟨o, ho, rfl⟩
      · exact hinD _ (hCur false)
      · exact hinD _ (hCur true)
      · exact hmarks _
      · exact hinT _ (hSide o ho)
    let Gt : Assignment (Configuration X.D.N) Mo → ℝ := fun a =>
      X.mixG s B.x (old (readAssignment a))
    obtain ⟨Ct, hCt⟩ := Finite.exists_le (fun a => ‖Gt a‖)
    let Ψ : AnisotropicDisorderBrownianSample X.D.N → Assignment (Configuration X.D.N) Mo → ℝ :=
      fun ω a => Gt a * ((centeredDrawOverlap X.D B.p
          (readAssignment a (B.current false), readAssignment a (B.current true)) -
          anchorPredictor X.D ht B.p ω) *
        (mRead X.D ht B.p ω (readAssignment a (mark B.i (!b))) -
          expectedSelfOverlap X.D (B.z (C.tree σ))))
    have hΨm : ∀ a, Measurable[anisotropicBrownianFiltration X.D.N (B.p : ℝ).toNNReal]
        (fun ω => Ψ ω a) := fun a =>
      measurable_const.mul ((measurable_const.sub (anchorPredictor_adapted X.D ht B.p)).mul
        ((mRead_adapted X.D ht B.p _).sub measurable_const))
    have hE2 (q : Level) (u : ℝ) (hu : ‖u‖ ≤ 1) : ‖u - expectedSelfOverlap X.D q‖ ≤ 2 := by
      have h2 := Path.mean01 X.D q
      rw [Real.norm_eq_abs] at hu ⊢
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg h2.1]; linarith)
    have hΨb : ∀ ω a, ‖Ψ ω a‖ ≤ Ct * (4 * 2) := by
      intro ω a
      simp only [Ψ, norm_mul]
      refine mul_le_mul (hCt a) (mul_le_mul ((norm_sub_le _ _).trans ((add_le_add
        (centeredDrawOverlap_bound X.D B.p _) (anchorPredictor_bound X.D ht B.p ω)).trans_eq
          (by norm_num))) (hE2 _ _ (mRead_bound X.D ht B.p ω _)) (norm_nonneg _) (by norm_num))
        (by positivity) ((norm_nonneg _).trans (hCt a))
    have e1 := anchor_fork_integral X.D ht (C.tree σ) F.stem F.last F.label hTF hlabF S B.p Dp hTS
      hlabD hfw hn Mo hMo Ψ hΨm hΨb
    have hpt (w : F.Ω) : F.H w * (mRead X.D ht B.p w.1.1 (F.spins w (mark B.i (!b))) -
        expectedSelfOverlap X.D (B.z (C.tree σ))) = Ψ w.1.1 (aRead X.D F.stem F.last Mo w) := by
      have hG : X.mixG s B.x (old (anchoredSpins X.D F.stem F.last w)) =
          X.mixG s B.x (old (readAssignment (aRead X.D F.stem F.last Mo w))) := by
        unfold SKSharp.Low.Sample.mixG
        apply test_congr
        intro k e
        exact (read_a X.D F.stem F.last w (hsideMo k e)).symm
      simp only [Ψ, Gt, SKSharp.Low.MixFocus.H, read_a X.D F.stem F.last w hcur0,
        read_a X.D F.stem F.last w hcur1, read_a X.D F.stem F.last w hex, centeredDrawOverlap,
        SKSharp.Low.MixFocus.spins]
      rw [← hG]
      ring

    let _ := forestOutcomeSingleton (S := Configuration X.D.N) S.sideShape
    let c : Spine.SideOutcome X.D.N S → ℝ := fun u =>
      X.mixG s B.x (fun o => Spine.readSideName X.D S u (Sum.inl o))
    obtain ⟨Cs, hCs⟩ := Finite.exists_le (fun u => ‖c u‖)
    let Gs : AnisotropicDisorderBrownianSample X.D.N × Spine.SideOutcome X.D.N S → ℝ := fun u =>
      c u.2 * (mRead X.D ht B.p u.1 (Spine.readSideName X.D S u.2 (mark B.i (!b))) -
        expectedSelfOverlap X.D (B.z (C.tree σ)))
    have hGsm : Measurable Gs :=
      measurable_finite_read (fun u : AnisotropicDisorderBrownianSample X.D.N ×
          Spine.SideOutcome X.D.N S => u.2) measurable_snd
        (fun (u : AnisotropicDisorderBrownianSample X.D.N × Spine.SideOutcome X.D.N S) v =>
          c v * (mRead X.D ht B.p u.1 (Spine.readSideName X.D S v (mark B.i (!b))) -
            expectedSelfOverlap X.D (B.z (C.tree σ))))
        (fun v => measurable_const.mul (((mRead_measurable X.D ht B.p _).comp measurable_fst).sub
          measurable_const))
    have hGsb (u : AnisotropicDisorderBrownianSample X.D.N × Spine.SideOutcome X.D.N S) :
        ‖Gs u‖ ≤ Cs * 2 := by
      simp only [Gs, norm_mul]
      exact mul_le_mul (hCs u.2) (hE2 _ _ (mRead_bound X.D ht B.p _ _)) (norm_nonneg _)
        ((norm_nonneg _).trans (hCs u.2))
    have hTSn : (S.plug (.fork B.p Dp)).labels.Nodup := hTS ▸ hn
    have hpf (v : Spine.ForkSample X.D.N S Dp) : Ψ v.1 (fRead X.D S B.p Dp Mo v) =
        Gs (v.1, v.2.1) * forkResidual X.D ht B.p Dp (B.current false) (B.current true)
          (v.1, v.2.2) := by
      have hG : X.mixG s B.x (old (readAssignment (fRead X.D S B.p Dp Mo v))) = c v.2.1 := by
        unfold SKSharp.Low.Sample.mixG
        apply test_congr
        intro k e
        exact read_f_side X.D S B.p Dp hTSn v (hsideMo k e) (hsideS k e)
      simp only [Ψ, Gt, Gs, hG, read_f_active X.D S B.p Dp hTSn v hcur0 (hCur false),
        read_f_active X.D S B.p Dp hTSn v hcur1 (hCur true),
        read_f_side X.D S B.p Dp hTSn v hex hxextS, forkResidual, forkPairTest]
      ring
    have hcount (e : Bool) :
        (forestShapeLabels (forestShapeOf Dp).1).count (B.current e) = 1 := by
      rw [forest_labels]
      exact Multiset.count_eq_one_of_mem hDnodup (hCur e)
    have hzero := Spine.forkResidual_known_integral_zero X.D ht S B.p Dp hP (B.current false)
      (B.current true) hSep (by convert hcount false) (by convert hcount true) Gs hGsm hGsb
    change (∫ w, _ ∂anchoredLaw X.D X.ht.1 F.stem) = _
    rw [integral_congr_ae (.of_forall hpt), e1, integral_congr_ae (.of_forall hpf)]
    exact hzero
  ·
    let M2 : Finset (SKSharp.Low.MixName s) := {mark B.i b, mark B.i (!b)}
    have hin2 : mark B.i b ∈ M2 := by simp [M2]
    have hex2 : mark B.i (!b) ∈ M2 := by simp [M2]
    have hM2 : ∀ x ∈ M2, x ∈ (C.tree σ).labels := by
      intro x hx
      simp only [M2, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmarks _
      · exact hmarks _
    let Φ : AnisotropicDisorderBrownianSample X.D.N → Assignment (Configuration X.D.N) M2 → ℝ :=
      fun ω a => (overlap X.D.N (readAssignment a (mark B.i b)) (readAssignment a (mark B.i (!b))) -
        mRead X.D ht B.p ω (readAssignment a (mark B.i (!b)))) ^ 2
    have hΦm : ∀ a, Measurable[anisotropicBrownianFiltration X.D.N (B.p : ℝ).toNNReal]
        (fun ω => Φ ω a) := fun a =>
      (measurable_const.sub (mRead_adapted X.D ht B.p _)).pow_const 2
    have hΦb : ∀ ω a, ‖Φ ω a‖ ≤ 4 := by
      intro ω a
      have h1 := overlap_abs X.D (readAssignment a (mark B.i b)) (readAssignment a (mark B.i (!b)))
      have h2 := mRead_bound X.D ht B.p ω (readAssignment a (mark B.i (!b)))
      rw [Real.norm_eq_abs] at h2 ⊢
      have h3 : |overlap X.D.N (readAssignment a (mark B.i b)) (readAssignment a (mark B.i (!b))) -
          mRead X.D ht B.p ω (readAssignment a (mark B.i (!b)))| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      simp only [Φ, abs_pow]
      nlinarith [abs_nonneg (overlap X.D.N (readAssignment a (mark B.i b))
        (readAssignment a (mark B.i (!b))) - mRead X.D ht B.p ω (readAssignment a (mark B.i (!b))))]
    have e1 := anchor_fork_integral X.D ht (C.tree σ) F.stem F.last F.label hTF hlabF S B.p Dp hTS
      hlabD hfw hn M2 hM2 Φ hΦm hΦb
    have e2 := anchor_fork_integral X.D ht (C.tree σ) G.stem G.terminal (mark B.i b) hTG hxinG S
      B.p Dp hTS hxinD hfw hn M2 hM2 Φ hΦm hΦb
    have e3 := second_moment X.D ht hN B.p (B.z (C.tree σ)) G.stem G.terminal (mark B.i b)
      (mark B.i (!b)) hxinG hxextG (hTG ▸ hn) hGside (hTG ▸ hzlev)
    have hpt (w : F.Ω) : (F.W w - (mRead X.D ht B.p w.1.1 (F.spins w (mark B.i (!b))) -
        expectedSelfOverlap X.D (B.z (C.tree σ)))) ^ 2 =
        Φ w.1.1 (aRead X.D F.stem F.last M2 w) := by
      simp only [Φ, read_a X.D F.stem F.last w hin2, read_a X.D F.stem F.last w hex2]
      simp only [SKSharp.Low.MixFocus.W, markedFluctuation, hV.off, ↓reduceIte, atPair,
        SKSharp.Low.MixRow.z, SKSharp.Low.MixFocus.spins]
      cases b
      · simp only [Bool.not_false]
        ring
      · simp only [Bool.not_true]
        rw [overlap_symm X.D]
        ring
    have hpt2 (v : AnchoredOutcome X.D G.stem) : Φ v.1.1 (aRead X.D G.stem G.terminal M2 v) =
        (overlap X.D.N (anchoredSpins X.D G.stem G.terminal v (mark B.i b))
          (anchoredSpins X.D G.stem G.terminal v (mark B.i (!b))) -
          mRead X.D ht B.p v.1.1 (anchoredSpins X.D G.stem G.terminal v (mark B.i (!b)))) ^ 2 := by
      simp only [Φ, read_a X.D G.stem G.terminal v hin2, read_a X.D G.stem G.terminal v hex2]
    apply le_of_eq
    change (∫ w, _ ∂anchoredLaw X.D X.ht.1 F.stem) = _
    rw [integral_congr_ae (.of_forall hpt), e1, ← e2, integral_congr_ae (.of_forall hpt2), e3]

end SKSharp.Lower.Proofs
