module
public import KSitesSpineProjection
public import KLaterGeometry
public import KCompactRunLinear

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree SKSharp.Scalar

variable {X : Type}

theorem CompactTree.choose_lower_sub (w : CompactWeights) (T : CompactTree X)
    (x : X) (a b : ClockLevel) (hab : a≤b) (hT : Sites.Before b T) (F : CompactTree X→ℝ)
    (hF : Integrable (fun r => F (T.branchAt r x)) w.free) :
    T.choose w x a F-T.choose w x b F = -(∫ r in Ioc a b,F (T.branchAt r x) ∂w.free) := by
  let f (r : ClockLevel) := F (T.branchAt r x)
  have hpart (P Q : Set ClockLevel) (hm : MeasurableSet Q) (hd : Disjoint P Q) :
      (∫ r in P∪Q,f r ∂w.free) = (∫ r in P,f r ∂w.free)+(∫ r in Q,f r ∂w.free) :=
    setIntegral_union hd hm hF.integrableOn hF.integrableOn
  cases T with
  | leaf A =>
    have hset : Ioc a b ∪ Ioc b 1 = Ioc a 1 := Ioc_union_Ioc_eq_Ioc hab b.property.2
    have hdis : Disjoint (Ioc a b) (Ioc b 1) :=
      disjoint_left.mpr (fun _ hr hs => hs.1.not_ge hr.2)
    have hi := hpart (Ioc a b) (Ioc b 1) measurableSet_Ioc hdis
    rw [hset] at hi
    simp only [CompactTree.choose]
    change F (.leaf (x ::ₘ A))-(∫ r in Ioc a 1,f r ∂w.free)-
      (F (.leaf (x ::ₘ A))-(∫ r in Ioc b 1,f r ∂w.free))=_
    rw [hi]
    ring
  | fork p cs =>
    have hbp : b<p := hT _ _ rfl
    have hset : Ioc a b ∪ Ioo b p = Ioo a p := by
      ext r
      exact ⟨fun h => h.elim (fun hr => ⟨hr.1,hr.2.trans_lt hbp⟩)
          (fun hr => ⟨hab.trans_lt hr.1,hr.2⟩),
        fun hr => (le_or_gt r b).elim (fun h => .inl ⟨hr.1,h⟩) (fun h => .inr ⟨h,hr.2⟩)⟩
    have hdis : Disjoint (Ioc a b) (Ioo b p) :=
      disjoint_left.mpr (fun _ hr hs => hs.1.not_ge hr.2)
    have hi := hpart (Ioc a b) (Ioo b p) measurableSet_Ioo hdis
    rw [hset] at hi
    simp only [CompactTree.choose]
    let L := CompactTree.chooseChildren w x p cs (fun ds => F (.fork p ds))+
      (w.left p-(cs.length:ℝ)*w.right p)*F (.fork p (.cons (.twig x) cs))
    change L-(∫ r in Ioo a p,f r ∂w.free)-(L-(∫ r in Ioo b p,f r ∂w.free))=_
    rw [hi]
    ring

theorem measurable_branchAt_test {F : CompactTree X→ℝ}
    (hF : TreeTestMeasurable (fun _ : Unit => F)) (x : X) (T : CompactTree X) :
    Measurable (fun r : ClockLevel => F (T.branchAt r x)) :=
  ((hF.birth x).eval T).comp ((measurable_const (a := ())).prodMk measurable_id)

theorem laterSecond_after_early_birth (w : CompactWeights) [IsFiniteMeasure w.free]
    (T : CompactTree X) (x y : X) (hxy : x≠y) (hx : x∉T.labels) (hy : y∉T.labels)
    (a r t : ClockLevel) (hrt : r≤t) (F : CompactTree X→ℝ)
    (hF : TreeTestMeasurable (fun _ : Unit => F)) {C : ℝ} (hC : ∀ V,‖F V‖≤C)
    (hLow : ∀ V : CompactTree X,V.sharedLevel x y≤t→F V=0)
    (hLeaf : ∀ V : CompactTree X,V.shareLeaf x y→F V=0) :
    (T.branchAt r x).choose w y a F =
      -(∫ z in Ioi t,F (fork₂ r T (scalarPairTree x y z)) ∂w.free) := by
  have hele (V : CompactTree X) (hV : V.labels=y ::ₘ T.labels) :
      (fork₂ r V (.twig x)).sharedLevel x y=r := by
    apply sharedLevel_fork₂_separated
    · intro he
      rw [hV,Multiset.mem_cons] at he
      exact he.1.elim hxy hx
    · simp only [CompactTree.twig,CompactTree.labels,Multiset.mem_cons,Multiset.notMem_zero,or_false,hxy.symm,and_false,not_false_eq_true]
  have hT : T.choose w y r (fun V => F (fork₂ r V (.twig x)))=0 := by
    refine (T.choose_congr_on_labels w y r _ (fun _ => 0) (fun V hV => hLow _ ((hele V hV).trans_le hrt))).trans ?_
    exact Spine.choose_zero w y r T
  have hj : F (fork₃ r (.twig y) T (.twig x))=0 := by
    apply hLow
    have he : (fork₃ r (.twig y) T (.twig x)).sharedLevel x y=r := by
      simp [fork₃,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,CompactTree.twig,hxy,Ne.symm hxy,hx,hy]
    exact he.trans_le hrt
  have hY : y∉(T.branchAt r x).labels := by
    simp [CompactTree.branchAt,CompactTree.labels,CompactTree.forestLabels,CompactTree.twig,hy,hxy.symm]
  have hEarly :
      (∫ z in Ioo a r,F ((T.branchAt r x).branchAt z y) ∂w.free)=0 := by
    refine (setIntegral_congr_fun measurableSet_Ioo (fun z hz => hLow _ ?_)).trans (by simp)
    rw [sharedLevel_branchAt_new_right z x y _ hxy hY]
    exact hz.2.le.trans hrt
  have hAt : F (fork₂ r T (.leaf (y ::ₘ x ::ₘ 0)))=0 := by
    apply hLeaf
    simp [fork₂,CompactTree.shareLeaf,CompactTree.shareLeafForest]
  have hb (z : ClockLevel) : fork₂ r T ((CompactTree.twig x).branchAt z y)=fork₂ r T (scalarPairTree x y z) := rfl
  let g (z : ClockLevel) := F (fork₂ r T (scalarPairTree x y z))
  have hm : Measurable g := by
    have hA : TreeTestMeasurable (fun _ : Unit => fun V : CompactTree X => F (fork₂ r T V)) :=
      (hF.forkFixed _).tailFixed T |>.headFixed _
    simpa only [g,←hb] using measurable_branchAt_test hA y (.twig x)
  have hbd : Integrable g w.free := (integrable_const C).mono' hm.aestronglyMeasurable (.of_forall fun _ => hC _)
  have hZ (z : ClockLevel) (hz : z≤t) : g z=0 := by
    have he : (fork₂ r T (scalarPairTree x y z)).sharedLevel x y=z := by
      simp [fork₂,scalarPairTree,CompactTree.sharedLevel,CompactTree.sharedLevelForest,CompactTree.labels,
        CompactTree.twig,CompactTree.forestLabels,hx,hy,hxy,Ne.symm hxy]
    exact hLow _ (he.trans_le hz)
  have hInt : (∫ z in Ioc r 1,g z ∂w.free)=(∫ z in Ioi t,g z ∂w.free) := by
    have hset : Ioc r t ∪ Ioi t=Ioc r (1:ClockLevel) := by
      ext z
      simp only [mem_union,mem_Ioc,mem_Ioi]
      refine ⟨fun h => h.elim (fun h => ⟨h.1,z.property.2⟩) (fun h => ⟨hrt.trans_lt h,z.property.2⟩),?_⟩
      exact fun h => (le_or_gt z t).elim (fun hp => .inl ⟨h.1,hp⟩) .inr
    have hd : Disjoint (Ioc r t) (Ioi t) :=
      disjoint_left.mpr (fun _ hq hp => hp.not_ge hq.2)
    have hu := setIntegral_union (μ := w.free) (f := g) hd measurableSet_Ioi hbd.integrableOn hbd.integrableOn
    rw [hset] at hu
    rw [hu]
    have h0 : (∫ z in Ioc r t,g z ∂w.free)=0 :=
      (setIntegral_congr_fun measurableSet_Ioc (fun z hz => hZ z hz.2)).trans (by simp)
    rw [h0,zero_add]
  change (fork₂ r T (.twig x)).choose w y a F=_
  rw [fork₂,CompactTree.choose]
  simp only [CompactTree.chooseChildren,CompactForest.length,Nat.reduceAdd,Nat.cast_ofNat,add_zero]
  change T.choose w y r (fun V => F (fork₂ r V (.twig x)))+
    (CompactTree.twig x).choose w y r (fun V => F (fork₂ r T V))+
      (w.left r-2*w.right r)*F (fork₃ r (.twig y) T (.twig x))-
      (∫ z in Ioo a r,F ((T.branchAt r x).branchAt z y) ∂w.free) = _
  rw [hT,hj,hEarly]
  change 0+(F (fork₂ r T (.leaf (y ::ₘ x ::ₘ 0)))-
    (∫ z in Ioc r 1,F (fork₂ r T ((CompactTree.twig x).branchAt z y)) ∂w.free))+
    (w.left r-2*w.right r)*0-0=_
  simp only [hb,hAt,mul_zero,add_zero,zero_add,sub_zero,zero_sub]
  exact congrArg Neg.neg hInt

end
end SKSharp.Heat
