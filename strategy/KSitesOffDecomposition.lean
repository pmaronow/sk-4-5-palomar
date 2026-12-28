module
public import KSitesExteriorKernel
public import KCommonTwigIntegral
public import KKernelRowDerivative

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar Multiset CompactTree

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

set_option maxHeartbeats 2000000 in
theorem scalarOffExteriorBoth_eq (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (μ : Paper.ParisiMeasure) (S : Spine (Name O)) (q : ClockLevel) (hq : q<1) (hS : S.excludesClock q)
    (hν : parisiFreeMeasure μ D.s {q}=0)
    (hQ : S.cut 0<q) (hV : S.ContinuationValid 0 (scalarPairTree (Sum.inl a) (Sum.inl b) q))
    (hL : (S.pairChart (.inl a) (.inl b) q).labels=(active ∅).val) :
    let T := scalarPairTree (.inl a : Name O) (.inl b) q
    let w := nativeScalarWeights μ D.s
    S.outside w (mark i false) 0 (fun P => P.outside w (mark i true) 0 (fun R =>
      scalarOffCovTest D clock ht G a b i μ q (R.plug T))) =
      scalarOffExteriorBoth D clock ht G a b i μ S q := by
  intro T w
  let β := siteScalarBeta D
  let o : Name O := .inl a
  let p : Name O := .inl b
  let x : Name O := mark i false
  let y : Name O := mark i true
  let F := scalarOffCovTest D clock ht G a b i μ q
  let Z := S.plug T
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hZ : Z.labels=(active ∅).val := hL
  have hX : x∉T.labels := by simp [T,scalarPairTree_labels,x,mark]
  have hY : y∉T.labels := by simp [T,scalarPairTree_labels,y,mark]
  change S.outside w x 0 (fun P => P.outside w y 0 (fun R => F (R.plug T))) =
    S.outside w x 0 (fun P => P.outside w y 0 (fun R =>
      scalarClockResponse D clock ht G i (R.plug (.leaf 0))*exteriorCovariance β μ R o p x y q))
  apply S.outside_congr_order_clock w x 0 q T hV.ordered hV.before hS hν
  intro P hP hPq
  apply P.outside_congr_order_clock w y 0 q T hP.ordered hP.before hPq hν
  intro R hR hRq
  have hCut : R.cut 0<q := (hR.cut.trans hP.cut).symm ▸ hQ
  have hValid : R.ContinuationValid 0 T :=
    ⟨hR.ordered,hR.before,(scalarPairTree_order_before q o p).2 _ hCut,hCut.trans_le q.property.2⟩
  have hRL : (R.plug T).labels=y ::ₘ x ::ₘ Z.labels := by
    rw [Spine.plug_labels,hR.labels,hP.labels,cons_add,cons_add,Spine.plug_labels]
  have hRA : (R.plug T).labels=(active {i}).val := by
    apply markedTree_insert_labels Z (R.plug T) hZ
    rw [hRL]
    change y ::ₘ x ::ₘ Z.labels=(x ::ₘ y ::ₘ 0)+Z.labels
    rw [cons_add,cons_add,zero_add]
    exact cons_swap _ _ _
  have hN : (R.plug T).labels.Nodup := hRA.symm ▸ (active {i}).nodup
  have hRx : x∈R.labels := by rw [hR.labels,hP.labels]; exact mem_cons_of_mem (mem_cons_self _ _)
  have hRy : y∈R.labels := by rw [hR.labels]; exact mem_cons_self _ _
  have hOff := R.sharedLevel_exterior_ne q hq hRq T x y hRx hRy hX hY
  have hPhysical := scalarClockResponse_exterior_fixed D clock ht G a b hG i R q _ hR.ordered rfl hRA
  have hScalar := scalarCovariance_exterior_pair β hβ μ R o p x y q (Sum.inl_injective.ne hab)
    hCut.le (by simp [x,o,mark]) (by simp [x,p,mark]) (by simp [y,o,mark]) (by simp [y,p,mark]) hValid hN
  change scalarOffPhysical D clock ht G i q (R.plug T)*
    scalarCovariance β μ (keepPair o p) (keepPair x y) (R.plug T)=_
  rw [scalarOffPhysical, kernelLevel_coe,ite_eq_right hOff,hPhysical,hScalar]

set_option maxHeartbeats 2600000 in
theorem scalarLinearOff_eq_descendants_add_exterior (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b)
    (i : ℕ) (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s)
    (hν : ∀ r,parisiFreeMeasure μ D.s {r}=0)
    (S : Spine (Name O)) (q : ClockLevel) (hq : q<1) (hQ : S.cut 0<q) (hS : S.excludesClock q)
    (hO : (S.pairChart (.inl a) (.inl b) q).orderedForks)
    (hB : Before 0 (S.pairChart (.inl a) (.inl b) q))
    (hL : (S.pairChart (.inl a) (.inl b) q).labels=(active ∅).val) :
    scalarLinearOff D clock ht G a b i μ (S.pairChart (.inl a) (.inl b) q) q =
      scalarLinearOffDescendants D clock ht G a b i μ S q+
        (scalarOffExteriorBoth D clock ht G a b i μ S q+
          scalarOffExteriorOne D clock ht G a b i μ S q true+
          scalarOffExteriorOne D clock ht G a b i μ S q false) := by
  let β := siteScalarBeta D
  let T := scalarPairTree (.inl a : Name O) (.inl b) q
  let Z := S.plug T
  let w := nativeScalarWeights μ D.s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ D.s))
  let x : Name O := mark i false
  let y : Name O := mark i true
  let F := scalarOffCovTest D clock ht G a b i μ q
  have hZ : Z.labels=(active ∅).val := hL
  have hs : D.s∈Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hV : S.ContinuationValid 0 T :=
    ⟨hO,hB,(scalarPairTree_order_before q (.inl a : Name O) (.inl b)).2 _ hQ,hQ.trans hq⟩
  have hNa : (Sum.inl a : Name O)∈T.labels := by simp [T,scalarPairTree_labels]
  have hX : x∉Z.labels := by rw [hZ]; exact fun h => Finset.notMem_empty _ ((active_mark ∅ i false).mp h)
  have hY : y∉Z.labels := by rw [hZ]; exact fun h => Finset.notMem_empty _ ((active_mark ∅ i true).mp h)
  obtain ⟨C,hC,hFb⟩ := scalarOffCovTest_bound D clock ht G a b i
  have h := S.run_pair_partition w (nativeScalarWeights_bounded μ D.s hs)
    (nativeScalarWeights_left_measurable μ D.s) (nativeScalarWeights_right_measurable μ D.s)
    0 T hV (hZ.symm ▸ (active ∅).nodup) (.inl a) x y hNa hX hY (mark_distinct i) F
    (scalarOffCovTest_measurable D clock ht G a b i μ q) hC (hFb μ q)
  have hOne :
      S.outside w y 0 (fun P => T.choose w x (S.cut 0) (fun U => F (P.plug U)))=
        S.outside w y 0 (fun P => T.choose w x (P.cut 0) (fun U => F (P.plug U))) := by
    apply S.outside_congr_support w y 0 T hO hB
    intro P hP
    rw [hP.cut]
  have hTrue :
      S.outside w x 0 (fun P => T.choose w y (P.cut 0) (fun U => F (P.plug U)))=
        scalarOffExteriorOne D clock ht G a b i μ S q true :=
    scalarOffExteriorOne_eq D clock ht G a b hab hG i μ hμ S q hQ hV hL true
  have hFalse :
      S.outside w y 0 (fun P => T.choose w x (P.cut 0) (fun U => F (P.plug U)))=
        scalarOffExteriorOne D clock ht G a b i μ S q false :=
    scalarOffExteriorOne_eq D clock ht G a b hab hG i μ hμ S q hQ hV hL false
  rw [hOne,scalarOffExteriorBoth_eq D clock ht G a b hab hG i μ S q hq hS (hν q) hQ hV hL,hTrue,hFalse] at h
  exact h

end
end SKSharp.Heat.Sites
