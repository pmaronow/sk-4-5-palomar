module
public import KRetainedDoubleRoot
public import KScalarMaskCross
public import KScalarMovingMoments
import all KScalarSpineMovement
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open SKSharp.Thermal
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

open private scalarSpine_retained_transport from KScalarSpineMovement

set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

private def OrderedRetainedTwig (q : ClockLevel) (z t : X) (T : CompactTree X) : Prop :=
  RetainedFresh q z t T ∧ CompactTree.orderedForest q (.cons T .nil)

theorem scalarRetained_root_omitted (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q<1)
    (hq : (μ : Measure Paper.Overlap) {q}=0)
    {n : ℕ} (B : Fin n → CompactTree X) (x y : X) (hxy : x≠y)
    (hB : ∀ i, RetainedFresh q x y (B i))
    (ho : ∀ i, CompactTree.orderedForest q (.cons (B i) .nil))
    (keep : X → Bool) (hkeep : keep x=false ∨ keep y=false) :
    (indexedFork q B).run (nativeScalarWeights μ s) lower [x,y]
      (retainedSplitTest q x y (scalarSelected β μ keep))=0 := by
  have hAfter (i : Fin n) := (hB i).after
  have hLocal (v : ℝ) :
      (indexedFork q B).run (nativeScalarWeights μ s) lower [x,y]
        (retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U v)) = 0 := by
    rw [scalarRun_retained_indexed_masked_all β hβ μ s hs hμ lower q hq1 hq B x y hxy
      (fun i => (hB i).fresh₁) (fun i => (hB i).fresh₂) hAfter ho keep v]
    rcases hkeep with hx|hy
    · simp [retainedCrossing,maskedChildSlope,hx]
    · simp [retainedCrossing,maskedChildSlope,hy]
  have hFree := nativeFree_noAtom_of_noAtom μ s hs hμ q hq
  have he := scalarSpine_retained_transport β hβ μ s hs keep 0 lower q (.hole : Spine X)
    trivial trivial bot_le hq1 hFree B x y hxy (fun i => (hB i).fresh₁) (fun i => (hB i).fresh₂) trivial hAfter 0
  change compactTransition β μ 0 q
      (fun v => (indexedFork q B).run (nativeScalarWeights μ s) lower [x,y]
        (retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U v))) 0 = _ at he
  simp_rw [hLocal,compactTransition_const] at he
  exact he.symm

theorem scalarRetainedDouble_omittedSecond (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q<1)
    (hq : (μ : Measure Paper.Overlap) {q}=0)
    (o p x y z t : X) (hN : DoubleRetainedFresh o p x y z t)
    (keep : X → Bool) (hkeep : keep z=false ∨ keep t=false) :
    retainedDoubleRun (nativeScalarWeights μ s) lower q o p x y z t (scalarSelected β μ keep)=0 := by
  let w := nativeScalarWeights μ s
  let f := scalarSelected β μ keep
  have hA := nativeFree_noAtom_of_noAtom μ s hs hμ q hq
  let L (U : CompactTree X) := U.run w lower [z,t] (retainedSplitTest q z t f)
  have hIdx {n : ℕ} (B : Fin n → CompactTree X) (hB : ∀ i, OrderedRetainedTwig q z t (B i)) :
      L (indexedFork q B)=0 := scalarRetained_root_omitted β hβ μ s hs hμ lower q hq1 hq B z t hN.zt
        (fun i => (hB i).1) (fun i => (hB i).2) keep hkeep
  have h₂ (U V : CompactTree X) (hU : OrderedRetainedTwig q z t U) (hV : OrderedRetainedTwig q z t V) :
      L (fork₂ q U V)=0 := hIdx ![U,V] (fun i => by fin_cases i <;> assumption)
  have h₃ (U V W : CompactTree X) (hU : OrderedRetainedTwig q z t U) (hV : OrderedRetainedTwig q z t V)
      (hW : OrderedRetainedTwig q z t W) :
      L (fork₃ q U V W)=0 := hIdx ![U,V,W] (fun i => by fin_cases i <;> assumption)
  have h₄ (U V W R : CompactTree X) (hU : OrderedRetainedTwig q z t U) (hV : OrderedRetainedTwig q z t V)
      (hW : OrderedRetainedTwig q z t W) (hR : OrderedRetainedTwig q z t R) :
      L (fork₄ q U V W R)=0 := hIdx ![U,V,W,R] (fun i => by fin_cases i <;> assumption)
  have hSingle (c : X) (hc : c∈[o,p,x,y]) : OrderedRetainedTwig q z t (.twig c) :=
    ⟨RetainedFresh.twig q z t c (hN.second c hc).1 (hN.second c hc).2,(fun _ _ h => by cases h),trivial,trivial⟩
  have hSupp (c k : X) (hc : c∈[o,p,x,y]) (hk : k∈[o,p,x,y]) (U : CompactTree X)
      (hU : firstTwigSupport q c k U) : OrderedRetainedTwig q z t U := by
    refine ⟨firstTwigSupport_fresh q c k z t U hU (hN.second c hc).1 (hN.second k hk).1
      (hN.second c hc).2 (hN.second k hk).2,?_⟩
    rcases hU with rfl|⟨r,hr,rfl⟩
    · exact ⟨(fun _ _ h => by cases h),trivial,trivial⟩
    · refine ⟨fun _ _ h => (CompactTree.fork.inj h).1.symm ▸ hr.1,?_,trivial⟩
      exact ⟨(fun _ _ h => by cases h),trivial,(fun _ _ h => by cases h),trivial,trivial⟩
  let C (k c : X) := CompactTree.choose w k q (.twig c)
  let a := w.left q-2*w.right q
  let b := w.left q-3*w.right q
  have hC (c k : X) (F : CompactTree X → ℝ) (h : ∀ U, firstTwigSupport q c k U → F U=0) :
      C k c F=0 := by
    have he := CompactTree.chooseTwig_congr w q k c F (fun _ => 0)
      (h _ (.inl rfl)) (fun r hr => h _ (.inr ⟨r,hr,rfl⟩))
    unfold C
    rw [he]
    simpa only [zero_mul] using CompactTree.choose_mulConst w k q (.twig c) 0 (fun _ => 1)
  have hL : C x o (fun U => C y p (fun V => L (fork₂ q U V))+a*L (fork₃ q (.twig y) U (.twig p)))=0 := by
    apply hC
    intro U hU
    have hU' := hSupp o x (by simp) (by simp) U hU
    rw [hC p y _ (fun V hV => h₂ U V hU' (hSupp p y (by simp) (by simp) V hV)),
      h₃ _ _ _ (hSingle y (by simp)) hU' (hSingle p (by simp)),mul_zero,add_zero]
  have hR : C x p (fun U => C y o (fun V => L (fork₂ q V U))+a*L (fork₃ q (.twig y) (.twig o) U))=0 := by
    apply hC
    intro U hU
    have hU' := hSupp p x (by simp) (by simp) U hU
    rw [hC o y _ (fun V hV => h₂ V U (hSupp o y (by simp) (by simp) V hV) hU'),
      h₃ _ _ _ (hSingle y (by simp)) (hSingle o (by simp)) hU',mul_zero,add_zero]
  have hBL : C y o (fun U => L (fork₃ q (.twig x) U (.twig p)))=0 :=
    hC o y _ (fun U hU => h₃ _ _ _ (hSingle x (by simp))
      (hSupp o y (by simp) (by simp) U hU) (hSingle p (by simp)))
  have hBR : C y p (fun U => L (fork₃ q (.twig x) (.twig o) U))=0 :=
    hC p y _ (fun U hU => h₃ _ _ _ (hSingle x (by simp)) (hSingle o (by simp))
      (hSupp p y (by simp) (by simp) U hU))
  unfold retainedDoubleRun
  rw [run_retained_binary_grouped w lower q hA o p x y hN.xy hN.xo hN.xp hN.yo hN.yp]
  change C x o (fun U => C y p (fun V => L (fork₂ q U V))+a*L (fork₃ q (.twig y) U (.twig p)))+
    C x p (fun U => C y o (fun V => L (fork₂ q V U))+a*L (fork₃ q (.twig y) (.twig o) U))+
    a*(C y o (fun U => L (fork₃ q (.twig x) U (.twig p)))+C y p (fun U => L (fork₃ q (.twig x) (.twig o) U))+
      b*L (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p))) = _
  rw [hL,hR,hBL,hBR,h₄ _ _ _ _ (hSingle y (by simp)) (hSingle x (by simp)) (hSingle o (by simp)) (hSingle p (by simp))]
  ring

end
end SKSharp.Scalar
