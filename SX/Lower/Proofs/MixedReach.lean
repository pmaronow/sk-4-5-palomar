module
public import SX.Lower.Statements.Mixed

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.Lower.Proofs

noncomputable section

open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Heat.CompactShape SKSharp.Cavity
open SKSharp.Thermal

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

private theorem isSome_of_ne_moving {j : ℕ} (o : SKSharp.JointName j)
    (h₁ : o ≠ (none, false)) (h₂ : o ≠ (none, true)) : o.1.isSome = true := by
  rcases o with ⟨a, b⟩
  cases a with
  | none => cases b <;> simp_all
  | some i => simp

private theorem side_mem {s : History.Word} (o : SKSharp.JointName s.length)
    (h₁ : o ≠ (none, false)) (h₂ : o ≠ (none, true)) : o ∈ mixSide s := by
  simp [mixSide, isSome_of_ne_moving o h₁ h₂]

private theorem mixG_congr {P : Parameters} {X : Low.Sample P} (hX : X.Charts)
    (s : History.Word) (x : ℝ) (f g : MixOld s → Configuration X.D.N)
    (h : ∀ o ∈ mixSide s, f (Sum.inl o) = g (Sum.inl o)) :
    X.mixG s x f = X.mixG s x g :=
  hX.ignore s x (f ∘ SKSharp.jointInclusion (SKSharp.JointName s.length))
    (g ∘ SKSharp.jointInclusion (SKSharp.JointName s.length))
    (fun o h₁ h₂ => h o (side_mem o h₁ h₂))

private def reachBase {P : Parameters} (X : Low.Sample P) (s : History.Word) (B : MixRow X s)
    (U : MixTree s) (M : Finset (MixName s)) (a : Assignment (Configuration X.D.N) M) : ℝ :=
  X.mixG s B.x (old (readAssignment a)) * markedFluctuation X.D B.i U (readAssignment a)

private def reachPair {P : Parameters} (X : Low.Sample P) (s : History.Word) (B : MixRow X s)
    (U : MixTree s) (M : Finset (MixName s)) (a : Assignment (Configuration X.D.N) M) : ℝ :=
  reachBase X s B U M a *
    (overlap X.D.N (readAssignment a (B.current false)) (readAssignment a (B.current true)) -
      expectedSelfOverlap X.D B.p)

private theorem integrable_readNames_weight {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O))
    (F : Assignment (Configuration D.N) M → ℝ)
    (W : AnisotropicDisorderBrownianSample D.N → ℝ) (hW : Measurable W)
    {K : ℝ} (hK : ∀ z, ‖W z‖ ≤ K) :
    Integrable (fun w : AnchoredOutcome D S =>
      W w.1.1 * F (readNames M (S.sideSpinShape A) (S.readSideSpin A w)))
      (S.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) := by
  let _ := S.sideKernel_markov (trialCompleted D ht) D.profile.val
  let _ : IsProbabilityMeasure (S.sideSpinLaw (trialCompleted D ht) D.profile.val D.s) := by
    unfold Spine.sideSpinLaw
    infer_instance
  let _ := outcomeSingleton (S := Configuration D.N) (S.sideSpinShape A)
  have hJ : Measurable (fun y : Outcome (Configuration D.N) (S.sideSpinShape A) =>
      F (readNames M (S.sideSpinShape A) y)) := measurable_of_finite _
  refine Integrable.of_bound ((hW.comp measurable_fst.fst).mul
    (hJ.comp (S.readSideSpin_measurable A))).aestronglyMeasurable
    (K * ∑ y : Outcome (Configuration D.N) (S.sideSpinShape A),
      ‖F (readNames M (S.sideSpinShape A) y)‖) (.of_forall fun w => ?_)
  rw [norm_mul]
  exact mul_le_mul (hK _) (Finset.single_le_sum
    (fun y _ => norm_nonneg (F (readNames M (S.sideSpinShape A) y))) (Finset.mem_univ _))
    (norm_nonneg _) ((norm_nonneg _).trans (hK w.1.1))

private theorem stem_split {P : Parameters} {X : Low.Sample P} (hX : X.Charts)
    {s : History.Word} {B : MixRow X s} {C : MixPanel B} {σ : Times} (F : MixFocus C σ)
    (M : Finset (MixName s))
    (hStem : ∀ z ∈ M, (F.stem.plug (.leaf F.last)).labels.count z = 1)
    (hSideM : ∀ o ∈ mixSide s, Sum.inl (Sum.inl o) ∈ M)
    (hMarkM : ∀ b, mark B.i b ∈ M) (hCurM : ∀ b, B.current b ∈ M) :
    (∫ w, F.H w * F.W w ∂F.μ) =
      F.stem.anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s F.last M
          (reachPair X s B (C.tree σ) M) (fun _ => 1) -
        F.stem.anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s F.last M
          (reachBase X s B (C.tree σ) M) (anchorPredictor X.D X.ht.1 B.p) := by
  rw [F.stem.anchoredNamed_sideLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s F.last
      M _ (fun _ => 1) measurable_const (fun _ => norm_one.le) hStem,
    F.stem.anchoredNamed_sideLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s F.last
      M _ (anchorPredictor X.D X.ht.1 B.p) (anchorPredictor_measurable X.D X.ht.1 B.p)
      (anchorPredictor_bound X.D X.ht.1 B.p) hStem,
    ← integral_sub
      (integrable_readNames_weight X.D X.ht.1 F.stem F.last M _ (fun _ => 1)
        measurable_const (fun _ => norm_one.le))
      (integrable_readNames_weight X.D X.ht.1 F.stem F.last M _ _
        (anchorPredictor_measurable X.D X.ht.1 B.p) (anchorPredictor_bound X.D X.ht.1 B.p))]
  refine integral_congr_ae (.of_forall fun w => ?_)
  let v := readNames M (F.stem.sideSpinShape F.last) (F.stem.readSideSpin F.last w)
  have hr : ∀ z (hz : z ∈ M), readAssignment v z = F.spins w z := fun z hz => read_mem _ hz
  have hG : X.mixG s B.x (old (readAssignment v)) = X.mixG s B.x (old (F.spins w)) :=
    mixG_congr hX s B.x _ _ (fun o ho => hr _ (hSideM o ho))
  have hW : markedFluctuation X.D B.i (C.tree σ) (readAssignment v) = F.W w := by
    unfold MixFocus.W markedFluctuation atPair
    rw [hr _ (hMarkM false), hr _ (hMarkM true)]
  change F.H w * F.W w = 1 * reachPair X s B (C.tree σ) M v -
    anchorPredictor X.D X.ht.1 B.p w.1.1 * reachBase X s B (C.tree σ) M v
  unfold reachPair reachBase MixFocus.H
  rw [hG, hW, hr _ (hCurM false), hr _ (hCurM true)]
  ring

private theorem forest_count {s : History.Word} (S : Spine (MixName s)) (p : ClockLevel)
    (D : CompactForest (MixName s)) (z : MixName s)
    (hc : (S.plug (.fork p D)).labels.count z = 1) (hz : z ∈ CompactTree.forestLabels D) :
    (forestShapeLabels (forestShapeOf D).1).count z = 1 := by
  rw [← labels_realizeForest _ (forestShapeOf D).2, realize_forestShapeOf]
  rw [Spine.plug_labels, Multiset.count_add] at hc
  have hpos : 0 < (CompactTree.forestLabels D).count z := Multiset.count_pos.mpr hz
  change S.labels.count z + (CompactTree.forestLabels D).count z = 1 at hc
  omega

private theorem fork_zero {P : Parameters} {X : Low.Sample P} (hX : X.Charts)
    {s : History.Word} (B : MixRow X s) (U : MixTree s)
    (S : Spine (MixName s)) (D : CompactForest (MixName s)) (x : MixName s)
    (hx : x ∈ CompactTree.forestLabels D)
    (hFwd : (S.plug (.fork B.p D)).forward 0) (hN : (S.plug (.fork B.p D)).labels.Nodup)
    (M : Finset (MixName s)) (hM : ∀ z ∈ M, (S.plug (.fork B.p D)).labels.count z = 1)
    (hSideM : ∀ o ∈ mixSide s, Sum.inl (Sum.inl o) ∈ M)
    (hExt : ∀ o ∈ mixSide s, Sum.inl (Sum.inl o) ∈ S.labels)
    (hMarkM : ∀ b, mark B.i b ∈ M) (hMark : ∀ b, mark B.i b ∈ S.labels)
    (hCurM : ∀ b, B.current b ∈ M) (hCur : ∀ b, B.current b ∈ CompactTree.forestLabels D)
    (hSep : Scalar.separatedAtFork (B.current false) (B.current true) D) :
    (S.plug (.fork B.p D)).anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s x M
        (reachPair X s B U M) (fun _ => 1) -
      (S.plug (.fork B.p D)).anchoredNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s x M
        (reachBase X s B U M) (anchorPredictor X.D X.ht.1 B.p) = 0 := by
  have hClock := (S.clockOrdered_plug 0 (.fork B.p D)).mp hFwd
  have hDF : D.forward B.p := hClock.2.2.2
  have hAdapted : Measurable[anisotropicBrownianFiltration X.D.N (B.p : ℝ).toNNReal]
      (anchorPredictor X.D X.ht.1 B.p) :=
    (nativePairRead_measurable X.D X.ht.1 B.p _).comp
      (adapted_anisotropicNativeObservation (trialCompleted X.D X.ht.1) X.D.profile.val B.p)
  rw [CompactTree.anchoredNamed_at_fork _ _ _ S B.p D x hx hFwd hN M _ hM (fun _ => 1)
      measurable_const (fun _ => norm_one.le),
    CompactTree.anchoredNamed_at_fork _ _ _ S B.p D x hx hFwd hN M _ hM _ hAdapted
      (anchorPredictor_bound X.D X.ht.1 B.p)]
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) (forestShapeOf D).1
  let _ := S.forkLaw_probability (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s B.p D
  let side : Spine.SideOutcome X.D.N S → ℝ := fun v =>
    X.mixG s B.x (fun o => S.readSide v (Sum.inl o)) * markedFluctuation X.D B.i U (S.readSide v)
  let pt := forkPairTest X.D B.p (forestShapeOf D).1 (B.current false) (B.current true)
  have hS : ∀ z ∈ M, z ∈ S.labels → ∀ y : Spine.ForkSample X.D.N S D,
      readAssignment (readNames M (S.continuationShape (.fork B.p D)) (S.readFork B.p D y)) z =
        S.readSide y.2.1 z := fun z hz hzS y =>
    Spine.readFork_side S B.p D M z hz hzS (hM z hz) y
  have hA : ∀ b, ∀ y : Spine.ForkSample X.D.N S D,
      readAssignment (readNames M (S.continuationShape (.fork B.p D)) (S.readFork B.p D y))
        (B.current b) = Spine.readForkChild D y.2.2 (B.current b) := fun b y =>
    Spine.readFork_active S B.p D M _ (hCurM b) (hCur b) (hM _ (hCurM b)) y
  have hBase : ∀ y : Spine.ForkSample X.D.N S D,
      reachBase X s B U M (readNames M (S.continuationShape (.fork B.p D)) (S.readFork B.p D y)) =
        side y.2.1 := by
    intro y
    unfold reachBase
    have hG := mixG_congr hX s B.x
      (old (readAssignment (readNames M (S.continuationShape (.fork B.p D)) (S.readFork B.p D y))))
      (fun o => S.readSide y.2.1 (Sum.inl o))
      (fun o ho => hS _ (hSideM o ho) (hExt o ho) y)
    rw [hG]
    congr 1
    unfold markedFluctuation atPair
    rw [hS _ (hMarkM false) (hMark false) y, hS _ (hMarkM true) (hMark true) y]
  have hPair : ∀ y : Spine.ForkSample X.D.N S D,
      reachPair X s B U M (readNames M (S.continuationShape (.fork B.p D)) (S.readFork B.p D y)) =
        side y.2.1 * pt y.2.2 := by
    intro y
    unfold reachPair
    rw [hBase y, hA false y, hA true y]
    rfl
  have hBnd : ∀ v, ‖side v‖ ≤ ∑ w, ‖side w‖ := fun v =>
    Finset.single_le_sum (f := fun w => ‖side w‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
  have hZ := Spine.forkResidual_known_integral_zero X.D X.ht.1 S B.p D hDF
    (B.current false) (B.current true) hSep
    (forest_count S B.p D _ (hM _ (hCurM false)) (hCur false))
    (forest_count S B.p D _ (hM _ (hCurM true)) (hCur true))
    (fun z => side z.2) ((measurable_of_finite side).comp measurable_snd) (fun z => hBnd z.2)
  have hm1 : Measurable (fun y : Spine.ForkSample X.D.N S D => (1 : ℝ) * (side y.2.1 * pt y.2.2)) :=
    measurable_const.mul (((measurable_of_finite side).comp measurable_snd.fst).mul
      ((measurable_of_finite pt).comp measurable_snd.snd))
  have hm2 : Measurable (fun y : Spine.ForkSample X.D.N S D =>
      anchorPredictor X.D X.ht.1 B.p y.1 * side y.2.1) :=
    ((anchorPredictor_measurable X.D X.ht.1 B.p).comp measurable_fst).mul
      ((measurable_of_finite side).comp measurable_snd.fst)
  have hI1 : Integrable (fun y : Spine.ForkSample X.D.N S D => (1 : ℝ) * (side y.2.1 * pt y.2.2))
      (S.forkLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s B.p D) :=
    Integrable.of_bound hm1.aestronglyMeasurable ((∑ w, ‖side w‖) * 2) (.of_forall fun y => by
      rw [one_mul, norm_mul]
      exact mul_le_mul (hBnd y.2.1) (centeredDrawOverlap_bound X.D B.p _) (norm_nonneg _)
        ((norm_nonneg _).trans (hBnd y.2.1)))
  have hI2 : Integrable (fun y : Spine.ForkSample X.D.N S D =>
      anchorPredictor X.D X.ht.1 B.p y.1 * side y.2.1)
      (S.forkLaw (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s B.p D) :=
    Integrable.of_bound hm2.aestronglyMeasurable (2 * ∑ w, ‖side w‖) (.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul (anchorPredictor_bound X.D X.ht.1 B.p _) (hBnd y.2.1) (norm_nonneg _)
        (by norm_num))
  simp only [hBase, hPair]
  rw [← integral_sub hI1 hI2]
  refine (integral_congr_ae (.of_forall fun y => ?_)).trans hZ
  change _ = side y.2.1 * (pt y.2.2 - anchorPredictor X.D X.ht.1 B.p y.1)
  ring

private theorem anchoredNamed_focus {O : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (x : Name O) (T : CompactTree (Name O))
    (S : Spine (Name O)) (A : Multiset (Name O)) (M : Finset (Name O))
    (F : Assignment (Configuration n) M → ℝ)
    (W : AnisotropicDisorderBrownianSample n → ℝ)
    (h : T.focus x = some ⟨S, A⟩) :
    CompactTree.anchoredNamed D μ s x T M F W = S.anchoredNamed D μ s A M F W := by
  unfold CompactTree.anchoredNamed
  rw [h, Option.elim_some]

private theorem mem_labels_of_focus {Y : Type} (T : CompactTree Y) (x : Y) {F}
    (h : T.focus x = some F) : x ∈ T.labels := by
  by_contra hn
  have h0 := (T.focus_none x).mpr hn
  rw [h] at h0
  cases h0

private theorem mark_mem_tree {P : Parameters} {X : Low.Sample P} {s : History.Word}
    {B : MixRow X s} (C : MixPanel B) (σ : Times) (b : Bool) :
    mark B.i b ∈ (C.tree σ).labels := by
  have hRoute : C.R.tree.labels = (C.slots.map Prod.fst : Multiset (MixName s)) + B.root.labels :=
    Placement.route_names C.mem
  have hm : mark B.i b ∈ C.slots.map Prod.fst := by
    rw [C.fresh]
    cases b <;> simp [MarkedNames.marks]
  have hT : (C.tree σ).labels = C.R.tree.labels := by
    simp [MixPanel.tree, CompactTree.retime_labels]
  rw [hT, hRoute]
  exact Multiset.mem_add.mpr (Or.inl hm)

private theorem charge_zero {P : Parameters} {X : Low.Sample P} (hX : X.Charts)
    {s : History.Word} (B : MixRow X s) (C : MixPanel B) (σ : Times) (hValid : C.Valid σ)
    (F : MixFocus C σ) (S : Spine (MixName s)) (D : CompactForest (MixName s))
    (hDecomp : C.tree σ = S.plug (.fork B.p D))
    (hExt : ∀ o ∈ mixSide s, Sum.inl (Sum.inl o) ∈ S.labels)
    (hLab : F.label ∈ CompactTree.forestLabels D)
    (hCur : ∀ b, B.current b ∈ CompactTree.forestLabels D)
    (hSep : Scalar.separatedAtFork (B.current false) (B.current true) D)
    (hMark : ∀ b, mark B.i b ∈ S.labels) :
    (∫ w, F.H w * F.W w ∂F.μ) = 0 := by
  have hN : (S.plug (.fork B.p D)).labels.Nodup := hDecomp ▸ hValid.unique
  have hFwd : (S.plug (.fork B.p D)).forward 0 :=
    hDecomp ▸ Sites.forward 0 (C.tree σ) (Deletion.from_strict hValid.strict.2)
  let M : Finset (MixName s) := (S.plug (.fork B.p D)).labels.toFinset
  have hM : ∀ z ∈ M, (S.plug (.fork B.p D)).labels.count z = 1 := fun z hz =>
    Multiset.count_eq_one_of_mem hN (Multiset.mem_toFinset.mp hz)
  have hMS : ∀ z ∈ S.labels, z ∈ M := fun z hz => by
    refine Multiset.mem_toFinset.mpr ?_
    rw [Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inl hz)
  have hMD : ∀ z ∈ CompactTree.forestLabels D, z ∈ M := fun z hz => by
    refine Multiset.mem_toFinset.mpr ?_
    rw [Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inr hz)
  have hFocus : (S.plug (.fork B.p D)).focus F.label = some ⟨F.stem, F.last⟩ :=
    hDecomp ▸ F.focus
  have hE := (CompactTree.focus_facts _ _ _ hFocus).1
  have hStem : ∀ z ∈ M, (F.stem.plug (.leaf F.last)).labels.count z = 1 := fun z hz => by
    rw [← hE]
    exact hM z hz
  have hSideM : ∀ o ∈ mixSide s, Sum.inl (Sum.inl o) ∈ M := fun o ho => hMS _ (hExt o ho)
  rw [stem_split hX F M hStem hSideM (fun b => hMS _ (hMark b)) (fun b => hMD _ (hCur b)),
    ← anchoredNamed_focus _ _ _ _ _ _ _ _ _ _ hFocus,
    ← anchoredNamed_focus _ _ _ _ _ _ _ _ _ _ hFocus]
  exact fork_zero hX B (C.tree σ) S D F.label hLab hFwd hN M hM hSideM hExt
    (fun b => hMS _ (hMark b)) hMark (fun b => hMD _ (hCur b)) hCur hSep

public theorem MixedReach : SKSharp.Low.MixedReachStatement := by
  intro P c X hX hData hFork hRead s B C σ hLive
  by_contra hNo
  have hValid := (hData s B C).2.2.2 σ hLive
  obtain ⟨F⟩ := (hRead s B C σ).1 hLive
  have hCharge := ((hRead s B C σ).2 F).2.2
  obtain ⟨S, D, hDecomp, hExt, hThrough, hCur, hSep⟩ := hFork s B C σ hLive
  have hTree : (C.tree σ).labels = S.labels + CompactTree.forestLabels D := by
    rw [hDecomp, Spine.plug_labels]
    rfl
  have hMark : ∀ b, mark B.i b ∈ S.labels := fun b => by
    have hm := mark_mem_tree C σ b
    have hOff : mark B.i b ∉ CompactTree.forestLabels D := fun h =>
      hNo ⟨b, (hThrough _ hm).mpr h⟩
    rw [hTree] at hm
    exact (Multiset.mem_add.mp hm).resolve_right hOff
  have hLab : F.label ∈ CompactTree.forestLabels D :=
    (hThrough _ (mem_labels_of_focus _ _ F.focus)).mp F.through
  have hZero := charge_zero hX B C σ hValid F S D hDecomp hExt hLab hCur hSep hMark
  apply hLive.2
  change C.coeff σ * B.charge (C.tree σ) = 0
  rw [hCharge, hZero, mul_zero]

end

end SKSharp.Lower.Proofs
