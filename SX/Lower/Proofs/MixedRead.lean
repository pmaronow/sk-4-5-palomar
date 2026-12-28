module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.Placement LowerFork Cavity
open SKSharp.Thermal

noncomputable section

local instance (priority := 2000) {O : Type} :
    DecidableEq (Heat.MarkedNames.Name O) := Classical.decEq _
local instance (priority := 2000) {s : History.Word} : DecidableEq (JointName s.length) :=
  fun a b => Classical.propDecidable (a = b)

set_option maxHeartbeats 1000000

private theorem pred_adapted (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    Measurable[anisotropicBrownianFiltration D.N (p : ℝ).toNNReal] (anchorPredictor D ht p) :=
  (nativePairRead_measurable D ht p _).comp
    (adapted_anisotropicNativeObservation (trialCompleted D ht) D.profile.val p)

private theorem named_swap {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (S : Spine X) (q : ClockLevel) (P : CompactForest X)
    (x y : X) (hx : x ∈ CompactTree.forestLabels P) (hy : y ∈ CompactTree.forestLabels P)
    (hT : (S.plug (.fork q P)).forward 0) (hn : (S.plug (.fork q P)).labels.Nodup)
    (M : Finset X) (F : Assignment (Configuration n) M → ℝ)
    (hM : ∀ z ∈ M, (S.plug (.fork q P)).labels.count z = 1)
    (W : AnisotropicDisorderBrownianSample n → ℝ)
    (hW : Measurable[anisotropicBrownianFiltration n (q : ℝ).toNNReal] W) {C : ℝ}
    (hB : ∀ ω, ‖W ω‖ ≤ C) :
    (S.plug (.fork q P)).anchoredNamed D μ s x M F W =
      (S.plug (.fork q P)).anchoredNamed D μ s y M F W :=
  (CompactTree.anchoredNamed_at_fork D μ s S q P x hx hT hn M F hM W hW hB).trans
    (CompactTree.anchoredNamed_at_fork D μ s S q P y hy hT hn M F hM W hW hB).symm

private theorem proj_on_focus {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (p : Level) (a : O) (i : ℕ) (M : Finset (Name O))
    (T : CompactTree (Name O)) (x : Name O) (S : Spine (Name O)) (A : Multiset (Name O))
    (hfoc : T.focus x = some ⟨S, A⟩) (hTo : T.forward 0) (hTn : T.labels.Nodup)
    (ha : Sum.inl a ∈ T.labels)
    (hswap : T.anchoredNamed (trialCompleted D ht) D.profile.val D.s (.inl a) M
        (mixedProjectedTest D G i M T) (anchorPredictor D ht p) =
      T.anchoredNamed (trialCompleted D ht) D.profile.val D.s x M
        (mixedProjectedTest D G i M T) (anchorPredictor D ht p))
    (R : Finset O) (hG : ∀ f g, (∀ x ∈ R, f x = g x) → G f = G g)
    (hRM : ∀ x ∈ R, Sum.inl x ∈ M) (hM : ∀ x ∈ M, x ∈ T.labels)
    (hi₁ : mark i false ∈ M) (hi₂ : mark i true ∈ M) :
    mixedProjectedMoment D ht G p a i M T =
      ∫ z, anchorPredictor D ht p z.1.1 *
        (G (old (anchoredSpins D S A z)) * markedFluctuation D i T (anchoredSpins D S A z))
        ∂anchoredLaw D ht S := by
  have hT : T = S.plug (.leaf A) := (T.focus_facts x _ hfoc).1
  have hCount : ∀ y ∈ M, (S.plug (.leaf A)).labels.count y = 1 := by
    intro y hy
    rw [← hT]
    exact Multiset.count_eq_one_of_mem hTn (hM y hy)
  unfold mixedProjectedMoment
  rw [clippedAnchorNamed_eq _ _ _ _ T hTo _ _ _ hTn ha, hswap, CompactTree.anchoredNamed, hfoc,
    Option.elim_some,
    S.anchoredNamed_sideLaw _ _ _ A M _ _ (anchorPredictor_measurable _ _ _)
      (anchorPredictor_bound _ _ _) hCount]
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only [mixedProjectedTest]
    let v := readNames M (S.sideSpinShape A) (S.readSideSpin A z)
    have hG' : G (old (readAssignment v)) = G (old (anchoredSpins D S A z)) :=
      hG _ _ (fun x hx => read_mem _ (hRM x hx))
    have hI₁ : readAssignment v (mark i false) = anchoredSpins D S A z (mark i false) :=
      read_mem _ hi₁
    have hI₂ : readAssignment v (mark i true) = anchoredSpins D S A z (mark i true) :=
      read_mem _ hi₂
    change anchorPredictor D ht p z.1.1 *
      (G (old (readAssignment v)) * markedFluctuation D i T (readAssignment v)) = _
    rw [hG']
    unfold markedFluctuation atPair
    rw [hI₁, hI₂]

private theorem prod_on_focus {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i j : ℕ) (hij : i ≠ j) (T : CompactTree (Name O))
    (S : Spine (Name O)) (A : Multiset (Name O)) (hT : T = S.plug (.leaf A))
    (hS : S.ordered 0) (hn : T.labels.Nodup) :
    productMoment D ht G {i, j} T =
      ∫ z, (G (old (anchoredSpins D S A z)) * markedFluctuation D i T (anchoredSpins D S A z)) *
        markedFluctuation D j T (anchoredSpins D S A z) ∂anchoredLaw D ht S := by
  subst hT
  exact productMoment_anchored D ht G i j hij S hS A hn

private theorem obs_on_focus {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O))
    (S : Spine (Name O)) (A : Multiset (Name O)) (hT : T = S.plug (.leaf A))
    (hS : S.ordered 0) (hn : T.labels.Nodup) :
    observedCharge D ht G i T =
      ∫ z, G (old (anchoredSpins D S A z)) * markedFluctuation D i T (anchoredSpins D S A z)
        ∂anchoredLaw D ht S := by
  subst hT
  exact observedCharge_anchored D ht G i S hS A hn

private theorem ordered_of_focus {X : Type} (T : CompactTree X) (S : Spine X) (A : Multiset X)
    (hT : T = S.plug (.leaf A)) (hTo : T.forward 0) : S.ordered 0 := by
  subst hT
  exact ((S.clockOrdered_plug 0 (.leaf A)).mp hTo).1

private theorem mem_labels_of_focus {X : Type} (T : CompactTree X) (x : X) {F}
    (h : T.focus x = some F) : x ∈ T.labels := by
  by_contra hn
  have h0 := (T.focus_none x).mpr hn
  rw [h] at h0
  cases h0

end

public theorem MixedRead : SKSharp.Low.MixedReadStatement := by
  intro P c X hCharts hData hFork s B C σ
  constructor
  · intro hLive
    obtain ⟨S,D,hTree,hSide,hThrough,hCurrent,hSep⟩ := hFork s B C σ hLive
    have hV := (hData s B C).2.2.2 σ hLive
    have hLabel0 : B.current false ∈ (C.tree σ).labels := by
      rw [hTree]
      apply S.mem_plug
      simpa only [CompactTree.labels] using hCurrent false
    obtain ⟨A,hFocus,hEq,hLast,hOmit⟩ :=
      (C.tree σ).focus_of_nodup (B.current false) hV.unique hLabel0
    refine ⟨⟨hLive,B.current false,A.stem,A.terminal,hFocus,?_⟩⟩
    have hD : B.current false ∈ CompactTree.forestLabels D := hCurrent false
    have hLabel : B.current false ∈ (C.tree σ).labels := hLabel0
    exact (hThrough (B.current false) hLabel).2 hD
  · intro F
    have hprob : IsProbabilityMeasure F.μ :=
      Heat.Sites.anchoredLaw_probability X.D X.ht.1 F.stem
    let _ := hprob
    obtain ⟨M,hM⟩ := hCharts.bounded s
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (X.test s B.x (fun _ => default))) (hM _ _)
    have hMspin := Heat.Sites.anchoredSpins_function_measurable X.D F.stem F.last
      (fun w => X.mixG s B.x (Heat.Sites.old w) *
        (overlap X.D.N (w (B.current false)) (w (B.current true)) -
          expectedSelfOverlap X.D B.p))
    have hGspin := Heat.Sites.anchoredSpins_function_measurable X.D F.stem F.last
      (fun w => X.mixG s B.x (Heat.Sites.old w))
    have hPred : Measurable (fun w : F.Ω =>
        anchorPredictor X.D X.ht.1 B.p w.1.1) :=
      (Heat.Sites.anchorPredictor_measurable X.D X.ht.1 B.p).comp measurable_fst.fst
    have hHm : Measurable F.H := by
      have he : F.H = fun w =>
          (X.mixG s B.x (Heat.Sites.old (F.spins w)) *
            (overlap X.D.N (F.spins w (B.current false)) (F.spins w (B.current true)) -
              expectedSelfOverlap X.D B.p)) -
          X.mixG s B.x (Heat.Sites.old (F.spins w)) * anchorPredictor X.D X.ht.1 B.p w.1.1 := by
        funext w
        change X.mixG s B.x (old (F.spins w)) *
          ((overlap X.D.N (F.spins w (B.current false)) (F.spins w (B.current true)) -
              expectedSelfOverlap X.D B.p) - anchorPredictor X.D X.ht.1 B.p w.1.1) = _
        ring
      rw [he]
      exact hMspin.sub (hGspin.mul hPred)
    have hHb : ∀ w : F.Ω, ‖F.H w‖ ≤ 4 * M := by
      intro w
      have hG : ‖X.mixG s B.x (Heat.Sites.old (F.spins w))‖ ≤ M := by
        rw [Real.norm_eq_abs]
        change |X.test s B.x
          ((fun o => F.spins w (Sum.inl o)) ∘ jointInclusion (JointName s.length))| ≤ M
        exact hM _ _
      have hcenter : ‖centeredDrawOverlap X.D B.p
          (F.spins w (B.current false),F.spins w (B.current true))‖ ≤ 2 :=
        Heat.centeredDrawOverlap_bound X.D B.p _
      have hpred : ‖anchorPredictor X.D X.ht.1 B.p w.1.1‖ ≤ 2 :=
        Heat.Sites.anchorPredictor_bound X.D X.ht.1 B.p _
      have hsub : ‖centeredDrawOverlap X.D B.p
          (F.spins w (B.current false),F.spins w (B.current true)) -
          anchorPredictor X.D X.ht.1 B.p w.1.1‖ ≤ 4 := by
        exact (norm_sub_le _ _).trans (by linarith)
      have he : F.H w = X.mixG s B.x (Heat.Sites.old (F.spins w)) *
          (centeredDrawOverlap X.D B.p
            (F.spins w (B.current false),F.spins w (B.current true)) -
            anchorPredictor X.D X.ht.1 B.p w.1.1) := by
        change X.mixG s B.x (old (F.spins w)) *
          ((overlap X.D.N (F.spins w (B.current false)) (F.spins w (B.current true)) -
              expectedSelfOverlap X.D B.p) - anchorPredictor X.D X.ht.1 B.p w.1.1) = _
        simp only [centeredDrawOverlap]
      calc
        ‖F.H w‖ = ‖X.mixG s B.x (Heat.Sites.old (F.spins w)) *
            (centeredDrawOverlap X.D B.p
              (F.spins w (B.current false),F.spins w (B.current true)) -
              anchorPredictor X.D X.ht.1 B.p w.1.1)‖ := congrArg norm he
        _ = ‖X.mixG s B.x (Heat.Sites.old (F.spins w))‖ *
            ‖centeredDrawOverlap X.D B.p
              (F.spins w (B.current false),F.spins w (B.current true)) -
              anchorPredictor X.D X.ht.1 B.p w.1.1‖ := norm_mul _ _
        _ ≤ M * 4 := mul_le_mul hG hsub (norm_nonneg _) hM0
        _ = 4*M := by ring
    have hHp : MemLp F.H 2 F.μ :=
      MemLp.of_bound hHm.aestronglyMeasurable (4*M) (.of_forall hHb)
    have hWm : Measurable F.W :=
      Heat.Sites.anchoredSpins_function_measurable X.D F.stem F.last
        (fun w => markedFluctuation X.D B.i (C.tree σ) w)
    have hWb : ∀ w : F.Ω, ‖F.W w‖ ≤ 2 := by
      intro w
      rw [Real.norm_eq_abs]
      exact Heat.Sites.markedFluctuation_abs_le_two X.D (C.tree σ) B.i (F.spins w)
    have hWp : MemLp F.W 2 F.μ :=
      MemLp.of_bound hWm.aestronglyMeasurable 2 (.of_forall hWb)
    refine ⟨hHp,hWp,?_⟩
    have hV := (hData s B C).2.2.2 σ F.live
    obtain ⟨S,D,hTree,hSide,hThrough,hCurrent,hSep⟩ := hFork s B C σ F.live
    have hTo : (C.tree σ).forward 0 :=
      Heat.Sites.forward 0 (C.tree σ) (Heat.Deletion.from_strict hV.strict.2)
    have hRouteLabels : (C.tree σ).labels =
        (↑((marks (O := SKSharp.Low.MixOld s) B.i) ++
          (marks (O := SKSharp.Low.MixOld s) B.j)) : Multiset (SKSharp.Low.MixName s)) + B.root.labels := by
      change (C.R.tree.retimeClocks σ).labels = _
      rw [CompactTree.retime_labels, Placement.route_names C.mem, C.fresh]
    have hMark (b : Bool) : mark B.i b ∈ (C.tree σ).labels := by
      rw [hRouteLabels]
      apply Multiset.mem_add.mpr
      left
      cases b <;> simp [marks]
    have hOldLabel (o : JointName s.length) (ho : o ∈ SKSharp.Low.mixSide s) :
        Sum.inl (Sum.inl o) ∈ (C.tree σ).labels := by
      rw [hTree,Spine.plug_labels]
      exact Multiset.mem_add.mpr (Or.inl (hSide o ho))
    have hMlabels : ∀ z ∈ SKSharp.Low.mixNames s B.i, z ∈ (C.tree σ).labels := by
      intro z hz
      have hz' : z ∈ projectedNames (jointInclusion (JointName s.length)) (SKSharp.Low.mixSide s) B.i := by
        exact hz
      simp only [projectedNames, Finset.mem_union, Finset.mem_map] at hz'
      rcases hz' with hzOld | hzMark
      · obtain ⟨o,ho,hzEq⟩ := hzOld
        subst z
        have ho' : o ∈ SKSharp.Low.mixSide s := ho
        simpa [jointInclusion] using hOldLabel o ho'
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzMark
        rcases hzMark with hzI | hzI
        · subst z
          exact hMark false
        · rw [hzI]
          exact hMark true
    let a : SKSharp.Low.MixName s := .inl (SKSharp.Low.mixMoving s false)
    have haRoot : a ∈ B.root.labels := by
      simp [a,SKSharp.Low.MixRow.root,SKSharp.Low.Sample.mixRoot,SKSharp.Low.mixMoving,comb_labels]
    have haT : a ∈ (C.tree σ).labels := by
      rw [hRouteLabels]
      exact Multiset.mem_add.mpr (Or.inr haRoot)
    obtain ⟨A0,hFocus0,hEq0,hLast0,hOmit0⟩ :=
      (C.tree σ).focus_of_nodup a hV.unique haT
    have hShare : (C.tree σ).shareLeaf a a := by
      rw [hEq0,A0.stem.shareLeaf_plug (.leaf A0.terminal) a a hOmit0]
      simp [CompactTree.shareLeaf,hLast0]
    have hLevel : (C.tree σ).sharedLevel a a = 1 :=
      (C.tree σ).sharedLevel_eq_one_of_share a a hV.unique hShare
    have hThrough0 : C.through σ a := by
      change B.p ≤ (C.tree σ).sharedLevel a a
      rw [hLevel]
      exact B.p.property.2
    have hA0D : a ∈ CompactTree.forestLabels D := (hThrough a haT).mp hThrough0

    have hFL : F.label ∈ (C.tree σ).labels := mem_labels_of_focus _ _ F.focus
    have hFD : F.label ∈ CompactTree.forestLabels D := (hThrough F.label hFL).mp F.through
    have hTeq : C.tree σ = F.stem.plug (.leaf F.last) :=
      ((C.tree σ).focus_facts F.label _ F.focus).1
    have hSord : F.stem.ordered 0 := ordered_of_focus _ _ _ hTeq hTo

    let R : Finset (SKSharp.Low.MixOld s) :=
      (SKSharp.Low.mixSide s).map ⟨Sum.inl, Sum.inl_injective⟩
    have hGR : ∀ f g : SKSharp.Low.MixOld s → Configuration X.D.N,
        (∀ x ∈ R, f x = g x) → X.mixG s B.x f = X.mixG s B.x g := by
      intro f g h
      apply hCharts.ignore s B.x (f ∘ jointInclusion (JointName s.length))
        (g ∘ jointInclusion (JointName s.length))
      intro o h1 h2
      apply h
      simp only [R, Finset.mem_map, Function.Embedding.coeFn_mk]
      refine ⟨o, ?_, rfl⟩
      simp only [SKSharp.Low.mixSide, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases o with ⟨o1, o2⟩
      cases o1 with
      | none => cases o2 <;> simp_all
      | some _ => simp
    have hRM : ∀ x ∈ R, Sum.inl x ∈ SKSharp.Low.mixNames s B.i := by
      intro x hx
      simp only [R, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
      obtain ⟨o, ho, rfl⟩ := hx
      change _ ∈ projectedNames (jointInclusion (JointName s.length)) (SKSharp.Low.mixSide s) B.i
      simp only [projectedNames, Finset.mem_union, Finset.mem_map]
      left
      exact ⟨o, ho, rfl⟩
    have hi₁ : mark B.i false ∈ SKSharp.Low.mixNames s B.i := by
      change _ ∈ projectedNames (jointInclusion (JointName s.length)) (SKSharp.Low.mixSide s) B.i
      simp [projectedNames]
    have hi₂ : mark B.i true ∈ SKSharp.Low.mixNames s B.i := by
      change _ ∈ projectedNames (jointInclusion (JointName s.length)) (SKSharp.Low.mixSide s) B.i
      simp [projectedNames]

    have hswap := named_swap (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s S B.p D a F.label
      hA0D hFD (hTree ▸ hTo) (hTree ▸ hV.unique) (SKSharp.Low.mixNames s B.i)
      (mixedProjectedTest X.D (X.mixG s B.x) B.i (SKSharp.Low.mixNames s B.i) (C.tree σ))
      (fun z hz => by
        rw [← hTree]
        convert Multiset.count_eq_one_of_mem hV.unique (hMlabels z hz))
      (anchorPredictor X.D X.ht.1 B.p) (pred_adapted X.D X.ht.1 B.p)
      (anchorPredictor_bound X.D X.ht.1 B.p)
    rw [← hTree] at hswap
    have hProj := proj_on_focus X.D X.ht.1 (X.mixG s B.x) B.p (SKSharp.Low.mixMoving s false) B.i
      (SKSharp.Low.mixNames s B.i) (C.tree σ) F.label F.stem F.last F.focus hTo hV.unique haT
      hswap R hGR hRM hMlabels hi₁ hi₂
    have hp1 : X.mark s B.e B.x < 1 := by
      have h := hCharts.strict s (by unfold SKSharp.Low.depth; have := B.hs; omega) B.e B.x B.hx
      obtain ⟨_, hall⟩ := h
      exact (hall (X.mark s B.e B.x) (by simp [SKSharp.Low.Sample.times])).1.2
    have hInt1 : Integrable (fun z => X.mixG s B.x (old (anchoredSpins X.D F.stem F.last z)) *
        (overlap X.D.N (anchoredSpins X.D F.stem F.last z (B.current false))
          (anchoredSpins X.D F.stem F.last z (B.current true)) - expectedSelfOverlap X.D B.p) *
        markedFluctuation X.D B.i (C.tree σ) (anchoredSpins X.D F.stem F.last z))
        (anchoredLaw X.D X.ht.1 F.stem) :=
      anchoredSpins_function_integrable X.D X.ht.1 F.stem F.last
        (fun w => X.mixG s B.x (old w) * (overlap X.D.N (w (B.current false)) (w (B.current true)) -
          expectedSelfOverlap X.D B.p) * markedFluctuation X.D B.i (C.tree σ) w)
    have hInt2 : Integrable (fun z => anchorPredictor X.D X.ht.1 B.p z.1.1 *
        (X.mixG s B.x (old (anchoredSpins X.D F.stem F.last z)) *
          markedFluctuation X.D B.i (C.tree σ) (anchoredSpins X.D F.stem F.last z)))
        (anchoredLaw X.D X.ht.1 F.stem) :=
      anchoredSpins_projection_integrable X.D X.ht.1 F.stem F.last
        (fun w => X.mixG s B.x (old w) * markedFluctuation X.D B.i (C.tree σ) w) B.p
    have hfirst : (if B.aug then
          clippedProductMoment X.D X.ht.1 X.D.profile.val (X.mixJ s B.e B.x) {B.i} (C.tree σ)
        else clippedProductMoment X.D X.ht.1 X.D.profile.val (X.mixG s B.x) {B.i, B.j}
          (C.tree σ)) =
        ∫ z, X.mixG s B.x (old (anchoredSpins X.D F.stem F.last z)) *
          (overlap X.D.N (anchoredSpins X.D F.stem F.last z (B.current false))
            (anchoredSpins X.D F.stem F.last z (B.current true)) - expectedSelfOverlap X.D B.p) *
          markedFluctuation X.D B.i (C.tree σ) (anchoredSpins X.D F.stem F.last z)
          ∂anchoredLaw X.D X.ht.1 F.stem := by
      cases hA : B.aug
      · have hq : B.q = X.mark s B.e B.x := by
          have h := B.time
          rw [hA] at h
          simpa using h
        have hnot : ¬ (C.tree σ).shareLeaf (mark B.j false) (mark B.j true) := by
          intro hsh
          have h1 := (C.tree σ).sharedLevel_eq_one_of_share _ _ hV.unique hsh
          rw [hV.stamp, hq] at h1
          rw [h1] at hp1
          exact lt_irrefl _ hp1
        rw [ite_eq_right (by simp),clippedProductMoment_eq _ _ _ _ _ hTo,
          prod_on_focus X.D X.ht.1 _ B.i B.j B.ne _ F.stem F.last hTeq hSord hV.unique]
        apply integral_congr_ae
        refine .of_forall fun z => ?_
        simp only [markedFluctuation, hnot, ite_false, atPair, hV.stamp, hq,
          SKSharp.Low.MixRow.current, hA, SKSharp.Low.MixRow.p, Bool.false_eq_true]
        ring
      · rw [ite_eq_left rfl,clippedProductMoment_eq _ _ _ _ _ hTo,
          productMoment_one_eq_observedCharge,
          obs_on_focus X.D X.ht.1 _ B.i _ F.stem F.last hTeq hSord hV.unique]
        apply integral_congr_ae
        refine .of_forall fun z => ?_
        simp only [SKSharp.Low.Sample.mixJ, augmentedMixedTest, centeredDrawOverlap,
          SKSharp.Low.MixRow.current, hA, ite_true, SKSharp.Low.MixRow.p]
    have key : B.charge (C.tree σ) = (if B.aug then
          clippedProductMoment X.D X.ht.1 X.D.profile.val (X.mixJ s B.e B.x) {B.i} (C.tree σ)
        else clippedProductMoment X.D X.ht.1 X.D.profile.val (X.mixG s B.x) {B.i, B.j}
          (C.tree σ)) -
        mixedProjectedMoment X.D X.ht.1 (X.mixG s B.x) B.p (SKSharp.Low.mixMoving s false) B.i
          (SKSharp.Low.mixNames s B.i) (C.tree σ) := rfl
    rw [key, hfirst, hProj, ← integral_sub hInt1 hInt2]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    simp only [SKSharp.Low.MixFocus.H, SKSharp.Low.MixFocus.W, SKSharp.Low.MixFocus.spins]
    ring

end SKSharp.Lower.Proofs
