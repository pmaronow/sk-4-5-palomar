module
public import SKUpper.Assemblies.III.RouteSingleForkNativePairRoster
public import SKUpper.Assemblies.III.RouteSingleForkNativeTwoMeans
public import SKUpper.Assemblies.III.RouteSingleForkNativeSquareCeilings
import all SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import all SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
import all SKUpper.Assemblies.III.RouteSingleForkNativeChildTransport
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route

open Marked.NativeSchedule NativeCut

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open private pairMeet_flip from SKUpper.Assemblies.III.RouteSingleForkContinuingChildren
open private originalTree_eq_cut from SKUpper.Assemblies.III.RouteSingleForkNativeCut
open private chartClock_relevelTo clockChild_retime from SKUpper.Assemblies.III.RouteSingleForkNativeChartTransport

private theorem tail_law_projection {D : Trial} {k c d : ℕ} (G : OriginalTree k)
    (B : NativeCut c G.depth) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (h : G.tree = B.plug (P.plug U)) :
    let R := physicalRow D
    let μ := chartEntranceLaw B P U R G.level
    let e := observedLabels G B (P.plug U) h
    (μ ⊗ₘ Kernel.prodMkLeft (B.SideSpins D.N) (NativeCut.terminalKernel R G.level U)).map
      (B.tailNamedSpins P U e) = physicalSpinsLaw D G := by
  intro R μ e
  let V := P.plug U
  have hLaw := B.rawLaw_eq_unaryAdvance_childProduct P U R (physicalSourceRow_admissible D)
    G.level G.schedule.1 G.schedule.2.1 G.schedule.2.2
  have hState := B.stemLaw_eq_unaryAdvance P U R (physicalSourceRow_admissible D)
    G.level G.schedule.1 G.schedule.2.1 G.schedule.2.2
  change μ = _ at hState
  change (rawLaw R G.level (B.plug V)).map (B.tailRawRead P U R G.level) =
    _ ⊗ₘ Kernel.prodMkLeft (B.SideSpins D.N) (NativeCut.terminalKernel R G.level U) at hLaw
  rw [← hState] at hLaw
  rw [← hLaw,Measure.map_map (B.tailNamedSpins_measurable P U e) (B.tailRawRead_measurable P U R G.level)]
  have readEq : B.tailNamedSpins P U e ∘ B.tailRawRead P U R G.level =
      fun z => fun i => spinAt (e i) z.2 :=
    funext fun z => B.tailNamedSpins_tailRawRead P U R G.level e z
  rw [readEq]
  exact (congrArg (physicalSpinsLaw D) (originalTree_eq_cut G B V h)).symm

private theorem cut_law_projection {D : Trial} {k d : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (anchor mate : Fin k)
    (C : NativeCut d X.history.original.depth) (U : FiniteTerminalGenealogy d)
    (h : X.history.original.tree = C.plug U) (u : SpinAddress U)
    (hPath : observedLabels X.history.original C U h (X.original anchor) = C.suffixLeaf U u)
    (hClock : X.history.original.level d = pairMeet X.history.original (X.original anchor,X.original mate)) :
    let G := X.history.original
    let R := physicalRow D
    let e := observedLabels G C U h
    (((rawLaw R G.level C.stem).map (C.stemRead R G.level)) ⊗ₘ Kernel.prodMkLeft (C.SideSpins D.N)
        ((clockChildProduct R G.level U).map (labelTerminalSamples U))).map (C.namedSpins U e) =
      physicalSpinsLaw D G := by
  intro G R e
  rw [← physicalSummandLaw_eq_clockChildProduct D X anchor mate C U h u hPath hClock,
    Measure.map_map (C.namedSpins_measurable U e) (C.observedRead_measurable U e 0)]
  have hRead : C.namedSpins U e ∘ (C.observedRead U e (0 : Fin 3)) =
      (fun y : ObservedTreeSample D.N X.arity 3 => y.2.1) :=
    funext fun y => C.namedSpins_observedRead U e 0 y
  rw [hRead,physicalSummand_map_spins]

private theorem tail_pair_square_le (endpoint : PhysicalSourceEndpointStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {d c : ℕ} {H : HistoryTree 2} (X : ConnectedSummand H)
    (C : NativeCut d X.history.original.depth) (B : NativeCut c X.history.original.depth)
    (U : FiniteTerminalGenealogy d) (P : UnaryTail d c)
    (h : X.history.original.tree = C.plug U) (hT : X.history.original.tree = B.plug (P.plug U))
    (u : SpinAddress U)
    (hPath : observedLabels X.history.original C U h (X.original 0) = C.suffixLeaf U u)
    (hClock : X.history.original.level d = pairMeet X.history.original (X.original 0,X.original 1))
    (ab : Fin X.arity × Fin X.arity) (distinct : ab.1 ≠ ab.2) :
    let G := X.history.original
    let R := physicalRow D
    let μ := chartEntranceLaw B P U R G.level
    let e := observedLabels G B (P.plug U) hT
    (∫ z, physicalRawPair D G ab (B.tailNamedSpins P U e z)^2
      ∂(μ ⊗ₘ Kernel.prodMkLeft (B.SideSpins D.N) (NativeCut.terminalKernel R G.level U))) ≤
      singleForkReplicaDefectV4 D (pairMeet G ab) := by
  intro G R μ e
  let f := fun σ => (physicalRawPair D G ab σ)^2
  have hf : Measurable f := measurable_of_finite _
  change (∫ z, f (B.tailNamedSpins P U e z) ∂_) ≤ _
  rw [← integral_map (B.tailNamedSpins_measurable P U e).aemeasurable hf.aestronglyMeasurable,
    tail_law_projection G B P U hT,
    ← cut_law_projection X 0 1 C U h u hPath hClock,
    integral_map (C.namedSpins_measurable U (observedLabels G C U h)).aemeasurable hf.aestronglyMeasurable]
  exact physicalNativeCut_pairSquare_le endpoint domain hρ X 0 1 C U h u hPath hClock ab distinct

private theorem tailLaw_finite {m d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (hR : AdmissibleRow R)
    (clock : ℕ → Level) (hc : Antitone clock) (h0 : clock 0 = 1) (hj : clock j = 0) :
    IsFiniteMeasure (chartEntranceLaw B P U R clock) := by
  let row := Marked.normalizedRowLawsV3.1 m R hR
  let _ : IsProbabilityMeasure (rawLaw R clock (B.plug (P.plug U))) :=
    row.2.2.2.2.2.2.2 j clock (B.plug (P.plug U)) h0 hc hj
  let V := P.plug U
  have h := B.rawRead_measurable V R clock id measurable_id
  have hp := P.entrance_measurable U R clock
  have hm : Measurable (fun z : Marked.RawSample m (B.plug V) =>
      let w := B.rawRead V R clock id z
      (w.1.1,P.entrance R clock U (w.1.2,w.2))) :=
    h.fst.fst.prodMk (hp.comp (h.fst.snd.prodMk h.snd))
  let _ : IsProbabilityMeasure (chartEntranceLaw B P U R clock) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  infer_instance

variable {D : Trial} {choices : SourceChoices D}
variable (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)

theorem singleForkStrictSplitPhysicalVariation
    (endpoint : PhysicalSourceEndpointStatement) {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (pay : singleForkScheduledFlatPayoff g J a.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      a.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i))
    (split :
      let w := shapeParams J.shapeKey.1 x
      let v := shapeParams J.shapeKey.2 y
      let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
      ∃ i j : Fin X.arity, (i = X.first.1 ∨ i = X.first.2) ∧ (j = X.second.1 ∨ j = X.second.2) ∧
        pairMeet X.history.original (i,j) = a.val) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let cell := singleForkScheduledClockCell J w v
    let val := singleForkFinalPhysicalReadout J w v
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
    let D₁ := singleForkReplicaDefectV4 D (pairMeet X.history.original X.first)
    let D₂ := singleForkReplicaDefectV4 D (pairMeet X.history.original X.second)
    (∀ q ∈ cell, |val q| ≤ Real.sqrt D₁ * Real.sqrt D₂) ∧
      eVariationOn val cell ≤ ENNReal.ofReal (Real.sqrt D₁ * Real.sqrt D₂) := by
  intro w v cell val X D₁ D₂
  have distinct : X.first.1 ≠ X.first.2 ∧ X.second.1 ≠ X.second.2 := by
    let p := singleForkFinalFiberAt J w v a
    let U := J.firstCell.append p.val.1
    let V := J.secondCell.append p
    exact ⟨fun h => U.distinct (V.keep.spin_injective h),V.distinct⟩
  let Q := singleForkChartClock J w v
  let Y (q : SingleForkExterior) := singleForkFinalSummand J (singleForkFinalFiberAt J w v q)
  let T := singleForkChartTree J
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  obtain ⟨ho,ha,⟨r₁,r₂,hr₁,hr₂⟩⟩ := singleForkFinal_payingMeetLevels J g x y a pay
  have ho' : shapePoint a J.shapeKey.1 J.shapeKey.2 (reservedRankAppendV4 _ _ (x,y)) ∈ J.occupied :=
    (shapePoint_append _ _ _ _ _).symm ▸ ho
  have hUnique := singleForkFinal_unique_clock_vertex J g x y a ho' strict
  have nonempty : J.occupied.Nonempty := ⟨_,ho⟩
  have n₁ : pairMeet X.history.original X.first ≠ a.val := hr₁.trans_ne (Ne.symm (strict r₁))
  have n₂ : pairMeet X.history.original X.second ≠ a.val := hr₂.trans_ne (Ne.symm (strict r₂))
  obtain ⟨d,C,U,u,hT,hPath,hCut⟩ := singleForkChart_has_nativeCut J w v ha
  obtain ⟨c,B,P,hC,hTree,hState⟩ := singleForkChartEntrance_transport J w v g nonempty ha hUnique
    C U hT u hPath (hCut a ha).2.1 (fun q hq => (hCut q hq).1)
  let e := observedLabels T B (P.plug U) hTree
  let names := B.tailLabels P U e
  have hot := tailLabels_continuesAtFork X a.val C B P U hC hT hTree u hPath
    (hCut a ha).1 (hCut a ha).2.1
  obtain ⟨i,j,iTest,jTest,hCross⟩ := split
  obtain ⟨hi,hj,_⟩ := splitContact_has_two_children X (singleForkFinal_originalMeet J w v ha) hUnique hCross
  have suffixOf (k : Fin X.arity) (hk : continuesAtOriginalFork X a.val k) :
      ∃ u : SpinAddress U, names (Sum.inr u) = k := by
    obtain ⟨w,hw⟩ := names.surjective k
    cases w with
    | inl s => exact ((hot.1 s) (hw.symm ▸ hk)).elim
    | inr u => exact ⟨u,hw⟩
  obtain ⟨iU,hiU⟩ := suffixOf i hi
  obtain ⟨jU,hjU⟩ := suffixOf j hj
  have haClock : Q a d = a.val := (hCut a ha).1
  have hNative (i j : SpinAddress U) :
      pairMeet X.history.original (names (Sum.inr i),names (Sum.inr j)) =
        meetLevel (Q a) i j :=
    tailLabels_suffix_contact X.history.original B P U hTree i j
  have meetCut : meetLevel (Q a) iU jU = Q a d := by
    rw [haClock,← hNative iU jU]
    exact (congrArg (fun ij => pairMeet X.history.original ij) (Prod.ext hiU hjU)).trans hCross
  have host (ab : Fin X.arity × Fin X.arity) (ab_ne : pairMeet X.history.original ab ≠ a.val)
      (k : Fin X.arity) (hk : k = ab.1 ∨ k = ab.2) (v : SpinAddress U) (hv : names (Sum.inr v) = k) :
      ∃ (c : ℕ) (V : FiniteTerminalGenealogy c) (A : ClockChild (Q a) U V)
        (ab' : (B.SideLabel ⊕ SpinAddress V) × (B.SideLabel ⊕ SpinAddress V)) (t : SpinAddress V),
        Prod.map (names ∘ hostedLabel A) (names ∘ hostedLabel A) ab' = ab ∧ A.label t = v := by
    let r := names.symm ab.1
    let s := names.symm ab.2
    have hvr : r = Sum.inr v ∨ s = Sum.inr v := by
      rcases hk with h | h
      · exact Or.inl (names.injective ((names.apply_symm_apply _).trans (hv.trans h).symm))
      · exact Or.inr (names.injective ((names.apply_symm_apply _).trans (hv.trans h).symm))
    have hpair (u v : SpinAddress U) (hu : r = Sum.inr u) (hv : s = Sum.inr v) :
        Q a d < meetLevel (Q a) u v := by
      have hnu : names (Sum.inr u) = ab.1 := (congrArg names hu.symm).trans (names.apply_symm_apply _)
      have hnv : names (Sum.inr v) = ab.2 := (congrArg names hv.symm).trans (names.apply_symm_apply _)
      have hu₀ : continuesAtOriginalFork X a.val ab.1 := hnu ▸ hot.2 u
      have hv₀ : continuesAtOriginalFork X a.val ab.2 := hnv ▸ hot.2 v
      have hlate := testedPair_one_child X ab ab_ne hu₀ hv₀
      rw [haClock,← hNative u v,hnu,hnv]
      exact hlate
    obtain ⟨c,V,A,r',s',t,hr,hs,ht⟩ := exists_pair_host U X.history.original.schedule.1 r s v hvr hpair
    exact ⟨c,V,A,(r',s'),t,Prod.ext ((congrArg names hr).trans (names.apply_symm_apply _))
      ((congrArg names hs).trans (names.apply_symm_apply _)),ht⟩
  obtain ⟨c₁,V₁,A₁,p₁,t₁,hp₁,ht₁⟩ := host X.first n₁ i iTest iU hiU
  obtain ⟨c₂,V₂,A₂,p₂,t₂,hp₂,ht₂⟩ := host X.second n₂ j jTest jU hjU
  have relevel (q : SingleForkExterior) (c : ℕ) (V : FiniteTerminalGenealogy c)
      (A : ClockChild (Q a) U V) : ∃ B : ClockChild (Q q) U V, B.label = A.label := by
    obtain ⟨mv,h⟩ := chartClock_relevelTo J w v a q
    exact clockChild_retime A mv h
  choose L hL using fun q => relevel q c₁ V₁ A₁
  choose M hM using fun q => relevel q c₂ V₂ A₂
  let μ q := chartEntranceLaw B P U R (Q q)
  let KL q := NativeCut.terminalKernel R (Q q) V₁
  let KM q := NativeCut.terminalKernel R (Q q) V₂
  let K₀ q := NativeCut.terminalKernel R (Q q) U
  let f := hostedDefect D (pairMeet X.history.original X.first) p₁
  let h := hostedDefect D (pairMeet X.history.original X.second) p₂
  let rL := fun σ : SpinAddress U → Configuration D.N => σ ∘ A₁.label
  let rM := fun σ : SpinAddress U → Configuration D.N => σ ∘ A₂.label
  have hf := hostedDefect_measurable D (pairMeet X.history.original X.first) p₁
  have hh := hostedDefect_measurable D (pairMeet X.history.original X.second) p₂
  have hz₁ (q) (hq : q ∈ cell) : pairMeet (Y q).history.original (Y q).first =
      pairMeet X.history.original X.first :=
    (singleForkFinalLabelMeet_eq_of_ne J w v g nonempty ha hq _ _ n₁).symm
  have hz₂ (q) (hq : q ∈ cell) : pairMeet (Y q).history.original (Y q).second =
      pairMeet X.history.original X.second :=
    (singleForkFinalLabelMeet_eq_of_ne J w v g nonempty ha hq _ _ n₂).symm
  have hRead₁ (q) (hq : q ∈ cell) (z : B.State D.N × (SpinAddress U → Configuration D.N)) :
      physicalRawPair D (Y q).history.original (Y q).first (B.tailNamedSpins P U e z) =
        f (z.1.1,rL z.2) := by
    have hp : Prod.map (names ∘ hostedLabel (L q)) (names ∘ hostedLabel (L q)) p₁ = (Y q).first := by
      have hSame : (Y q).first = X.first := rfl
      simpa only [hostedLabel,hL q,hSame] using hp₁
    have hr := tailNamedSpins_hostedDefect D (Y q).history.original B P U V₁ hTree (L q) p₁
      (Y q).first hp z
    rw [hz₁ q hq,hL q] at hr
    exact hr
  have hRead₂ (q) (hq : q ∈ cell) (z : B.State D.N × (SpinAddress U → Configuration D.N)) :
      physicalRawPair D (Y q).history.original (Y q).second (B.tailNamedSpins P U e z) =
        h (z.1.1,rM z.2) := by
    have hp : Prod.map (names ∘ hostedLabel (M q)) (names ∘ hostedLabel (M q)) p₂ = (Y q).second := by
      have hSame : (Y q).second = X.second := rfl
      simpa only [hostedLabel,hM q,hSame] using hp₂
    have hr := tailNamedSpins_hostedDefect D (Y q).history.original B P U V₂ hTree (M q) p₂
      (Y q).second hp z
    rw [hz₂ q hq,hM q] at hr
    exact hr
  refine hostedChildProduct_variation cell μ K₀ KL KM rL rM A₁.restrictedLabels_measurable
    A₂.restrictedLabels_measurable f h hf hh (hostedDefect_abs_le D _ _) (hostedDefect_abs_le D _ _)
    val ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact tailLaw_finite B P U R hR (Q q) (Y q).history.original.schedule.1
      (Y q).history.original.schedule.2.1 (Y q).history.original.schedule.2.2
  · intro q hq
    let hs := (Y q).history.original.schedule.1
    exact ⟨terminalKernel_markov R hR (Q q) hs U,terminalKernel_markov R hR (Q q) hs V₁,
      terminalKernel_markov R hR (Q q) hs V₂⟩
  · intro q hq
    have he := (L q).terminalKernel_restrict R hR (Y q).history.original.schedule.1
    rw [hL q] at he
    exact he
  · intro q hq
    have he := (M q).terminalKernel_restrict R hR (Y q).history.original.schedule.1
    rw [hM q] at he
    exact he
  · intro q hq
    have hqClock : Q q d = q.val := (hCut q hq).1
    have hTop : Q q d < 1 := hqClock.symm ▸ q.property.2
    obtain ⟨mv,hmv⟩ := chartClock_relevelTo J w v a q
    have hmQ : mv ∘ Q a = Q q := hmv
    have hsep : meetLevel (Q q) ((L q).label t₁) ((M q).label t₂) = Q q d := by
      rw [hL q,hM q,ht₁,ht₂,← hmQ]
      exact congrArg mv meetCut
    have he := (L q).terminalKernel_restrict_pair (M q) R hR (Y q).history.original.schedule.1
      (Y q).history.original.schedule.2.1 hTop t₁ t₂ hsep
    rw [hL q,hM q] at he
    exact he
  · intro q hq
    let G := (Y q).history.original
    have hm := physicalSourceMoment_eq_lastSide_childProduct D (Y q) 0 1 B P U hTree (fun _ => 1)
    have hμ := B.stemLaw_eq_unaryAdvance P U R hR (Q q) G.schedule.1 G.schedule.2.1 G.schedule.2.2
    change μ q = _ at hμ
    dsimp only at hm
    rw [clockChildProduct_eq R hR (Q q) G.schedule.1,← terminalKernel_eq_rowSpinKernel R hR (Q q) G.schedule.1,
      ← hμ] at hm
    change val q = _
    refine hm.trans ?_
    apply integral_congr_ae
    filter_upwards with z
    rw [one_mul]
    exact congrArg₂ (· * ·) (hRead₁ q hq z) (hRead₂ q hq z)
  · intro q hq
    have hc := (hCut q hq).1.trans (singleForkFinal_originalMeet J w v hq).symm
    have hs := tail_pair_square_le endpoint domain hρ (Y q) C B U P hT hTree u hPath hc
      (Y q).first distinct.1
    dsimp only at hs
    have hEq : singleForkReplicaDefectV4 D (pairMeet (Y q).history.original (Y q).first) = D₁ :=
      congrArg (singleForkReplicaDefectV4 D) (hz₁ q hq)
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) (hs.trans_eq hEq)
    exact congrArg (fun t : ℝ => t ^ 2) (hRead₁ q hq z).symm
  · intro q hq
    have hc := (hCut q hq).1.trans (singleForkFinal_originalMeet J w v hq).symm
    have hs := tail_pair_square_le endpoint domain hρ (Y q) C B U P hT hTree u hPath hc
      (Y q).second distinct.2
    dsimp only at hs
    have hEq : singleForkReplicaDefectV4 D (pairMeet (Y q).history.original (Y q).second) = D₂ :=
      congrArg (singleForkReplicaDefectV4 D) (hz₂ q hq)
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun z => ?_))) (hs.trans_eq hEq)
    exact congrArg (fun t : ℝ => t ^ 2) (hRead₂ q hq z).symm
  · intro q hq r hr hqr
    let E := Marked.rowFieldEndpointV3 R q.val r.val
    have hE : IsMarkovKernel E := nativeEndpoint_markov R hR q.val r.val hqr
    obtain ⟨_,_,_,_,hKL⟩ := singleForkChartChild_transport J w v g nonempty hq hr hqr C U V₁ hT
      (hCut q hq).1 (hCut r hr).1 (L q)
    obtain ⟨_,_,_,_,hKM⟩ := singleForkChartChild_transport J w v g nonempty hq hr hqr C U V₂ hT
      (hCut q hq).1 (hCut r hr).1 (M q)
    exact ⟨E,hE,(hState q hq r hr hqr).2,hKL,hKM⟩

theorem singleForkStrictPhysicalVariation
    (endpoint : PhysicalSourceEndpointStatement) {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ) (g : AllGeometry choices)
    (x : Fin J.shapeKey.1.rankCount → ℝ) (y : Fin J.shapeKey.2.rankCount → ℝ)
    (a : SingleForkExterior)
    (pay : singleForkScheduledFlatPayoff g J a.val (reservedRankAppendV4 _ _ (x,y)) ≠ 0)
    (strict : ∀ i : Fin (J.shapeKey.1.rankCount + J.shapeKey.2.rankCount),
      a.val ≠ freeQuantile D (reservedRankAppendV4 _ _ (x,y) i)) :
    let w := shapeParams J.shapeKey.1 x
    let v := shapeParams J.shapeKey.2 y
    let cell := singleForkScheduledClockCell J w v
    let val := singleForkFinalPhysicalReadout J w v
    let X := singleForkFinalSummand J (singleForkFinalFiberAt J w v a)
    let D₁ := singleForkReplicaDefectV4 D (pairMeet X.history.original X.first)
    let D₂ := singleForkReplicaDefectV4 D (pairMeet X.history.original X.second)
    (∀ q ∈ cell, |val q| ≤ Real.sqrt D₁ * Real.sqrt D₂) ∧
      eVariationOn val cell ≤ ENNReal.ofReal (Real.sqrt D₁ * Real.sqrt D₂) := by
  intro w v cell val X D₁ D₂
  rcases singleForkFinal_payingPhysicalSplit J g x y a pay strict with hConst | ⟨i,j,hi,hj,hSplit⟩
  · have distinct : X.first.1 ≠ X.first.2 ∧ X.second.1 ≠ X.second.2 := by
      let p := singleForkFinalFiberAt J w v a
      let A := J.firstCell.append p.val.1
      let B := J.secondCell.append p
      exact ⟨fun h => A.distinct (B.keep.spin_injective h),B.distinct⟩
    have hVal : |val a| ≤ Real.sqrt D₁ * Real.sqrt D₂ :=
      physicalSourceMoment_one_abs_le_replicaDefects endpoint domain hρ X 0 1 distinct.1 distinct.2
    refine ⟨fun q hq => ?_,?_⟩
    · have he : val q = val a := hConst hq
      rw [he]
      exact hVal
    · have hZero : eVariationOn val cell = 0 := eVariationOn.constant_on (by
        rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
        exact (hConst hq).trans (hConst hr).symm)
      rw [hZero]
      exact bot_le
  · have ha := (singleForkFinal_payingMeetLevels J g x y a pay).2.1
    obtain ⟨hi₀,hj₀,hne⟩ := hSplit a ha
    have hbase : a.val ≤ pairMeet X.history.original (i,j) := by
      have ht := pairMeet_three_lower X.history.original i (X.original 0) j
      rw [pairMeet_flip X.history.original (X.original 0) j] at ht
      exact (le_min hi₀ hj₀).trans ht
    have hCross : pairMeet X.history.original (i,j) = a.val :=
      le_antisymm (le_of_not_gt hne) hbase
    exact singleForkStrictSplitPhysicalVariation J endpoint domain hρ g x y a pay strict ⟨i,j,hi,hj,hCross⟩

end SKUpper.Route
