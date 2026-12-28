module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.PhysicalColumnScalarFlow
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Restarts
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.III.TaggedTransportV2
import SKUpper.Marked.ClusterExitGeometry
import SKUpper.Marked.GenealogyAttach
import SKUpper.Marked.GenealogyRanks
import SKUpper.Marked.ContinuationProtected
import SKUpper.Marked.ActualRow
import SKUpper.Marked.EndpointSemigroup

noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper Filter
open scoped Classical BigOperators ENNReal

namespace SKUpper.TaggedEarlierV3

private theorem tagCases {p q r s : Level} (hqp : q ≤ p)
    (hr : r ∈ ({p, q} : Set Level)) (hs : s ∈ ({p, q} : Set Level))
    (hn : ¬ (r = p ∧ s = p)) :
    q < p ∧ ((r = p ∧ s = q) ∨ (r = q ∧ s = p) ∨ (r = q ∧ s = q)) := by
  have hpq : p ≠ q := by
    rintro rfl
    exact hn ⟨by simpa using hr, by simpa using hs⟩
  refine ⟨lt_of_le_of_ne hqp hpq.symm, ?_⟩
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · exact (hn ⟨hr, hs⟩).elim
  · exact Or.inl ⟨hr, hs⟩
  · exact Or.inr (Or.inl ⟨hr, hs⟩)
  · exact Or.inr (Or.inr ⟨hr, hs⟩)

private theorem nonordinaryClock (hv : VarianceMapTransportStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (ht : tag ≠ .ordinary) (hD : SectionFive D K tag) :
    VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
  cases tag with
  | ordinary => exact (ht rfl).elim
  | hard => exact hv D K .hard hD
  | middle => exact hv D K .middle hD

private theorem atomlessRanks (h : CompensatedSourceMarkedLimitWithAtomsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (ht : tag ≠ .ordinary) (hD : SectionFive D K tag) :
    ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z :=
  (h.2.2.2 D K tag ⟨hD.1, hD.2.1, hD⟩ ht).1

private theorem freeAtoms_eq_zero {D : Trial}
    (h : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) (z : Level) :
    freeMeasure D {z} = 0 := by
  rw [freeMeasure, ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map,
    Measure.map_apply (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
      (measurableSet_singleton _)]
  change (freeRanks D.s) (freeQuantile D ⁻¹' {z}) = 0
  have he : {w | freeQuantile D w ≠ z}ᶜ = freeQuantile D ⁻¹' {z} := by
    ext w
    simp
  rw [← he]
  exact ae_iff.mp (h z)

public theorem atomlessVertexCharge {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1))
    (h : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    vertexCharge D T i = ((outgoingCount T i : ℝ) - 1) * cdf D (T.level i) := by
  simp only [vertexCharge, measureReal_def, freeAtoms_eq_zero h, ENNReal.toReal_zero, zero_add]

private theorem scalarRowAdmissible {D : Trial}
    (h : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    AdmissibleRow (responseScalarRow D) := by
  have hspeed := h.1.2.2.1
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, h.2.2.1,
    fun _ => le_rfl, fun i => ⟨?_, ?_, ?_⟩⟩
  · change scalarSpeed D * (0 : ℝ) = 0
    exact mul_zero _
  · intro a b hab
    exact mul_le_mul_of_nonneg_left hab hspeed.le
  · refine ⟨⟨scalarSpeed D, hspeed.le⟩, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    change dist (scalarSpeed D * (a : ℝ)) (scalarSpeed D * (b : ℝ)) ≤
      scalarSpeed D * dist (a : ℝ) (b : ℝ)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hspeed.le]

private theorem scalarRawLaw_probability {D : Trial}
    (h : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (kernel : RowKernelStatement) {k : ℕ} (G : OriginalTree k) :
    IsProbabilityMeasure (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) := by
  rcases h.1 with ⟨_, _, _, _, hmono, hzero, hone, _, _, _, _, _⟩
  exact (kernel _ _ (scalarRowAdmissible h)).2.2.2.2.2.2.2
    G.depth _ G.tree (by simp [Function.comp_apply, G.schedule.2.1, hone])
    (hmono.monotone.comp_antitone G.schedule.1)
    (by simp [Function.comp_apply, G.schedule.2.2, hzero])

private theorem freshEdge_measurable {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernel : RowKernelStatement) (a b : Level) :
    Measurable (fun z : RowEntrance m => freshEdge R z.1 a b z.2) := by
  let f : RowEntrance m → Couplings m × Level × Level × (Fin m → ℝ) :=
    fun z => (z.1,a,b,z.2)
  have hf : Measurable f :=
    measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
  simpa only [f, Function.comp_def] using (kernel m R hR).2.2.2.2.2.1.comp hf

private def edgeKernel {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernel : RowKernelStatement) (a b : Level) : Kernel (RowEntrance m) (VectorBrownianSample m) :=
  rowFreshKernel R a b (freshEdge_measurable R hR kernel a b)

private theorem edgeKernel_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernel : RowKernelStatement) {a b : Level} (h : a ≤ b) :
    IsMarkovKernel (edgeKernel R hR kernel a b) :=
  ⟨fun z => (kernel m R hR).2.2.2.2.1 z.1 a b z.2 h⟩

private theorem endpoint_map {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernel : RowKernelStatement) {a b : Level} (hab : a ≤ b) (z : RowEntrance m) :
    rowEndpointKernel R a b (edgeKernel R hR kernel a b) z =
      (edgeEndpoint R z.1 a b z.2).map (Prod.mk z.1) := by
  let := edgeKernel_markov R hR kernel hab
  have hf : Measurable (Prod.mk z.1 : (Fin m → ℝ) → RowEntrance m) :=
    measurable_const.prodMk measurable_id
  have hfield : Measurable (fun w : VectorBrownianSample m => edgeField R a z.2 w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  unfold edgeEndpoint
  rw [Measure.map_map hf hfield]
  ext s hs
  rw [rowEndpointKernel, Kernel.snd_apply' _ _ hs, Kernel.compProd_apply (measurable_snd hs),
    Measure.map_apply (hf.comp hfield) hs, ← lintegral_indicator_one (hf.comp hfield hs)]
  apply lintegral_congr
  intro w
  have hw : Measurable (Prod.mk w : RowEntrance m → VectorBrownianSample m × RowEntrance m) :=
    measurable_const.prodMk measurable_id
  rw [Kernel.deterministic_apply' _ _ (hw (measurable_snd hs))]
  rfl

private theorem endpoint_compose {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernel : RowKernelStatement) (paths : RowPathCompositionStatement)
    {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c) :
    rowEndpointKernel R b c (edgeKernel R hR kernel b c) ∘ₖ
        rowEndpointKernel R a b (edgeKernel R hR kernel a b) =
      rowEndpointKernel R a c (edgeKernel R hR kernel a c) := by
  ext z : 1
  rw [Kernel.comp_apply, endpoint_map R hR kernel hab, endpoint_map R hR kernel (hab.trans hbc)]
  let η := rowEndpointKernel R b c (edgeKernel R hR kernel b c)
  let addDisorder : (Fin m → ℝ) → RowEntrance m := Prod.mk z.1
  have hAdd : Measurable addDisorder := measurable_const.prodMk measurable_id
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  let E := edgeEndpoint R z.1 b c
  have hE : Measurable E := (Marked.measurable_edgeEndpoint R hclock).comp
    (show Measurable (fun x : Fin m → ℝ => (z.1,b,c,x)) by fun_prop)
  have hη : η ∘ addDisorder = fun x => (E x).map addDisorder := by
    funext x
    exact endpoint_map R hR kernel hbc (z.1,x)
  change ((edgeEndpoint R z.1 a b z.2).map addDisorder).bind η = _
  unfold Measure.bind
  rw [Measure.map_map η.measurable hAdd, hη]
  change (((edgeEndpoint R z.1 a b z.2).map (Measure.map addDisorder ∘ E)).join) = _
  rw [← Measure.map_map (Measure.measurable_map _ hAdd) hE, Measure.join_map_map hAdd]
  exact congrArg (Measure.map addDisorder)
    ((Marked.rowSemigroup_of_rowPathComposition paths m R hR z.1 a b c z.2 hab hbc).2)

private theorem rawSpins {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernel : RowKernelStatement) (q : ℕ → Level) (hq : Antitone q)
    (T : FiniteTerminalGenealogy j) :
    let edge := fun d => edgeKernel R hR kernel (q (d+1)) (q d)
    (rawLaw R q T).map (FiniteTerminalGenealogy.spins T ∘ Prod.snd) =
      rowSpinKernel R q edge T ∘ₘ (rowRoot R).map (fun g => (g,0)) := by
  intro edge
  let := (kernel m R hR).1
  have hEdge (d : ℕ) : IsMarkovKernel (edge d) :=
    edgeKernel_markov R hR kernel (hq (Nat.le_succ _))
  have := rowRecordKernel_markov R q edge hEdge T
  have : IsMarkovKernel (rowRootRecordKernel R q edge T) := Kernel.IsMarkovKernel.comap _ _
  rw [rawLaw_eq_compProd R q edge hEdge (fun _ _ => rfl),
    ← Measure.map_map (FiniteTerminalGenealogy.measurable_spins T) measurable_snd,
    ← Measure.snd, Measure.snd_compProd,
    Measure.map_comp _ _ (FiniteTerminalGenealogy.measurable_spins T)]
  unfold rowSpinKernel rowRootRecordKernel
  have hStart : Measurable (fun g : Couplings m => (g, (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  rw [← Kernel.comap_map_comm _ hStart
    (FiniteTerminalGenealogy.measurable_spins T)]
  unfold Measure.bind
  rw [Measure.map_map (Kernel.measurable _) hStart]
  rfl

set_option backward.isDefEq.respectTransparency false in

private theorem rawLaw_protected_active {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (kernel : RowKernelStatement) (paths : RowPathCompositionStatement)
    {p q : Level} (hqp : q ≤ p) :
    (rawLaw R (protectedSchedule p q) protectedTree).map
      (fun z => (FiniteTerminalGenealogy.spins protectedTree z.2).1) =
    (rawLaw R (singleForkSchedule p) singleForkTree).map
      (FiniteTerminalGenealogy.spins singleForkTree ∘ Prod.snd) := by
  let s := protectedSchedule p q
  let t := singleForkSchedule p
  have hs := (Marked.protectedSchedule_antitone_iff p q).2 hqp
  have ht : Antitone t := by
    intro i j hij
    have hp : p ≤ 1 := p.property.2
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [t, singleForkSchedule]
  let e := fun d => edgeKernel R hR kernel (s (d+1)) (s d)
  let f := fun d => edgeKernel R hR kernel (t (d+1)) (t d)
  have he (d : ℕ) : IsMarkovKernel (e d) := edgeKernel_markov R hR kernel (hs (Nat.le_succ _))
  have hf (d : ℕ) : IsMarkovKernel (f d) := edgeKernel_markov R hR kernel (ht (Nat.le_succ _))
  rw [show (fun z => (FiniteTerminalGenealogy.spins protectedTree z.2).1) =
      Prod.fst ∘ (FiniteTerminalGenealogy.spins protectedTree ∘ Prod.snd) from rfl,
    ← Measure.map_map measurable_fst ((FiniteTerminalGenealogy.measurable_spins protectedTree).comp
      measurable_snd), rawSpins R hR kernel s hs, rawSpins R hR kernel t ht]
  let μ : Measure (RowEntrance m) := (rowRoot R).map (fun g => (g,0))
  let κ : Kernel (RowEntrance m) (ProtectedSpins m) := rowSpinKernel R s e protectedTree
  let η : Kernel (RowEntrance m) (Configuration m × Configuration m) :=
    rowSpinKernel R t f singleForkTree
  change (κ ∘ₘ μ).map Prod.fst = η ∘ₘ μ
  rw [Measure.map_comp μ κ measurable_fst]
  suffices h : κ.map Prod.fst = η by rw [h]
  let S : FiniteTerminalGenealogy 2 := .advance (.fork (.advance .leaf) (.advance .leaf))
  let U : FiniteTerminalGenealogy 2 := .fork (.advance (.advance .leaf)) (.advance (.advance .leaf))
  rw [← Kernel.fst_eq]
  change (rowSpinKernel R s e (.advance (.fork S U))).fst = rowSpinKernel R t f singleForkTree
  let := rowSpinKernel_markov R s e he S
  let := rowSpinKernel_markov R s e he U
  rw [rowSpinKernel_advance R s e he, Kernel.fst_comp, rowSpinKernel_fork R s e he, Kernel.fst_prod]
  simp only [S, singleForkTree, rowSpinKernel_advance _ _ _ he,
    rowSpinKernel_advance _ _ _ hf, rowSpinKernel_fork _ _ _ he,
    rowSpinKernel_fork _ _ _ hf, rowSpinKernel_leaf]
  let terminal := rowLeafFrom R p (edgeKernel R hR kernel p 1)
  change ((terminal ×ₖ terminal) ∘ₖ rowEndpointKernel R q p (edgeKernel R hR kernel q p)) ∘ₖ
      rowEndpointKernel R 0 q (edgeKernel R hR kernel 0 q) =
    (terminal ×ₖ terminal) ∘ₖ rowEndpointKernel R 0 p (edgeKernel R hR kernel 0 p)
  rw [Kernel.comp_assoc, endpoint_compose R hR kernel paths q.property.1 hqp]

private theorem protectedBaseScalarLaw
    (variance : VarianceMapTransportStatement) (kernel : RowKernelStatement)
    (paths : RowPathCompositionStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag)
    {p q : Level} (hqp : q ≤ p) (A : protectedAppendsChoice D p q) :
    let G := A.val.base.original
    let R := responseScalarRow D
    let P := rawLaw R (varianceMap D ∘ G.level) G.tree
    IsProbabilityMeasure P ∧
      P.map (fun z => (spinAt (G.labels 0) z.2, spinAt (G.labels 1) z.2)) =
        (rawLaw R (singleForkSchedule (varianceMap D p)) singleForkTree).map
          (FiniteTerminalGenealogy.spins singleForkTree ∘ Prod.snd) := by
  intro G R P
  have hclock := nonordinaryClock variance htag hD
  refine ⟨scalarRawLaw_probability hclock kernel G, ?_⟩
  rcases hclock.1 with ⟨_, _, _, _, hmono, hzero, hone, _, _, _, _, _⟩
  obtain ⟨schedule, hs⟩ := A.property.1
  have heq : varianceMap D ∘ protectedSchedule p q =
      protectedSchedule (varianceMap D p) (varianceMap D q) := by
    funext n
    rcases n with _ | _ | _ | n <;>
      simp [Function.comp_apply, protectedSchedule, hzero, hone]
  let read (J : OriginalTree 4) : Measure (Configuration 1 × Configuration 1) :=
    (rawLaw R (varianceMap D ∘ J.level) J.tree).map
      (fun z => (spinAt (J.labels 0) z.2, spinAt (J.labels 1) z.2))
  change read A.val.base.original = _
  rw [hs]
  dsimp only [read]
  rw [heq]
  exact rawLaw_protected_active R (scalarRowAdmissible hclock) kernel paths (hmono.monotone hqp)

private theorem prependCommonPrefix (s : FieldStep) {p xs ys : List FieldStep}
    (hx : p <+: xs) (hy : p <+: ys)
    (hmax : ∀ q, q <+: xs → q <+: ys → q <+: p) :
    s :: p <+: s :: xs ∧ s :: p <+: s :: ys ∧
    ∀ q, q <+: s :: xs → q <+: s :: ys → q <+: s :: p := by
  refine ⟨List.cons_prefix_cons.mpr ⟨rfl, hx⟩,
    List.cons_prefix_cons.mpr ⟨rfl, hy⟩, ?_⟩
  intro q hqx hqy
  cases q with
  | nil => exact List.nil_prefix
  | cons head rest =>
    obtain ⟨rfl, hrest⟩ := List.cons_prefix_cons.mp hqx
    exact List.cons_prefix_cons.mpr ⟨rfl, hmax rest hrest (List.cons_prefix_cons.mp hqy).2⟩

private theorem commonNativePath {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) :
    let p := commonFieldPath T a b
    fieldNodeDepth T p = some (observationCommonLevel T a b) ∧
      p <+: terminalNode T a ∧ p <+: terminalNode T b ∧
      ∀ q, q <+: terminalNode T a → q <+: terminalNode T b → q <+: p := by
  induction T with
  | leaf =>
    exact ⟨rfl, List.nil_prefix, List.nil_prefix, fun _ h _ => h⟩
  | advance U ih =>
    obtain ⟨hp, hpa, hpb, hmax⟩ := ih a b
    exact ⟨hp, prependCommonPrefix .advance hpa hpb hmax⟩
  | fork U V ihU ihV =>
    have different {s t : FieldStep} (hst : s ≠ t) {xs ys q : List FieldStep}
        (hx : q <+: s :: xs) (hy : q <+: t :: ys) : q <+: [] := by
      cases q with
      | nil => exact List.nil_prefix
      | cons head rest =>
        exact (hst ((List.cons_prefix_cons.mp hx).1.symm.trans (List.cons_prefix_cons.mp hy).1)).elim
    rcases a with a | a <;> rcases b with b | b
    · obtain ⟨hp, ha, hb, hmax⟩ := ihU a b
      exact ⟨hp, prependCommonPrefix .left ha hb hmax⟩
    · exact ⟨rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · exact ⟨rfl, List.nil_prefix, List.nil_prefix, fun _ ha hb => different (by decide) ha hb⟩
    · obtain ⟨hp, ha, hb, hmax⟩ := ihV a b
      exact ⟨hp, prependCommonPrefix .right ha hb hmax⟩

private theorem ascentFromParent {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) (n : ℕ) :
    ascend T (T.parent i) n = ascend T i (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [ascend, ih]

private theorem contractionIndexStep {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (s : FieldStep) {a b : ℕ}
    (hp : fieldNodeDepth G.tree p = some a) (hq : fieldNodeDepth G.tree (p ++ [s]) = some b)
    (hne : (C.point (p ++ [s])).1 ≠ (C.point p).1) :
    (C.point p).2 = T.level (C.point p).1 ∧ T.parent (C.point (p ++ [s])).1 = (C.point p).1 := by
  have h := C.edge p s a b hp hq
  split_ifs at h
  · exact (hne (congrArg Prod.fst h)).elim
  · rcases h.2 with same | ⟨htop, _, hparent⟩
    · exact (hne same.symm).elim
    · exact ⟨htop, hparent⟩

private theorem contractionAncestry {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) (suffix : List FieldStep) {d : ℕ}
    (hvalid : fieldNodeDepth G.tree (p ++ suffix) = some d) :
    onAncestry T (C.point p).1 (C.point (p ++ suffix)).1 := by
  have climb : ∃ h, ascend T (C.point (p ++ suffix)).1 h = (C.point p).1 := by
    induction suffix using List.reverseRecOn generalizing d with
    | nil => exact ⟨0, by simp only [List.append_nil, ascend]⟩
    | append_singleton suffix s ih =>
      rw [← List.append_assoc] at hvalid ⊢
      obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree (p ++ suffix) [s] hvalid
      obtain ⟨h, hh⟩ := ih ha
      by_cases heq : (C.point ((p ++ suffix) ++ [s])).1 = (C.point (p ++ suffix)).1
      · exact ⟨h, heq.symm ▸ hh⟩
      · have hpar := (contractionIndexStep C (p ++ suffix) s ha hvalid heq).2
        exact ⟨h+1, (ascentFromParent T _ h).symm.trans (hpar.symm ▸ hh)⟩
  obtain ⟨h, hh⟩ := climb
  by_cases hv : h ≤ v
  · exact ⟨h, hv, hh⟩
  have hi : (C.point (p ++ suffix)).1.val ≤ v := Nat.le_of_lt_succ (C.point _).1.isLt
  exact ⟨v, le_rfl, (MarkedSkeleton.ascend_eq_root T _ _ hi).trans
    ((MarkedSkeleton.ascend_eq_root T _ _ (hi.trans (Nat.le_of_lt (Nat.lt_of_not_ge hv)))).symm.trans hh)⟩

private theorem contractionParentPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (p : List FieldStep) {d : ℕ}
    (hp : fieldNodeDepth G.tree p = some d) :
    ∃ q j, q <+: p ∧ fieldNodeDepth G.tree q = some j ∧
      C.point q = (T.parent (C.point p).1, T.level (T.parent (C.point p).1)) := by
  induction p using List.reverseRecOn generalizing d with
  | nil =>
    have depthAtRoot {n : ℕ} (tree : FiniteTerminalGenealogy n) :
        fieldNodeDepth tree [] = some n := by cases tree <;> rfl
    exact ⟨[], G.depth, List.nil_prefix, depthAtRoot G.tree, by rw [C.root, T.rootParent, T.rootLevel]⟩
  | append_singleton p s ih =>
    obtain ⟨a, ha, _⟩ := Marked.fieldNodeDepth_prefix G.tree p [s] hp
    by_cases heq : (C.point (p ++ [s])).1 = (C.point p).1
    · obtain ⟨q, j, hpre, hq, hpoint⟩ := ih ha
      exact ⟨q, j, hpre.trans (List.prefix_append _ _), hq, by rw [heq]; exact hpoint⟩
    · obtain ⟨htop, hpar⟩ := contractionIndexStep C p s ha hp heq
      exact ⟨p, a, List.prefix_append _ _, ha, by rw [hpar]; exact Prod.ext rfl htop⟩

private theorem contractedVertexPrefix {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i : Fin k) (a : Fin (v+1)) (ha : onAncestry T a (T.terminal i)) :
    ∃ p j, p <+: terminalNode G.tree (G.labels i) ∧ fieldNodeDepth G.tree p = some j ∧
      C.point p = (a, T.level a) := by
  obtain ⟨h, hv, rh⟩ := ha
  rw [← rh]
  clear rh a hv
  induction h with
  | zero =>
    refine ⟨_, 0, List.prefix_refl _, Marked.fieldNodeDepth_terminalNode _ _, ?_⟩
    rw [C.terminals, ascend, T.ends]
  | succ h ih =>
    obtain ⟨p, j, hpre, hp, hpoint⟩ := ih
    obtain ⟨q, d, hqpre, hq, hqpoint⟩ := contractionParentPrefix C p hp
    exact ⟨q, d, hqpre.trans hpre, hq, by simpa only [hpoint, ascend] using hqpoint⟩

private theorem nativePrefixLevel {k : ℕ} (G : OriginalTree k) {p q : List FieldStep} {a b : ℕ}
    (hp : fieldNodeDepth G.tree p = some a) (hq : fieldNodeDepth G.tree q = some b)
    (hpre : p <+: q) : G.level a ≤ G.level b := by
  obtain ⟨suffix, rfl⟩ := hpre
  obtain ⟨d, hd, hba⟩ := Marked.fieldNodeDepth_prefix G.tree p suffix hq
  have hda := Option.some.inj (hd.symm.trans hp)
  exact G.schedule.1 (hda ▸ hba)

private theorem commonPointGeometry {v k : ℕ} {T : MarkedSkeleton v k} {G : OriginalTree k}
    (C : FieldContraction T G) (i j : Fin k) :
    let a := (C.point (commonFieldPath G.tree (G.labels i) (G.labels j))).1
    T.level a = pairMeet G (i,j) ∧ onAncestry T a (T.terminal i) ∧
      onAncestry T a (T.terminal j) ∧
      ∀ u, onAncestry T u (T.terminal i) → onAncestry T u (T.terminal j) →
        T.level u ≤ T.level a := by
  let d := observationCommonLevel G.tree (G.labels i) (G.labels j)
  let p := commonFieldPath G.tree (G.labels i) (G.labels j)
  obtain ⟨hp, hpi, hpj, hLast⟩ := commonNativePath G.tree (G.labels i) (G.labels j)
  change fieldNodeDepth G.tree p = some d at hp
  have ancestorLevel_le_nativeMeet (a : Fin (v+1)) (hi : onAncestry T a (T.terminal i))
      (hj : onAncestry T a (T.terminal j)) : T.level a ≤ G.level d := by
    obtain ⟨u, du, hui, hu, huC⟩ := contractedVertexPrefix C i a hi
    obtain ⟨w, dw, hwj, hw, hwC⟩ := contractedVertexPrefix C j a hj
    obtain ⟨q, s, t, e, hqu, hqw, hq, hEqual, _⟩ := C.zeroOnly u w du dw hu hw (huC.trans hwC.symm)
    have hlevel : G.level e = T.level a :=
      hEqual.trans ((C.location u du hu).2.symm.trans (congrArg Prod.snd huC))
    rw [← hlevel]
    exact nativePrefixLevel G hq hp (hLast q (List.IsPrefix.trans ⟨s, hqu.symm⟩ hui)
      (List.IsPrefix.trans ⟨t, hqw.symm⟩ hwj))
  have meetPoint_ancestor (l : Fin k) (hl : p <+: terminalNode G.tree (G.labels l)) :
      onAncestry T (C.point p).1 (T.terminal l) := by
    obtain ⟨s, hs⟩ := hl
    have hvalid := Marked.fieldNodeDepth_terminalNode G.tree (G.labels l)
    have hancestry := contractionAncestry C p s (hs.symm ▸ hvalid)
    rwa [hs, C.terminals] at hancestry
  have levelBound : G.level d ≤ T.level (C.point p).1 := by
    rw [← (C.location p d hp).2]
    exact (C.location p d hp).1.elim Eq.le (fun h => h.2.le)
  have hi := meetPoint_ancestor i hpi
  have hj := meetPoint_ancestor j hpj
  have he := le_antisymm (ancestorLevel_le_nativeMeet _ hi hj) levelBound
  exact ⟨he, hi, hj, fun u hu hu' => (ancestorLevel_le_nativeMeet u hu hu').trans (le_of_eq he.symm)⟩

private theorem terminalMeets_of_contraction : SameOriginalTerminalStatement := by
  intro v k T G hOriginal i j
  obtain ⟨C⟩ := hOriginal
  let d := observationCommonLevel G.tree (G.labels i) (G.labels j)
  let p := commonFieldPath G.tree (G.labels i) (G.labels j)
  obtain ⟨hpoint, hi, hj, hmax⟩ := commonPointGeometry C i j
  have ancestorLevel_le_nativeMeet (a : Fin (v+1)) (ha : onAncestry T a (T.terminal i))
      (hb : onAncestry T a (T.terminal j)) : T.level a ≤ G.level d :=
    (hmax a ha hb).trans (le_of_eq hpoint)
  have ascendSelf (a : Fin (v+1)) : onAncestry T a a := ⟨0, Nat.zero_le _, rfl⟩
  have terminalLevel (a : Fin k) (hi : onAncestry T (T.terminal a) (T.terminal i))
      (hj : onAncestry T (T.terminal a) (T.terminal j)) : G.level d = 1 := by
    have h := ancestorLevel_le_nativeMeet (T.terminal a) hi hj
    rw [T.ends] at h
    exact le_antisymm (G.level d).property.2 h
  change G.level d = addressMeet T (T.terminal i, 1) (T.terminal j, 1)
  by_cases heq : T.terminal i = T.terminal j
  · simpa only [addressMeet, heq, ite_true, min_self] using
      terminalLevel i (ascendSelf _) (heq.symm ▸ ascendSelf (T.terminal j))
  by_cases hij : onAncestry T (T.terminal i) (T.terminal j)
  · simpa only [addressMeet, heq, hij, ite_false, ite_true] using
      terminalLevel i (ascendSelf _) hij
  by_cases hji : onAncestry T (T.terminal j) (T.terminal i)
  · simpa only [addressMeet, heq, hij, hji, ite_false, ite_true] using
      terminalLevel j hji (ascendSelf _)
  let levels : Set ℝ := {r | ∃ a, onAncestry T a (T.terminal i) ∧ onAncestry T a (T.terminal j) ∧
    r = (T.level a : ℝ)}
  have hwitness : (T.level (C.point p).1 : ℝ) ∈ levels := ⟨_, hi, hj, rfl⟩
  have hub : ∀ r ∈ levels, r ≤ (G.level d : ℝ) := by
    rintro r ⟨a, hi, hj, rfl⟩
    exact ancestorLevel_le_nativeMeet a hi hj
  have hBounds : BddAbove levels := ⟨(G.level d : ℝ), hub⟩
  have hsup : sSup levels = (G.level d : ℝ) :=
    le_antisymm (csSup_le ⟨_, hwitness⟩ hub)
      ((show (G.level d : ℝ) ≤ T.level (C.point p).1 from hpoint.ge).trans
        (le_csSup hBounds hwitness))
  simp only [addressMeet, heq, hij, hji, ite_false]
  change G.level d = projIcc 0 1 _ (sSup levels)
  rw [hsup, projIcc_of_mem _ (G.level d).property]

private theorem keptPairMeet {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin k) :
    pairMeet B.after.original (B.keep.spin i, B.keep.spin j) = pairMeet H.original (i,j) := by
  rw [pairMeet, pairMeet,
    terminalMeets_of_contraction _ _ _ _ ⟨B.after.contraction⟩ (B.keep.spin i) (B.keep.spin j),
    terminalMeets_of_contraction _ _ _ _ ⟨H.contraction⟩ i j]
  have legal (l : Fin k) : legalAddress H.skeleton (H.skeleton.terminal l, 1) :=
    Or.inl (H.skeleton.ends l).symm
  have carry (l : Fin k) : B.keep.point (H.skeleton.terminal l, 1) =
      (B.after.skeleton.terminal (B.keep.spin l), 1) := by
    have h := B.keep.keep_vertex (H.skeleton.terminal l)
    rwa [H.skeleton.ends, B.keep.terminals, B.after.skeleton.ends] at h
  simpa only [carry] using B.keep.ancestry _ _ (legal i) (legal j)

private theorem ancestryParent {v k : ℕ} {T : MarkedSkeleton v k} {a b : Fin (v+1)}
    (h : onAncestry T a b) (hne : a ≠ b) : onAncestry T a (T.parent b) := by
  obtain ⟨n, hn, he⟩ := h
  cases n with
  | zero => exact (hne he.symm).elim
  | succ n => exact ⟨n, Nat.le_of_succ_le hn, (ascentFromParent T b n).trans he⟩

private theorem ancestryLevel_le {v k : ℕ} {T : MarkedSkeleton v k} {a b : Fin (v+1)}
    (h : onAncestry T a b) : T.level a ≤ T.level b := by
  obtain ⟨n, hn, rfl⟩ := h
  clear hn
  induction n with
  | zero => rfl
  | succ n ih =>
    change T.level (T.parent (ascend T b n)) ≤ T.level b
    have hpar (i : Fin (v+1)) : T.level (T.parent i) ≤ T.level i := by
      by_cases hi : i = 0
      · simp [hi, T.rootParent]
      · exact (T.parentEarlier i hi).2.le
    exact (hpar _).trans ih

private theorem ancestryLevel_lt {v k : ℕ} {T : MarkedSkeleton v k} {a b : Fin (v+1)}
    (h : onAncestry T a b) (hne : a ≠ b) : T.level a < T.level b := by
  have hb : b ≠ 0 := by
    intro hb
    subst b
    obtain ⟨n, hn, he⟩ := h
    have hroot : ascend T 0 n = 0 := MarkedSkeleton.ascend_eq_root T 0 n (by simp)
    exact hne (he.symm.trans hroot)
  exact (ancestryLevel_le (ancestryParent h hne)).trans_lt (T.parentEarlier b hb).2

private theorem ascent_add {v k : ℕ} (T : MarkedSkeleton v k) (b : Fin (v+1)) (i j : ℕ) :
    ascend T b (i+j) = ascend T (ascend T b i) j := by
  induction j with
  | zero => rfl
  | succ n ih =>
    change T.parent (ascend T b (i+n)) = T.parent (ascend T (ascend T b i) n)
    rw [ih]

private theorem ancestor_eq_of_level_eq {v k : ℕ} {T : MarkedSkeleton v k}
    {a b c : Fin (v+1)} (ha : onAncestry T a c) (hb : onAncestry T b c)
    (hlevel : T.level a = T.level b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  rcases le_total i j with h | h
  · have hanc : onAncestry T (ascend T c j) (ascend T c i) :=
      ⟨j-i, (Nat.sub_le _ _).trans hj, by rw [← ascent_add, Nat.add_sub_of_le h]⟩
    by_contra hn
    exact (ancestryLevel_lt hanc (Ne.symm hn)).ne hlevel.symm
  · have hanc : onAncestry T (ascend T c i) (ascend T c j) :=
      ⟨i-j, (Nat.sub_le _ _).trans hi, by rw [← ascent_add, Nat.add_sub_of_le h]⟩
    by_contra hn
    exact (ancestryLevel_lt hanc hn).ne hlevel

private theorem vertexMeet_iff {v k : ℕ} (T : MarkedSkeleton v k) (a : Fin (v+1))
    (i : Fin k) :
    addressMeet T (a, T.level a) (T.terminal i, 1) = T.level a ↔
      onAncestry T a (T.terminal i) := by
  have refl (b : Fin (v+1)) : onAncestry T b b := ⟨0, Nat.zero_le _, rfl⟩
  by_cases he : a = T.terminal i
  · have ha : T.level a = 1 := he ▸ T.ends i
    simp [addressMeet, he, T.ends, refl]
  by_cases h : onAncestry T a (T.terminal i)
  · simp [addressMeet, he, h]
  have ht : ¬ onAncestry T (T.terminal i) a := by
    intro h'
    have hl := ancestryLevel_lt h' (Ne.symm he)
    rw [T.ends] at hl
    exact hl.not_ge (T.level a).property.2
  have root (b : Fin (v+1)) : onAncestry T 0 b :=
    ⟨v, le_rfl, MarkedSkeleton.ascend_eq_root T b v (Nat.le_of_lt_succ b.isLt)⟩
  have ha0 : a ≠ 0 := fun e => h (e.symm ▸ root _)
  let levels : Set ℝ := {r | ∃ j, onAncestry T j a ∧ onAncestry T j (T.terminal i) ∧ r = (T.level j : ℝ)}
  have hne : levels.Nonempty := ⟨_, 0, root a, root _, rfl⟩
  have hbound : ∀ r ∈ levels, r ≤ (T.level (T.parent a) : ℝ) := by
    rintro _ ⟨j, hj, hi, rfl⟩
    have hj' : j ≠ a := fun e => h (e ▸ hi)
    exact ancestryLevel_le (ancestryParent hj hj')
  have hsup := csSup_le hne hbound
  have hl : sSup levels < (T.level a : ℝ) :=
    hsup.trans_lt (T.parentEarlier a ha0).2
  refine iff_of_false ?_ h
  simp only [addressMeet, he, h, ht, ite_false]
  change projIcc 0 1 _ (sSup levels) ≠ T.level a
  have hnonneg : 0 ≤ sSup levels := by
    have hz : (T.level 0 : ℝ) ∈ levels := ⟨0, root a, root _, rfl⟩
    simpa [T.rootLevel] using le_csSup (⟨_, hbound⟩ : BddAbove levels) hz
  intro heq
  rw [projIcc_of_mem _ ⟨hnonneg, hl.le.trans (T.level a).property.2⟩] at heq
  exact hl.ne (congrArg Subtype.val heq)

private theorem keepTestedVertex {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (i j : Fin k) :
    B.after.testedVertex (B.keep.spin i, B.keep.spin j) = B.keep.vertex (H.testedVertex (i,j)) := by
  let a := H.testedVertex (i,j)
  let b := B.after.testedVertex (B.keep.spin i, B.keep.spin j)
  obtain ⟨h₁, hi, hj, _⟩ := commonPointGeometry H.contraction i j
  obtain ⟨h₂, hi', _, _⟩ := commonPointGeometry B.after.contraction (B.keep.spin i) (B.keep.spin j)
  change H.skeleton.level a = pairMeet H.original (i,j) at h₁
  change B.after.skeleton.level b = _ at h₂
  have hkeep := B.keep.keep_vertex a
  have hlevel := B.keep.same_time (a, H.skeleton.level a) (Or.inl rfl)
  rw [hkeep] at hlevel
  have hterm := B.keep.keep_vertex (H.skeleton.terminal i)
  rw [H.skeleton.ends, B.keep.terminals, B.after.skeleton.ends] at hterm
  have hmeet := B.keep.ancestry (a, H.skeleton.level a) (H.skeleton.terminal i,1)
    (Or.inl rfl) (Or.inl (H.skeleton.ends i).symm)
  rw [hkeep, hterm, (vertexMeet_iff H.skeleton a i).2 hi] at hmeet
  have hanc := (vertexMeet_iff B.after.skeleton (B.keep.vertex a) (B.keep.spin i)).1
    (hmeet.trans hlevel.symm)
  exact ancestor_eq_of_level_eq hi' hanc
    (h₂.trans ((keptPairMeet B i j).trans (h₁.symm.trans hlevel.symm)))

private def hasOriginalMark {k : ℕ} (H : HistoryTree k) (a : Fin (H.vertices+1)) : Prop :=
  ∃ m, H.marks.find? (fun m => decide (m.vertex = a)) = some m ∧ m.rank = none

private theorem atOriginalTag_iff {k : ℕ} (H : HistoryTree k) (i j : Fin k) (r : Level) :
    atOriginalTag H (i,j) r ↔
      pairMeet H.original (i,j) = r ∧ hasOriginalMark H (H.testedVertex (i,j)) := by
  unfold atOriginalTag HistoryTree.testedOrigin hasOriginalMark
  apply and_congr_right'
  cases h : H.marks.find? (fun m => decide (m.vertex = H.testedVertex (i,j))) with
  | none => simp [h]
  | some m =>
    cases hm : m.rank with
    | none => by_cases hn : m.name = 0 <;> simp [h, hm, hn]
    | some w => simp [h, hm]

private theorem keepOriginalTag {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extras : List (HistoryMark B.after.vertices)} (hm : AppendMarks B extras)
    (he : ∀ m ∈ extras, m.rank ≠ none) (i j : Fin k) (r : Level) :
    atOriginalTag B.after (B.keep.spin i, B.keep.spin j) r ↔ atOriginalTag H (i,j) r := by
  rw [atOriginalTag_iff, atOriginalTag_iff, keptPairMeet, keepTestedVertex]
  apply and_congr_right'
  let a := H.testedVertex (i,j)
  let lift : HistoryMark H.vertices → HistoryMark B.after.vertices :=
    fun m => ⟨m.name,m.rank,B.keep.vertex m.vertex⟩
  let pred := fun m : HistoryMark B.after.vertices => decide (m.vertex = B.keep.vertex a)
  have hInj : Function.Injective B.keep.vertex :=
    fun _ _ h => H.vertexKeyInjective (by rw [← B.keep.vertex_key, h, B.keep.vertex_key])
  have hp : pred ∘ lift = fun m => decide (m.vertex = a) := by
    funext m
    simp [pred, lift, hInj.eq_iff]
  change (∃ m, B.after.marks.find? pred = some m ∧ m.rank = none) ↔
    (∃ m, H.marks.find? (fun m => decide (m.vertex = a)) = some m ∧ m.rank = none)
  rw [hm.2, List.find?_append, List.find?_map, hp]
  cases h : H.marks.find? (fun m => decide (m.vertex = a)) with
  | none =>
    simp only [Option.map_none, Option.none_or, reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨m, hfind, hr⟩
    exact he m (List.mem_of_find?_eq_some hfind) hr
  | some m => simp

private theorem addressMeet_fork {v k : ℕ} (T : MarkedSkeleton v k)
    {x y z : Fin (v+1)} (hx : x ≠ 0) (hxy : x ≠ y)
    (hpx : T.parent x = z) (hpy : T.parent y = z)
    (hx1 : T.level x = 1) (hy1 : T.level y = 1) (hz : T.level z < 1) :
    addressMeet T (x,1) (y,1) = T.level z := by
  have hlt (i j : Fin (v+1)) (hn : i ≠ j) (hp : T.parent j = z)
      (hi : T.level i = 1) : ¬ onAncestry T i j := by
    intro h
    have hl := ancestryLevel_le (hp ▸ ancestryParent h hn)
    rw [hi] at hl
    exact hz.not_ge hl
  have hx' := hlt x y hxy hpy hx1
  have hy' := hlt y x hxy.symm hpx hy1
  have hv : 1 ≤ v := by
    have hval := x.isLt
    have h0 : x.val ≠ 0 := fun h => hx (Fin.ext h)
    omega
  have hleft : onAncestry T z x := ⟨1, hv, hpx⟩
  have hright : onAncestry T z y := ⟨1, hv, hpy⟩
  let levels : Set ℝ := {r | ∃ i, onAncestry T i x ∧ onAncestry T i y ∧ r = (T.level i : ℝ)}
  have hmem : (T.level z : ℝ) ∈ levels := ⟨z, hleft, hright, rfl⟩
  have hlo : ∀ r ∈ levels, r ≤ (T.level z : ℝ) := by
    rintro r ⟨i, hi, hj, rfl⟩
    have hix : i ≠ x := fun e => hx' (e ▸ hj)
    exact ancestryLevel_le (hpx ▸ ancestryParent hi hix)
  have hsup := le_antisymm (csSup_le ⟨_, hmem⟩ hlo) (le_csSup ⟨_, hlo⟩ hmem)
  simp only [addressMeet, hxy, hx', hy', ite_false]
  change projIcc 0 1 _ (sSup levels) = T.level z
  rw [hsup, projIcc_of_mem _ (T.level z).property]

private theorem strictFuturePairMeet {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hg : CanonicalAppendGeometry A)
    {a : AddressChoice H.vertices} {w : ℝ} (ha : legalChoice D H.skeleton a)
    (hw : w ∈ Ioo 0 (1-D.s)) (hlt : (choiceAddress D H.skeleton a).2 < freeQuantile D w) :
    let B := A.branch a w
    pairMeet B.after.original (B.first,B.second) = freeQuantile D w := by
  intro B
  obtain ⟨_, z, _, _, hz, _, _, hfirst, hsecond, hfields, _, _⟩ :=
    hg.2.2.2.2.1 a w ha hw hlt
  change FreshExit B z B.first at hfirst
  change FreshExit B z B.second at hsecond
  let T := B.after.skeleton
  change T.level z = freeQuantile D w at hz
  apply Eq.trans _ hz
  rw [pairMeet, terminalMeets_of_contraction _ _ _ _ ⟨B.after.contraction⟩ B.first B.second]
  change addressMeet T (T.terminal B.first,1) (T.terminal B.second,1) = T.level z
  by_cases htop : T.level z = 1
  · have hx : T.terminal B.first = z := by simpa only [FreshExit, T, htop, ite_true] using hfirst.2
    have hy : T.terminal B.second = z := by simpa only [FreshExit, T, htop, ite_true] using hsecond.2
    simp [hx, hy, addressMeet, htop]
  · have hx := hfirst.2
    have hy := hsecond.2
    change (if T.level z = 1 then _ else _) at hx hy
    rw [ite_eq_right htop] at hx hy
    exact addressMeet_fork T hx.1 (fun e => htop (hfields e).2) hx.2.1 hy.2.1
      (T.ends _) (T.ends _) (lt_of_le_of_ne (T.level z).property.2 htop)

@[expose] public def oldAndCurrentIntegral {D : Trial} {k : ℕ} (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : ℝ :=
  let ω := addressRankMeasure D H.skeleton
  (∑ i, ∑ j, if hij : i ≠ j then F (.oldPair i j hij) else 0) -
    2 * (∑ i, ∫ a, F (.oldFresh i a) ∂ω) +
    (∫ a, ∫ b, F (.separate a b) ∂ω ∂ω) +
    (∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂ω)

private theorem withinMoveIntegral_zero {D : Trial} {k : ℕ} (H : HistoryTree k) :
    withinMoveIntegral (D := D) H (fun _ => 0) = 0 := by
  simp [withinMoveIntegral, rankedSourceEvaluation]

private theorem dropStrictFuture {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (F : WithinMove H.vertices k → ℝ)
    (hzero : ∀ a, legalChoice D H.skeleton a → ∀ᵐ w ∂freeRanks D.s,
      w ∈ Ioo 0 (1-D.s) → (choiceAddress D H.skeleton a).2 < freeQuantile D w →
        F (.branch a w) = 0) :
    withinMoveIntegral (D := D) H F = oldAndCurrentIntegral (D := D) H F := by
  let ω := addressRankMeasure D H.skeleton
  have hfuture :
      (∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
        F (.branch a w) ∂freeRanks D.s) ∂ω) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [(addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1] with a ha
    let U : Set ℝ := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hU : MeasurableSet U :=
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s) measurableSet_Ioi
    have hw : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (s := U) (hzero a ha),
      ae_restrict_of_ae (s := U) hw, ae_restrict_mem (μ := freeRanks D.s) hU] with w he hw hlt
    exact he hw hlt
  simp only [withinMoveIntegral, rankedSourceEvaluation, oldAndCurrentIntegral,
    show (addressRankMeasure D H.skeleton) = ω from rfl, hfuture,
    integral_zero, mul_zero, add_zero]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j <;> simp [hij]

private def taggedPayoff {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (r s : Level) (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  if atOriginalTag X.history X.first r ∧ atOriginalTag X.history X.second s then
    scalarPairMoment D X a b {0, 1, 2} else 0

private theorem restrictedMoment_dropStrictFuture {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) (r s : Level)
    (hatom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    restrictedScalarJointMoment D A a b r s =
      oldAndCurrentIntegral (D := D) A.base (fun u =>
        oldAndCurrentIntegral (D := D) (u.apply A.first).after (taggedPayoff A a b r s u)) := by
  change withinMoveIntegral (D := D) A.base (fun u =>
    withinMoveIntegral (D := D) (u.apply A.first).after (taggedPayoff A a b r s u)) = _
  rw [dropStrictFuture A.base (Nat.zero_lt_of_lt a.isLt)]
  · congr 1
    funext u
    let U := u.apply A.first
    apply dropStrictFuture U.after (Nat.zero_lt_of_lt U.first.isLt)
    intro c hc
    filter_upwards [hatom s] with w hw hmem hlt
    have hmeet := strictFuturePairMeet (A.secondGeometry u) hc hmem hlt
    apply ite_eq_right
    intro h
    exact hw (hmeet.symm.trans h.2.1)
  · intro c hc
    filter_upwards [hatom r] with w hw hmem hlt
    let u : A.FirstChoice := .branch c w
    let U := u.apply A.first
    have hmeet := strictFuturePairMeet A.firstGeometry hc hmem hlt
    have hpay (v : A.SecondChoice u) : taggedPayoff A a b r s u v = 0 := by
      let V := v.apply (A.second u)
      have hv := keptPairMeet V U.first U.second
      apply ite_eq_right
      intro h
      exact hw ((hv.trans hmeet).symm.trans h.1.1)
    change withinMoveIntegral (D := D) U.after (taggedPayoff A a b r s u) = 0
    rw [show taggedPayoff A a b r s u = fun _ => 0 from funext hpay]
    exact withinMoveIntegral_zero (D := D) U.after

@[expose] public def currentMoveLegal {D : Trial} {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ c | .same c => legalChoice D H.skeleton c
  | .separate c e => legalChoice D H.skeleton c ∧ legalChoice D H.skeleton e
  | .branch _ _ => False

private theorem newMarks_haveRanks {v v' : ℕ} (n : ℕ) (z : Fin (v'+1))
    (c : AddressChoice v) : ∀ m ∈ newChoiceMark n z c, m.rank ≠ none := by
  cases c with
  | inl i => simp [newChoiceMark]
  | inr z =>
    obtain ⟨i,w⟩ := z
    simp [newChoiceMark]

private theorem legalMoveAppendMarks {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hg : CanonicalAppendGeometry A)
    (u : WithinMove H.vertices k) (hu : currentMoveLegal (D := D) H u) :
    ∃ extras, AppendMarks (u.apply A) extras ∧ ∀ m ∈ extras, m.rank ≠ none := by
  cases u with
  | oldPair i j hij => exact ⟨[], (hg.1 i j hij).2.2.2, by simp⟩
  | oldFresh i c =>
    obtain ⟨z, _, _, _, _, hmark⟩ := hg.2.1 i c hu
    exact ⟨_, hmark, newMarks_haveRanks _ z c⟩
  | separate c e =>
    obtain ⟨z,w,_,_,_,_,_,_,hmark⟩ :=
      hg.2.2.1 c e (show legalChoice D H.skeleton c from hu.1) hu.2
    refine ⟨_, hmark, fun m hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact newMarks_haveRanks _ z c m hm
    · exact newMarks_haveRanks _ w e m hm
  | same c =>
    obtain ⟨z,_,_,_,_,_,hmark⟩ := hg.2.2.2.1 c hu
    exact ⟨_, hmark, newMarks_haveRanks _ z c⟩
  | branch _ _ => exact hu.elim

private theorem oldAndCurrentIntegral_congr {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    {F G : WithinMove H.vertices k → ℝ}
    (h : ∀ u, currentMoveLegal (D := D) H u → F u = G u) :
    oldAndCurrentIntegral (D := D) H F = oldAndCurrentIntegral (D := D) H G := by
  let ω := addressRankMeasure D H.skeleton
  have hlegal : ∀ᵐ c ∂ω, legalChoice D H.skeleton c :=
    (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have hPair :
      (∑ i, ∑ j, if hij : i ≠ j then F (.oldPair i j hij) else 0) =
      ∑ i, ∑ j, if hij : i ≠ j then G (.oldPair i j hij) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [dite_eq_left hij, h (.oldPair i j hij) trivial]
  have hFresh (i : Fin k) : (∫ c, F (.oldFresh i c) ∂ω) = ∫ c, G (.oldFresh i c) ∂ω :=
    integral_congr_ae (hlegal.mono fun c hc => h (.oldFresh i c) hc)
  have hSeparate : (∫ c, ∫ e, F (.separate c e) ∂ω ∂ω) =
      ∫ c, ∫ e, G (.separate c e) ∂ω ∂ω :=
    integral_congr_ae (hlegal.mono fun c hc =>
      integral_congr_ae (hlegal.mono fun e he => h (.separate c e) ⟨hc,he⟩))
  have hSame : (∫ c, cdf D (choiceAddress D H.skeleton c).2 * F (.same c) ∂ω) =
      ∫ c, cdf D (choiceAddress D H.skeleton c).2 * G (.same c) ∂ω :=
    integral_congr_ae (hlegal.mono fun c hc => congrArg (_ * ·) (h (.same c) hc))
  simp only [oldAndCurrentIntegral, show addressRankMeasure D H.skeleton = ω from rfl,
    hPair, hFresh, hSeparate, hSame]

@[expose] public def restrictedSecondMoment {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (a b : Fin k) (s : Level) (u : A.FirstChoice) : ℝ :=
  oldAndCurrentIntegral (D := D) (u.apply A.first).after (fun v =>
    let X := A.summand u v
    if atOriginalTag X.history X.second s then scalarPairMoment D X a b {0, 1, 2} else 0)

public theorem restrictedMoment_firstTag {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (a b : Fin k) (r s : Level)
    (hatom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z) :
    restrictedScalarJointMoment D A a b r s =
      oldAndCurrentIntegral (D := D) A.base (fun u =>
        let U := u.apply A.first
        if atOriginalTag U.after (U.first,U.second) r
        then restrictedSecondMoment A a b s u else 0) := by
  rw [restrictedMoment_dropStrictFuture A a b r s hatom]
  apply oldAndCurrentIntegral_congr _ (Nat.zero_lt_of_lt a.isLt)
  intro u hu
  let U := u.apply A.first
  have hk : 0 < U.arity := Nat.zero_lt_of_lt U.first.isLt
  by_cases hf : atOriginalTag U.after (U.first,U.second) r
  · rw [ite_eq_left hf]
    unfold restrictedSecondMoment
    apply oldAndCurrentIntegral_congr _ hk
    intro v hv
    obtain ⟨_, hm, hr⟩ := legalMoveAppendMarks (A.secondGeometry u) v hv
    have tag := (keepOriginalTag (v.apply (A.second u)) hm hr U.first U.second r).2 hf
    dsimp only [U] at tag
    simp only [taggedPayoff, ConnectedAppends.summand, tag, true_and]
    rfl
  · rw [ite_eq_right hf]
    have hzero : oldAndCurrentIntegral (D := D) U.after (fun _ => 0) = 0 := by
      simp [oldAndCurrentIntegral]
    rw [← hzero]
    apply oldAndCurrentIntegral_congr _ hk
    intro v hv
    obtain ⟨_, hm, hr⟩ := legalMoveAppendMarks (A.secondGeometry u) v hv
    have tag := (keepOriginalTag (v.apply (A.second u)) hm hr U.first U.second r).not.mpr hf
    dsimp only [U] at tag
    simp only [taggedPayoff, ConnectedAppends.summand, tag, false_and, ite_false]

@[expose] public def reducedProtectedMoment {D : Trial} {p q : Level}
    (A : protectedAppendsChoice D p q) (r s : Level) : ℝ :=
  oldAndCurrentIntegral (D := D) A.val.base (fun u =>
    let U := u.apply A.val.first
    if atOriginalTag U.after (U.first,U.second) r
    then restrictedSecondMoment A.val 0 1 s u else 0)

private theorem taggedJointOtherMoment_reduction
    (source : CompensatedSourceMarkedLimitWithAtomsStatement) :
    TaggedJointOtherMomentV2Statement ↔
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
        SectionFive D K tag → ∀ p q : Level, p ∈ freeSupport D ∩ physicalInterior →
        q ∈ freeSupport D ∩ physicalInterior → q < p →
        ∀ A : protectedAppendsChoice D p q,
          reducedProtectedMoment A p q = 0 ∧
          reducedProtectedMoment A q p = 0 ∧
          reducedProtectedMoment A q q = 0 := by
  constructor
  · intro h D K tag ht hD p q hp hq hpq A
    have hAtom := atomlessRanks source ht hD
    have hp' : p ∈ ({p,q} : Set Level) := by simp
    have hq' : q ∈ ({p,q} : Set Level) := by simp
    refine ⟨?_, ?_, ?_⟩
    · exact (restrictedMoment_firstTag A.val 0 1 p q hAtom).symm.trans
        (h D K tag ht hD p q hp hq hpq.le A p q hp' hq' (fun he => hpq.ne he.2))
    · exact (restrictedMoment_firstTag A.val 0 1 q p hAtom).symm.trans
        (h D K tag ht hD p q hp hq hpq.le A q p hq' hp' (fun he => hpq.ne he.1))
    · exact (restrictedMoment_firstTag A.val 0 1 q q hAtom).symm.trans
        (h D K tag ht hD p q hp hq hpq.le A q q hq' hq' (fun he => hpq.ne he.1))
  · intro h D K tag ht hD p q hp hq hpq A r s hr hs hn
    obtain ⟨hstrict, htPair⟩ := tagCases hpq hr hs hn
    obtain ⟨hpq', hqp', hqq'⟩ := h D K tag ht hD p q hp hq hstrict A
    rw [restrictedMoment_firstTag A.val 0 1 r s (atomlessRanks source ht hD)]
    rcases htPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hpq'
    · exact hqp'
    · exact hqq'

@[expose] public def OnStrictProtectedPackets
    (P : ∀ {D : Trial} {p q : Level}, protectedAppendsChoice D p q → Prop) : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p q : Level, p ∈ freeSupport D ∩ physicalInterior →
    q ∈ freeSupport D ∩ physicalInterior → q < p → ∀ A : protectedAppendsChoice D p q, P A

@[expose] public def LaterEarlierInnerV3Statement : Prop :=
  OnStrictProtectedPackets (fun {D} {p q} A =>
    ∀ u, currentMoveLegal (D := D) A.val.base u →
      let U := u.apply A.val.first
      atOriginalTag U.after (U.first, U.second) p →
      restrictedSecondMoment A.val 0 1 q u = 0)

@[expose] public def EarlierLaterSwapV3Statement : Prop :=
  OnStrictProtectedPackets (fun {_} {p q} A =>
    reducedProtectedMoment A q p = reducedProtectedMoment A p q)

@[expose] public def EarlierTwiceCurrentRowsV3Statement : Prop :=
  OnStrictProtectedPackets (fun {_} {_ q} A => reducedProtectedMoment A q q = 0)

public theorem taggedJointOtherV3_of_current_rows
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (inner : LaterEarlierInnerV3Statement) (swap : EarlierLaterSwapV3Statement)
    (twice : EarlierTwiceCurrentRowsV3Statement) : TaggedJointOtherMomentV2Statement := by
  apply (taggedJointOtherMoment_reduction source).2
  intro D K tag htag hD p q hp hq hqp A
  have first : reducedProtectedMoment A p q = 0 := by
    have hZero : oldAndCurrentIntegral (D := D) A.val.base (fun _ => 0) = 0 := by
      simp [oldAndCurrentIntegral]
    refine Eq.trans ?_ hZero
    unfold reducedProtectedMoment
    apply oldAndCurrentIntegral_congr _ (by decide)
    intro u hu
    dsimp only
    split
    · rename_i ht
      exact inner D K tag htag hD p q hp hq hqp A u hu ht
    · rfl
  exact ⟨first, (swap D K tag htag hD p q hp hq hqp A).trans first,
    twice D K tag htag hD p q hp hq hqp A⟩

end SKUpper.TaggedEarlierV3
