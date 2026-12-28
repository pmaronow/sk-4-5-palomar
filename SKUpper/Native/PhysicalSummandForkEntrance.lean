module
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import SKUpper.Definitions.Local.III.ReservedActualSource
public import SKUpper.Native.PhysicalSummandForkMarginals
public import SKUpper.Native.PhysicalSourceNativeAction
public import SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
public import SKUpper.Assemblies.III.PhysicalSourceOrderedPairV3
public import SKUpper.Marked.GenealogyShared
public import SKUpper.Marked.Endpoint
public import SKUpper.MarkedAdapters.RowLawsV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

namespace SKUpper

private theorem measurable_entrance_tag {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (F : A → Measure B) (hF : Measurable F) (hP : ∀ a, IsProbabilityMeasure (F a)) :
    Measurable (fun a => (F a).map (Prod.mk a)) := by
  let K : Kernel A B := ⟨F, hF⟩
  let : IsMarkovKernel K := ⟨hP⟩
  convert! (Kernel.id ×ₖ K).measurable using 1
  funext a
  ext s hs
  exact (Measure.map_apply measurable_prodMk_left hs).trans (Kernel.id_prod_apply' K a hs).symm

private theorem map_tagged_entrance {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (F : A → Measure B) (G : A → Measure C)
    (hF : Measurable F) (hP : ∀ a, IsProbabilityMeasure (F a)) (hG : Measurable G)
    (f : A × B → C) (hf : Measurable f) (h : ∀ a, (F a).map (fun b => f (a,b)) = G a) :
    (μ.bind (fun a => (F a).map (Prod.mk a))).map f = μ.bind G := by
  ext s hs
  rw [Measure.map_apply hf hs,
    Measure.bind_apply (hf hs) (measurable_entrance_tag F hF hP).aemeasurable,
    Measure.bind_apply hs hG.aemeasurable]
  apply lintegral_congr
  intro a
  rw [← h a, Measure.map_apply measurable_prodMk_left (hf hs)]
  exact (Measure.map_apply (show Measurable (fun b => f (a,b)) from
    hf.comp measurable_prodMk_left) hs).symm

theorem treeContinuation_map_fieldAlong_knot {m d : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (q : ℕ → Level) (hq0 : q 0 = 1) (hq : Antitone q)
    (T : FiniteTerminalGenealogy d) (a : SpinAddress T) (g : Couplings m)
    (x : Fin m → ℝ) (j : ℕ) (hj : j ≤ d) :
    (treeContinuation R g q T x).map (fun y => fieldAlong R q T a x y (q j)) =
      edgeEndpoint R g (q d) (q j) x := by
  have hK : Marked.RecordKernelsOn R q :=
    Marked.recordKernelsOn_of_rowKernel R q Marked.normalizedRowLawsV3.1 hR hq0 hq
  have atEntry {n : ℕ} (U : FiniteTerminalGenealogy n) (b : SpinAddress U) (v : Fin m → ℝ) :
      (treeContinuation R g q U v).map (fun y => fieldAlong R q U b v y (q n)) =
      edgeEndpoint R g (q n) (q n) v := by
    have := (hK U).2 g v
    simp only [fieldAlong_before_entry R q hq U b v _ _ le_rfl, Measure.map_const, measure_univ,
      one_smul, Marked.edgeEndpoint_self]
  induction T generalizing x with
  | leaf =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact atEntry _ a x
  | @fork d U V ihU ihV =>
    let := (hK V).2 g x
    cases a with
    | inl a =>
      have hf : Measurable (fun y => fieldAlong R q U a x y (q j)) :=
        (measurable_fieldAlong R q U a (q j)).comp (measurable_const.prodMk measurable_id)
      simp only [treeContinuation, fieldAlong, Sum.elim_inl]
      rw [show (fun y : Records (VectorBrownianSample m) (Configuration m) U ×
          Records (VectorBrownianSample m) (Configuration m) V => fieldAlong R q U a x y.1 (q j)) =
          (fun y => fieldAlong R q U a x y (q j)) ∘ Prod.fst from rfl,
        ← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, ihU a x hj]
    | inr a =>
      have := (hK U).2 g x
      have hf : Measurable (fun y => fieldAlong R q V a x y (q j)) :=
        (measurable_fieldAlong R q V a (q j)).comp (measurable_const.prodMk measurable_id)
      simp only [treeContinuation, fieldAlong, Sum.elim_inr]
      rw [show (fun y : Records (VectorBrownianSample m) (Configuration m) U ×
          Records (VectorBrownianSample m) (Configuration m) V => fieldAlong R q V a x y.2 (q j)) =
          (fun y => fieldAlong R q V a x y (q j)) ∘ Prod.snd from rfl,
        ← Measure.map_map hf measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, ihV a x hj]
  | @advance d U ih =>
    rcases hj.lt_or_eq with hj | rfl
    · have hj' := Nat.lt_succ_iff.mp hj
      let enter := fun w : VectorBrownianSample m => edgeField R (q (d + 1)) x w (q d)
      have he : Measurable enter :=
        (measurable_edgeField_fixed R _ _).comp (measurable_const.prodMk measurable_id)
      let F := fun w => treeContinuation R g q U (enter w)
      let G := fun v => edgeEndpoint R g (q d) (q j) v
      have hG : Measurable G :=
        (Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
          (show Measurable (fun v : Fin m → ℝ => (g, q d, q j, v)) by fun_prop)
      let f := fun y : VectorBrownianSample m × Records (VectorBrownianSample m) (Configuration m) U =>
        fieldAlong R q U a (enter y.1) y.2 (q j)
      have hf : Measurable f := (measurable_fieldAlong R q U a _).comp (he.prodMap measurable_id)
      have hread (y) : fieldAlong R q (.advance U) a x y (q j) = f y := by
        obtain h | h := (hq hj').lt_or_eq
        · simp only [fieldAlong, h.not_ge, ite_false, f, enter]
        · simp only [fieldAlong, h.ge, ite_true, f,
            fieldAlong_before_entry R q hq U a _ _ _ h.ge, enter]
          unfold observedSegment
          rw [min_eq_left h.le, max_eq_right (hq (Nat.le_succ d))]
      rw [funext hread, treeContinuation]
      rw [map_tagged_entrance _ F (G ∘ enter) ((hK U).1.comp (measurable_const.prodMk he))
        (fun _ => (hK U).2 _ _) (hG.comp he) f hf (fun w => ih a (enter w) hj')]
      calc
        (freshEdge R g (q (d + 1)) (q d) x).bind (G ∘ enter) =
            (edgeEndpoint R g (q (d + 1)) (q d) x).bind G := by
          change (freshEdge R g (q (d + 1)) (q d) x).bind (G ∘ enter) =
            ((freshEdge R g (q (d + 1)) (q d) x).map enter).bind G
          unfold Measure.bind
          rw [Measure.map_map hG he]
        _ = _ := (Marked.rowSemigroupV3 m R hR g _ _ _ x
            (hq (Nat.le_succ d)) (hq hj')).2
    · exact atEntry _ a x

theorem rawLaw_map_fieldAlong_knot {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (hq0 : q 0 = 1) (hq : Antitone q) (hd : q d = 0)
    (T : FiniteTerminalGenealogy d) (a : SpinAddress T) (j : ℕ) (hj : j ≤ d) :
    (rawLaw R q T).map (fun y => (y.1, fieldAlong R q T a 0 y.2 (q j))) =
      (rowRoot R).bind (fun g => (edgeEndpoint R g 0 (q j) 0).map (Prod.mk g)) := by
  let F := fun g => treeContinuation R g q T 0
  let E := fun g => edgeEndpoint R g 0 (q j) 0
  have hK : Marked.RecordKernelsOn R q :=
    Marked.recordKernelsOn_of_rowKernel R q Marked.normalizedRowLawsV3.1 hR hq0 hq
  have hF : Measurable F := (hK T).1.comp (measurable_id.prodMk measurable_const)
  have hE : Measurable E :=
    (Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
      (show Measurable (fun g : Couplings m => (g, (0 : Level), q j, (0 : Fin m → ℝ))) by fun_prop)
  have hPE (g) : IsProbabilityMeasure (E g) :=
    ((Marked.normalizedRowLawsV3.2.2 m R hR).2 g 0 (q j) 0 (by rw [← hd]; exact hq hj)).1
  have hfield : Measurable (fun y => fieldAlong R q T a 0 y (q j)) :=
    (measurable_fieldAlong R q T a (q j)).comp (measurable_const.prodMk measurable_id)
  unfold rawLaw
  refine map_tagged_entrance _ F _ hF (fun g => (hK T).2 g 0) (measurable_entrance_tag E hE hPE)
    _ (measurable_fst.prodMk (hfield.comp measurable_snd)) (fun g => ?_)
  rw [show (fun y => (g, fieldAlong R q T a 0 y (q j))) =
      Prod.mk g ∘ (fun y => fieldAlong R q T a 0 y (q j)) from rfl,
    ← Measure.map_map measurable_prodMk_left hfield,
    treeContinuation_map_fieldAlong_knot R hR q hq0 hq T a g 0 j hj, hd]

theorem observedTreeLaw_map_entrance_of_knot {m k l : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (G : OriginalTree k) (path : Fin l → Fin k)
    (mark : Fin l → Level) (slot : Fin l) (j : ℕ) (hj : j ≤ G.depth)
    (hmark : mark slot = G.level j) :
    (observedTreeLaw R G path mark).map (fun y => (y.1, y.2.2 slot)) =
      (rowRoot R).bind (fun g => (edgeEndpoint R g 0 (mark slot) 0).map (Prod.mk g)) := by
  let read : Couplings m × Records (VectorBrownianSample m) (Configuration m) G.tree →
      ObservedTreeSample m k l := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  have hproj : Measurable (fun y : ObservedTreeSample m k l => (y.1, y.2.2 slot)) :=
    measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)
  change ((rawLaw R G.level G.tree).map read).map _ = _
  rw [Measure.map_map hproj hread]
  change (rawLaw R G.level G.tree).map (fun y =>
      (y.1, fieldAlong R G.level G.tree (G.labels (path slot)) 0 y.2 (mark slot))) = _
  rw [hmark]
  exact rawLaw_map_fieldAlong_knot R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2
    G.tree (G.labels (path slot)) j hj

private theorem commonLevel_le_treeDepth {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) : observationCommonLevel T a b ≤ d := by
  induction T with
  | leaf => exact Nat.zero_le _
  | advance U ih => exact (ih a b).trans (Nat.le_succ _)
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact ihU a b
      | inr b => exact le_rfl
    | inr a =>
      cases b with
      | inl b => exact le_rfl
      | inr b => exact ihV a b

theorem physicalSummand_map_pairEntrance {k : ℕ} {H : HistoryTree k} (D : Trial)
    (X : ConnectedSummand H) (anchor mate : Fin k) (originalFirst : Bool) :
    (physicalSummandLaw D X anchor mate).map
        (fun y => (y.1, y.2.2 (if originalFirst then 2 else 1))) =
      physicalSourceForkState D
        (pairMeet X.history.original (if originalFirst then X.second else X.first)) := by
  let G := X.history.original
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original anchor else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original anchor, X.original mate)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let slot : Fin 3 := if originalFirst then 2 else 1
  let ab := if originalFirst then X.second else X.first
  have hmark : mark slot = pairMeet G ab := by cases originalFirst <;> rfl
  let j := observationCommonLevel G.tree (G.labels ab.1) (G.labels ab.2)
  change (observedTreeLaw (physicalRow D) G path mark).map
      (fun y => (y.1, y.2.2 slot)) = physicalSourceForkState D (pairMeet G ab)
  rw [observedTreeLaw_map_entrance_of_knot _ (physicalSourceRow_admissible D) _ _ _ _ j
    (commonLevel_le_treeDepth G.tree _ _) hmark, hmark]
  rfl

namespace ReservedActualTerm

theorem map_freshEntrance {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B) (z : P.occupied) :
    (physicalSummandLaw D (P.summand z) 2 3).map
        (fun y => (y.1, y.2.2 (if P.originalFirst then 2 else 1))) =
      physicalSourceForkState D (pairMeet (P.summand z).history.original (P.freshPair z)) :=
  physicalSummand_map_pairEntrance D (P.summand z) 2 3 P.originalFirst

theorem freshPair_ne {D : Trial} {a : ℝ} {rawError : Bool} {r : ℕ}
    {B : Type} [MeasurableSpace B] (P : ReservedActualTerm D a rawError r B) (z : P.occupied) :
    (P.freshPair z).1 ≠ (P.freshPair z).2 := by
  let A := (P.calculation z).val
  let U := (P.first z).apply A.first
  let V := (P.second z).apply (A.second (P.first z))
  unfold freshPair
  split
  · exact V.distinct
  · exact fun h => U.distinct (V.keep.spin_injective h)

theorem freshPairParts_centered_of_deps
    (hTree : PhysicalSourceTreePairV3Statement) (hFork : PhysicalSourceNativeForkV3Statement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {a : ℝ} {rawError : Bool} {r : ℕ} {B : Type} [MeasurableSpace B]
    (P : ReservedActualTerm D a rawError r B) (z : P.occupied) :
    ∀ part, let X := P.summand z
      let f := fun y => physicalPairPart D X.history.original (P.freshPair z)
        y.1 y.2.1 (y.2.2 (if P.originalFirst then 2 else 1)) part
      Integrable f (physicalSummandLaw D X 2 3) ∧ ∫ y, f y ∂physicalSummandLaw D X 2 3 = 0 :=
  physicalSummand_pairParts_centered_of_source_marginals hTree hFork hD hρ (P.summand z)
    (P.freshPair z) _ (P.freshPair_ne z) (P.map_freshEntrance z)

theorem freshPairParts_centered
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (hD : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {a : ℝ} {rawError : Bool} {r : ℕ} {B : Type} [MeasurableSpace B]
    (P : ReservedActualTerm D a rawError r B) (z : P.occupied) :
    ∀ part, let X := P.summand z
      let f := fun y => physicalPairPart D X.history.original (P.freshPair z)
        y.1 y.2.1 (y.2.2 (if P.originalFirst then 2 else 1)) part
      Integrable f (physicalSummandLaw D X 2 3) ∧ ∫ y, f y ∂physicalSummandLaw D X 2 3 = 0 :=
  freshPairParts_centered_of_deps
    (physicalSourceTreePairV3_of_rowSemigroup Marked.normalizedRowLawsV3.1 Marked.rowSemigroupV3)
    (physicalSourceNativeForkV3_of_edge physicalSourceNativeEdgeV3) hD hρ P z

end ReservedActualTerm
end SKUpper
