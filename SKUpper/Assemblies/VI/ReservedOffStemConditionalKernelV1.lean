module
public import SKUpper.Assemblies.VI.ReservedObservedSpineV1
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.Marked.Receiver
import all SKUpper.Marked.SubdivisionObserved
import SKUpper.Marked.SubdivisionObservedRecords

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

namespace SKUpper.Route
open Marked

private theorem map_fork_through_retained_state {A L S B : Type}
    [MeasurableSpace A] [MeasurableSpace L] [MeasurableSpace S] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (left : Kernel A L) [IsMarkovKernel left]
    (side : Kernel A S) [IsMarkovKernel side]
    (read : A × L → B) (hRead : Measurable read) (K : Kernel B S) [IsMarkovKernel K]
    (hK : ∀ z, K (read z) = side z.1) :
    (μ ⊗ₘ (left ×ₖ side)).map (fun z => (read (z.1,z.2.1), z.2.2)) =
      ((μ ⊗ₘ left).map read) ⊗ₘ K := by
  let K' := Kernel.prodMkRight L side
  have hprod : left ×ₖ side = left ⊗ₖ K' := by
    ext a s hs
    rw [Kernel.prod_apply' _ _ _ hs, Kernel.compProd_apply hs]
    rfl
  have he : K' = K.comap read hRead := by
    ext z : 1
    exact (hK z).symm
  change (μ ⊗ₘ (left ×ₖ side)).map
    (Prod.map read id ∘ MeasurableEquiv.prodAssoc.symm) = _
  rw [← Measure.map_map (hRead.prodMap measurable_id) (MeasurableEquiv.measurable _),
    hprod, Measure.compProd_assoc, he, Subdivision.map_compProd_comap_first]

private abbrev BranchRecord (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (VectorBrownianSample m) (Configuration m) T

theorem rawLaw_map_spine_offStemRecordV1 {m d : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (sch : ℕ → Level)
    (h₁ : sch 0 = 1) (hq : Antitone sch) (h₀ : sch (d+1) = 0)
    (U V : FiniteTerminalGenealogy d) (a : SpinAddress U) :
    let T : FiniteTerminalGenealogy (d+1) := .advance (.fork U V)
    let read : RawSample m T → ObservedPrefixState m ×
        Records (VectorBrownianSample m) (Configuration m) V :=
      fun z => ((z.1, fieldAlong R sch T (.inl a) 0 z.2), z.2.2.2)
    let atFork : ObservedPrefixState m → Couplings m × (Fin m → ℝ) :=
      fun p => (p.1,p.2 (sch d))
    (rawLaw R sch T).map read =
      ((rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g,0))) ⊗ₘ
        (rowRecordKernel R sch (rowScheduleKernel R sch) V).comap atFork
          (measurable_fst.prodMk ((measurable_pi_apply (sch d)).comp measurable_snd)) := by
  dsimp only
  let T : FiniteTerminalGenealogy (d+1) := .advance (.fork U V)
  let q := sch d
  let edge := rowScheduleKernel R sch
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR sch hq
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR sch
  let _ := (normalizedRowLawsV3.1 m R hR).1
  let _ := he d
  let _ := rowRecordKernel_markov R sch edge he U
  let _ := rowRecordKernel_markov R sch edge he V
  let μ := rowRoot R ⊗ₘ rowPrefixKernel (edge d)
  let enter := rowPrefixEntrance R 0 q
  have hEnter : Measurable enter := measurable_rowPrefixEntrance _ _ _
  let left := (rowRecordKernel R sch edge U).comap enter hEnter
  let right := (rowRecordKernel R sch edge V).comap enter hEnter
  let K := (rowRecordKernel R sch edge V).comap
    (fun p : ObservedPrefixState m => (p.1,p.2 q))
    (measurable_fst.prodMk ((measurable_pi_apply q).comp measurable_snd))
  let spine : RowPrefix m × BranchRecord m U → ObservedPrefixState m :=
    fun p => (p.1.1, fieldAlong R sch (.advance U) a 0 (p.1.2,p.2))
  have hSpine : Measurable spine := measurable_fst.fst.prodMk (Measurable.of_eval fun t =>
    (measurable_fieldAlong R sch (.advance U) a t).comp
      (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hK (p : RowPrefix m × BranchRecord m U) : K (spine p) = right p.1 := by
    have heq : (spine p).2 q = edgeField R 0 0 p.1.2 q := by
      change fieldAlong R sch (.advance U) a 0 (p.1.2,p.2) q = _
      simp only [q, fieldAlong, le_rfl, ite_true, h₀, observedSegment, min_self,
        max_eq_right (show (0 : Level) ≤ sch d from (sch d).property.1)]
    change rowRecordKernel R sch edge V ((spine p).1, (spine p).2 q) =
      rowRecordKernel R sch edge V (enter p.1)
    rw [heq]
    rfl
  let read : RawSample m T → ObservedPrefixState m × BranchRecord m V :=
    fun z => ((z.1, fieldAlong R sch T (.inl a) 0 z.2), z.2.2.2)
  let rawSpine : RawSample m T → ObservedPrefixState m :=
    fun z => (z.1, fieldAlong R sch T (.inl a) 0 z.2)
  have hRawSpine : Measurable rawSpine := measurable_fst.prodMk (Measurable.of_eval fun t =>
    (measurable_fieldAlong R sch T (.inl a) t).comp
      (measurable_const.prodMk measurable_snd))
  have hRead : Measurable read := hRawSpine.prodMk measurable_snd.snd.snd
  have raw_eq : (rawLaw R sch T).map MeasurableEquiv.prodAssoc.symm = μ ⊗ₘ (left ×ₖ right) := by
    rw [rawLaw_advance_eq_compProd R sch edge he ha, h₀, rowRecordKernel, Kernel.comap_prod]
  let rejoin : RowPrefix m × (BranchRecord m U × BranchRecord m V) →
      ObservedPrefixState m × BranchRecord m V := fun z => (spine (z.1,z.2.1),z.2.2)
  have hRejoin : Measurable rejoin :=
    (hSpine.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have hEq : read = rejoin ∘ MeasurableEquiv.prodAssoc.symm := by
    funext z
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext t
    change fieldAlong R sch T (.inl a) 0 z.2 t =
      fieldAlong R sch (.advance U) a 0 (z.2.1,z.2.2.1) t
    by_cases ht : t ≤ q
    · simp only [T, fieldAlong, q] at ht ⊢
      simp only [ht, ite_true]
    · simp only [T, fieldAlong, q] at ht ⊢
      simp only [ht, ite_false, Sum.elim_inl]
  have hJoint : (rawLaw R sch T).map read = ((μ ⊗ₘ left).map spine) ⊗ₘ K := by
    rw [hEq, ← Measure.map_map hRejoin (MeasurableEquiv.measurable _), raw_eq]
    exact map_fork_through_retained_state μ left right spine hSpine K hK
  have hMarg := congrArg (Measure.map Prod.fst) hJoint
  rw [Measure.map_map measurable_fst hRead] at hMarg
  change (rawLaw R sch T).map rawSpine = (((μ ⊗ₘ left).map spine) ⊗ₘ K).fst at hMarg
  rw [Measure.fst_compProd] at hMarg
  change (rawLaw R sch T).map read = _
  rw [hJoint, ← hMarg, rawLaw_map_observedSpine R hR sch h₁ hq h₀ T (.inl a)]

private theorem map_terminalCompProd {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsMarkovKernel κ]
    (read : A × B → ℝ) (hRead : Measurable read) :
    (μ ⊗ₘ κ).map (fun z => (z.1, read z)) = μ ⊗ₘ (Kernel.id ×ₖ κ).map read := by
  ext S hS
  have hPair : Measurable (fun z : A × B => (z.1, read z)) :=
    measurable_fst.prodMk hRead
  rw [Measure.map_apply hPair hS, Measure.compProd_apply (hPair hS), Measure.compProd_apply hS]
  apply lintegral_congr
  intro x
  rw [Kernel.map_apply _ hRead, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]
  rw [Measure.map_apply hRead (measurable_prodMk_left hS),
    Measure.map_apply measurable_prodMk_left (hRead (measurable_prodMk_left hS))]
  rfl

theorem fixedJointTerminalLaw_of_nativeSiblingV1
    {Ω Spine Retained Sibling : Type} [MeasurableSpace Ω] [MeasurableSpace Spine]
    [MeasurableSpace Retained] [MeasurableSpace Sibling]
    (P : ProbabilityMeasure Ω) (spine : Ω → Spine) (sibling : Ω → Sibling)
    (retain : Spine → Retained) (hSpine : Measurable spine) (hSibling : Measurable sibling)
    (hRetain : Measurable retain) (κ : Kernel Retained Sibling) [IsMarkovKernel κ]
    (hJoint : (P : Measure Ω).map (fun x => (spine x, sibling x)) =
      ((P : Measure Ω).map spine) ⊗ₘ κ.comap retain hRetain)
    (terminal : Retained × Sibling → ℝ) (hTerminal : Measurable terminal) :
    JointTerminalLaw (P : Measure Ω) (retain ∘ spine)
      (fun x => terminal (retain (spine x), sibling x)) ((Kernel.id ×ₖ κ).map terminal) := by
  let μ := (P : Measure Ω)
  have hRetained : Measurable (retain ∘ spine) := hRetain.comp hSpine
  let _ : IsProbabilityMeasure (μ.map spine) :=
    (Measure.isProbabilityMeasure_map_iff hSpine.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (μ.map (retain ∘ spine)) :=
    (Measure.isProbabilityMeasure_map_iff hRetained.aemeasurable).2 inferInstance
  have hProjected : μ.map (fun x => (retain (spine x), sibling x)) =
      (μ.map (retain ∘ spine)) ⊗ₘ κ := by
    change μ.map (Prod.map retain id ∘ (fun x => (spine x, sibling x))) = _
    rw [← Measure.map_map (hRetain.prodMap measurable_id) (hSpine.prodMk hSibling), hJoint,
      Subdivision.map_compProd_comap_first _ retain hRetain κ, Measure.map_map hRetain hSpine]
  unfold JointTerminalLaw
  change μ.map ((fun z : Retained × Sibling => (z.1, terminal z)) ∘
    (fun x => (retain (spine x), sibling x))) = _
  have hProjection : Measurable (fun x => (retain (spine x), sibling x)) :=
    hRetained.prodMk hSibling
  rw [← Measure.map_map (measurable_fst.prodMk hTerminal) hProjection, hProjected,
    map_terminalCompProd _ κ terminal hTerminal]

theorem nativeOffStemJointTerminalLaw_atForkV1 {m d : ℕ} {B : Type} [MeasurableSpace B]
    (R : CascadeRow m) (hR : AdmissibleRow R) (sch : ℕ → Level)
    (h₁ : sch 0 = 1) (hq : Antitone sch) (h₀ : sch (d+1) = 0)
    (U V : FiniteTerminalGenealogy d) (a : SpinAddress U)
    (retain : ObservedPrefixState m → B) (hRetain : Measurable retain)
    (enter : B → RowEntrance m) (hEnter : Measurable enter)
    (hFactor : ∀ z, enter (retain z) = (z.1, z.2 (sch d)))
    (terminal : B × Records (VectorBrownianSample m) (Configuration m) V → ℝ)
    (hTerminal : Measurable terminal) :
    let T : FiniteTerminalGenealogy (d+1) := .advance (.fork U V)
    let observe : RawSample m T → B := fun z =>
      retain (z.1, fieldAlong R sch T (.inl a) 0 z.2)
    let κ := (rowRecordKernel R sch (rowScheduleKernel R sch) V).comap enter hEnter
    JointTerminalLaw (rawLaw R sch T) observe
      (fun z => terminal (observe z, z.2.2.2)) ((Kernel.id ×ₖ κ).map terminal) := by
  intro T observe κ
  let μ := rawLaw R sch T
  let spine : RawSample m T → ObservedPrefixState m :=
    fun z => (z.1, fieldAlong R sch T (.inl a) 0 z.2)
  let sibling : RawSample m T → BranchRecord m V := fun z => z.2.2.2
  let atFork : ObservedPrefixState m → RowEntrance m := fun z => (z.1, z.2 (sch d))
  have hAtFork : Measurable atFork :=
    measurable_fst.prodMk ((measurable_pi_apply (sch d)).comp measurable_snd)
  have hSpine : Measurable spine := measurable_fst.prodMk (Measurable.of_eval fun t =>
    (measurable_fieldAlong R sch T (.inl a) t).comp
      (measurable_const.prodMk measurable_snd))
  have hSibling : Measurable sibling := measurable_snd.snd.snd
  let _ : IsProbabilityMeasure μ :=
    (normalizedRowLawsV3.1 m R hR).2.2.2.2.2.2.2 _ _ _ h₁ hq h₀
  let _ := rowRecordKernel_markov R sch (rowScheduleKernel R sch)
    (Subdivision.rowScheduleKernel_markov_admissible R hR sch hq) V
  let _ : IsMarkovKernel κ := Kernel.IsMarkovKernel.comap _ _
  have hEntry : (rowRecordKernel R sch (rowScheduleKernel R sch) V).comap atFork hAtFork =
      κ.comap retain hRetain := by
    ext z : 1
    change rowRecordKernel R sch (rowScheduleKernel R sch) V (atFork z) =
      rowRecordKernel R sch (rowScheduleKernel R sch) V (enter (retain z))
    rw [hFactor]
  have hJoint := rawLaw_map_spine_offStemRecordV1 R hR sch h₁ hq h₀ U V a
  change μ.map (fun z => (spine z, sibling z)) =
    ((rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g,0))) ⊗ₘ
      (rowRecordKernel R sch (rowScheduleKernel R sch) V).comap atFork hAtFork at hJoint
  rw [hEntry, ← rawLaw_map_observedSpine R hR sch h₁ hq h₀ T (.inl a)] at hJoint
  let P := μ.toProbabilityMeasure
  exact fixedJointTerminalLaw_of_nativeSiblingV1 P spine sibling retain hSpine hSibling hRetain
    κ hJoint terminal hTerminal

end SKUpper.Route
