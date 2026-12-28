module
public import SKUpper.Assemblies.VI.ReservedObservedSpineV1
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import all SKUpper.Marked.SubdivisionObserved
import SKUpper.Marked.SubdivisionObservedRecords

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

namespace SKUpper.Route
open Marked

private theorem map_fork_compProd {A L S B : Type} [MeasurableSpace A] [MeasurableSpace L]
    [MeasurableSpace S] [MeasurableSpace B]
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

private abbrev Record (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (VectorBrownianSample m) (Configuration m) T

theorem rawLaw_map_spine_oppositeSideSpins {m d : ℕ} (R : CascadeRow m)
    (hR : AdmissibleRow R) (sch : ℕ → Level) (h₁ : sch 0 = 1) (hq : Antitone sch)
    (h₀ : sch (d+1) = 0) (U V W : FiniteTerminalGenealogy d)
    (a : SpinAddress U) (b : SpinAddress V) (c : SpinAddress W) :
    let T : FiniteTerminalGenealogy (d+1) := .advance (.fork U (.fork V W))
    let read : RawSample m T → ObservedPrefixState m × (Configuration m × Configuration m) :=
      fun z => ((z.1, fieldAlong R sch T (.inl a) 0 z.2),
        spinAt (T := T) (.inr (.inl b)) z.2, spinAt (T := T) (.inr (.inr c)) z.2)
    let side := rowTerminalFromV3 R (sch d) ×ₖ rowTerminalFromV3 R (sch d)
    (rawLaw R sch T).map read =
      ((rowRoot R).bind (fun g => rowObservedPrefixKernel R 0 1 (g,0))) ⊗ₘ
        side.comap (fun p : ObservedPrefixState m => (p.1,p.2 (sch d))) (by fun_prop) := by
  dsimp only
  let T₂ : FiniteTerminalGenealogy d := .fork V W
  let T : FiniteTerminalGenealogy (d+1) := .advance (.fork U T₂)
  let q := sch d
  let edge := rowScheduleKernel R sch
  have he := Subdivision.rowScheduleKernel_markov_admissible R hR sch hq
  have ha := Subdivision.rowScheduleKernel_apply_admissible R hR sch
  let _ := (normalizedRowLawsV3.1 m R hR).1
  let _ := he d
  let _ := rowRecordKernel_markov R sch edge he U
  let _ := rowRecordKernel_markov R sch edge he T₂
  let _ := rowTerminalFromV3_markov R hR q
  let μ := rowRoot R ⊗ₘ rowPrefixKernel (edge d)
  let enter := rowPrefixEntrance R 0 q
  have hEnter : Measurable enter := measurable_rowPrefixEntrance _ _ _
  let left := (rowRecordKernel R sch edge U).comap enter hEnter
  let right := (rowRecordKernel R sch edge T₂).comap enter hEnter
  let rightRead : Record m T₂ → Configuration m × Configuration m := Prod.map (spinAt (T := V) b) (spinAt (T := W) c)
  have hRight : Measurable rightRead :=
    (measurable_observationLeafSpin V b).prodMap (measurable_observationLeafSpin W c)
  let K := (rowTerminalFromV3 R q ×ₖ rowTerminalFromV3 R q).comap
    (fun p : ObservedPrefixState m => (p.1,p.2 q)) (by fun_prop)
  let side := (rowTerminalFromV3 R q ×ₖ rowTerminalFromV3 R q).comap enter hEnter
  let spine : RowPrefix m × Record m U → ObservedPrefixState m :=
    fun p => (p.1.1, fieldAlong R sch (.advance U) a 0 (p.1.2,p.2))
  have hSpine : Measurable spine := measurable_fst.fst.prodMk (Measurable.of_eval fun t =>
    (measurable_fieldAlong R sch (.advance U) a t).comp
      (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hK (p : RowPrefix m × Record m U) : K (spine p) = side p.1 := by
    have heq : (spine p).2 q = edgeField R 0 0 p.1.2 q := by
      change fieldAlong R sch (.advance U) a 0 (p.1.2,p.2) q = _
      simp only [q, fieldAlong, le_rfl, ite_true, h₀, observedSegment, min_self,
        max_eq_right (show (0 : Level) ≤ sch d from (sch d).property.1)]
    change (rowTerminalFromV3 R q ×ₖ rowTerminalFromV3 R q)
      ((spine p).1, (spine p).2 q) =
      (rowTerminalFromV3 R q ×ₖ rowTerminalFromV3 R q) (enter p.1)
    rw [heq]
    rfl
  let read : RawSample m T → ObservedPrefixState m × (Configuration m × Configuration m) :=
    fun z => ((z.1, fieldAlong R sch T (.inl a) 0 z.2),
      spinAt (T := T) (.inr (.inl b)) z.2, spinAt (T := T) (.inr (.inr c)) z.2)
  let rawSpine : RawSample m T → ObservedPrefixState m :=
    fun z => (z.1, fieldAlong R sch T (.inl a) 0 z.2)
  have hRawSpine : Measurable rawSpine := measurable_fst.prodMk (Measurable.of_eval fun t =>
    (measurable_fieldAlong R sch T (.inl a) t).comp
      (measurable_const.prodMk measurable_snd))
  have hRead : Measurable read := hRawSpine.prodMk
    (((measurable_observationLeafSpin T (.inr (.inl b))).prodMk
      (measurable_observationLeafSpin T (.inr (.inr c)))).comp measurable_snd)
  have raw_eq : (rawLaw R sch T).map MeasurableEquiv.prodAssoc.symm = μ ⊗ₘ (left ×ₖ right) := by
    rw [rawLaw_advance_eq_compProd R sch edge he ha, h₀, rowRecordKernel,
      Kernel.comap_prod]
  have hMap : right.map rightRead = side := by
    unfold right side
    rw [← Kernel.comap_map_comm _ hEnter hRight]
    rw [rowRecordKernel_map_oppositeSpinsV3 R hR sch h₁ hq edge he ha V W b c]
  let read' : RowPrefix m × (Record m U × (Configuration m × Configuration m)) →
       ObservedPrefixState m × (Configuration m × Configuration m) :=
    fun z => (spine (z.1,z.2.1),z.2.2)
  have hRead' : Measurable read' :=
    (hSpine.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  let strip : RowPrefix m × (Record m U × Record m T₂) →
      RowPrefix m × (Record m U × (Configuration m × Configuration m)) :=
    Prod.map id (Prod.map id rightRead)
  have hStrip : Measurable strip := measurable_id.prodMap (measurable_id.prodMap hRight)
  have hReadEq : read = (read' ∘ strip) ∘ MeasurableEquiv.prodAssoc.symm := by
    funext z
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext t
    simp only [read, read', strip, spine, Function.comp_apply]
    change fieldAlong R sch T (.inl a) 0 z.2 t =
      fieldAlong R sch (.advance U) a 0 (z.2.1,z.2.2.1) t
    by_cases ht : t ≤ q
    · simp only [T, fieldAlong, q] at ht ⊢
      simp only [ht, ite_true]
    · simp only [T, fieldAlong, q] at ht ⊢
      simp only [ht, ite_false, Sum.elim_inl]
  have hJoint : (rawLaw R sch T).map read = ((μ ⊗ₘ left).map spine) ⊗ₘ K := by
    rw [hReadEq, ← Measure.map_map (hRead'.comp hStrip) (MeasurableEquiv.measurable _),
      raw_eq, ← Measure.map_map hRead' hStrip]
    change ((μ ⊗ₘ (left ×ₖ right)).map (Prod.map id (Prod.map id rightRead))).map read' = _
    rw [← Measure.compProd_map (measurable_id.prodMap hRight),
      ← Kernel.map_prod_map left right measurable_id hRight, Kernel.map_id, hMap]
    exact map_fork_compProd μ left side spine hSpine K hK
  have hMarg := congrArg (Measure.map Prod.fst) hJoint
  rw [Measure.map_map measurable_fst hRead] at hMarg
  change (rawLaw R sch T).map rawSpine = (((μ ⊗ₘ left).map spine) ⊗ₘ K).fst at hMarg
  rw [Measure.fst_compProd] at hMarg
  change (rawLaw R sch T).map read = _
  rw [hJoint, ← hMarg, rawLaw_map_observedSpine R hR sch h₁ hq h₀ T (.inl a)]

set_option backward.isDefEq.respectTransparency false in

theorem protectedSeed_spineSideLaw {D : Trial} {p q : Level} {G : OriginalTree 4}
    (seed : IsProtectedOriginal p q G) :
    (rawLaw (physicalRow D) G.level G.tree).map
      (fun z : RawSample D.N G.tree =>
        ((z.1, fieldAlong (physicalRow D) G.level G.tree (G.labels 0) 0 z.2),
          spinAt (T := G.tree) (G.labels 2) z.2, spinAt (T := G.tree) (G.labels 3) z.2)) =
      ((rowRoot (physicalRow D)).bind
        (fun g => rowObservedPrefixKernel (physicalRow D) 0 1 (g,0))) ⊗ₘ
          (rowTerminalFromV3 (physicalRow D) q ×ₖ rowTerminalFromV3 (physicalRow D) q).comap
            (fun x : ObservedPrefixState D.N => (x.1,x.2 q)) (by fun_prop) := by
  obtain ⟨hq, rfl⟩ := seed
  let U : FiniteTerminalGenealogy 2 := .advance (.fork (.advance .leaf) (.advance .leaf))
  let V : FiniteTerminalGenealogy 2 := .advance (.advance .leaf)
  have h0 : protectedLabels 0 = .inl (.inl ()) := by rfl
  have h2 : protectedLabels 2 = .inr (.inl ()) := by rfl
  have h3 : protectedLabels 3 = .inr (.inr ()) := by rfl
  simp only [h0,h2,h3]
  exact rawLaw_map_spine_oppositeSideSpins (physicalRow D) (physicalSourceRow_admissible D)
      (protectedSchedule p q) rfl hq rfl U V V (.inl ()) () ()

end SKUpper.Route
