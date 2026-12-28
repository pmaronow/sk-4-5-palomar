module
public import SKUpper.Marked.GenealogyVertex
public import SKUpper.Marked.Projection
public import SKUpper.Marked.Continuation

public section
noncomputable section
open MeasureTheory
namespace SKUpper
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

theorem measurable_fieldAlong {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (a : SpinAddress T) (r : Level) :
    Measurable (fun z : (Fin m → ℝ) × Records (VectorBrownianSample m) (Configuration m) T =>
      fieldAlong R q T a z.1 z.2 r) := by
  induction T with
  | leaf =>
    simp only [fieldAlong]
    exact measurable_fst
  | @advance d U ih =>
    simp only [fieldAlong]
    by_cases h : r ≤ q d
    · simp only [h, ite_true, observedSegment]
      exact (measurable_edgeField_fixed R _ _).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · simp only [h, ite_false]
      exact (ih a).comp
        (((measurable_edgeField_fixed R (q (d+1)) (q d)).comp
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
            (measurable_snd.comp measurable_snd))
  | fork T U ihT ihU =>
    cases a with
    | inl a =>
      simp only [fieldAlong, Sum.elim_inl]
      exact (ihT a).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    | inr a =>
      simp only [fieldAlong, Sum.elim_inr]
      exact (ihU a).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

theorem fieldAlong_projectOld {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T)
    (a : SpinAddress T) (x : Fin m → ℝ)
    (y : Records (VectorBrownianSample m) (Configuration m) (finiteCascadeVertexGraft v))
    (r : Level) :
    fieldAlong R q (finiteCascadeVertexGraft v) (finiteCascadeVertexGraftOldLeaf v a) x y r =
      fieldAlong R q T a x (Marked.projectOld v y) r := by
  induction v generalizing x with
  | root T => simp [fieldAlong, Marked.projectOld]
  | @child j T u ih =>
    simp only [finiteCascadeVertexGraftOldLeaf, fieldAlong, Marked.projectOld]
    split
    · rfl
    · exact ih a _ y.2
  | left v ih =>
    cases a with
    | inl a =>
      simpa [fieldAlong, Marked.projectOld, finiteCascadeGraftRecordExtract] using ih a x y.1
    | inr a =>
      simp [fieldAlong, Marked.projectOld]
  | right v ih =>
    cases a with
    | inl a =>
      simp [fieldAlong, Marked.projectOld]
    | inr a =>
      simpa [fieldAlong, Marked.projectOld, finiteCascadeGraftRecordExtract] using ih a x y.2

private def nativeObservation {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    Couplings m × Records (VectorBrownianSample m) (Configuration m) G.tree →
      ObservedTreeSample m k l :=
  fun z => (z.1, (fun a => spinAt (G.labels a) z.2),
    fun h => fieldAlong R G.level G.tree (G.labels (path h)) 0 z.2 (mark h))

private theorem measurable_nativeObservation {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    Measurable (nativeObservation R G path mark) := by
  refine measurable_fst.prodMk ((Measurable.of_eval fun a => ?_).prodMk
    (Measurable.of_eval fun h => ?_))
  · exact (measurable_observationLeafSpin G.tree (G.labels a)).comp measurable_snd
  · exact (measurable_fieldAlong R G.level G.tree (G.labels (path h)) (mark h)).comp
      (measurable_const.prodMk measurable_snd)

theorem observedTreeLaw_appendTerminal {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (v : FiniteCascadeRecordVertex G.tree) (hK : Marked.RecordKernelsOn R G.level)
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    (observedTreeLaw R (Marked.appendTerminal G v) (Fin.castSucc ∘ path) mark).map
      (fun y : ObservedTreeSample m (k+1) l => (y.1, y.2.1 ∘ Fin.castSucc, y.2.2)) =
        observedTreeLaw R G path mark := by
  let J := Marked.appendTerminal G v
  let forget := fun y : ObservedTreeSample m (k+1) l => (y.1, y.2.1 ∘ Fin.castSucc, y.2.2)
  have hforget : Measurable forget :=
    measurable_fst.prodMk
      ((Measurable.of_eval (fun a => (measurable_pi_apply a.castSucc).comp
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
  change ((rawLaw R J.level J.tree).map (nativeObservation R J (Fin.castSucc ∘ path) mark)).map forget =
    (rawLaw R G.level G.tree).map (nativeObservation R G path mark)
  rw [Measure.map_map hforget (measurable_nativeObservation R J _ mark),
    ← Marked.projectOld_rawLaw R G.level hK v,
    Measure.map_map (measurable_nativeObservation R G path mark)
      (measurable_id.prodMap (Marked.measurable_projectOld v))]
  congr 1
  funext y
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext a
    change spinAt (J.labels a.castSucc) y.2 = spinAt (G.labels a) (Marked.projectOld v y.2)
    exact (Marked.appendTerminal_read G v a y.2).1
  · funext h
    change fieldAlong R G.level (finiteCascadeVertexGraft v) (J.labels (path h).castSucc)
      0 y.2 (mark h) = fieldAlong R G.level G.tree (G.labels (path h)) 0 (Marked.projectOld v y.2) (mark h)
    rw [Marked.appendTerminal_old]
    exact fieldAlong_projectOld R G.level v _ 0 y.2 (mark h)

theorem observedTreeLaw_appendOriginalAt {m k l : ℕ} (R : CascadeRow m) (H : HistoryTree k)
    (i : Fin (H.vertices+1)) (hK : Marked.RecordKernelsOn R H.original.level)
    (path : Fin l → Fin k) (mark : Fin l → Level) :
    (observedTreeLaw R (H.appendOriginalAt i) (Fin.castSucc ∘ path) mark).map
      (fun y : ObservedTreeSample m (k+1) l => (y.1, y.2.1 ∘ Fin.castSucc, y.2.2)) =
        observedTreeLaw R H.original path mark :=
  observedTreeLaw_appendTerminal R H.original (H.nativeCursor i) hK path mark

end SKUpper
