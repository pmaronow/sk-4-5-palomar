module
public import SKUpper.Marked.NativeAppend

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def projectOld {E S : Type} {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T) :
    Records E S (finiteCascadeVertexGraft v) → Records E S T :=
  fun r => (finiteCascadeGraftRecordExtract v r).1

theorem measurable_projectOld {E S : Type} [MeasurableSpace E] [MeasurableSpace S]
    {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T) :
    Measurable (projectOld (E := E) (S := S) v) :=
  (measurable_finiteCascadeGraftRecordExtract v).fst

private theorem measurable_tag {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (F : A → Measure B) (hm : Measurable F) (hp : ∀ a, IsProbabilityMeasure (F a)) :
    Measurable (fun a => (F a).map (Prod.mk a)) := by
  let K : Kernel A B := ⟨F, hm⟩
  let : IsMarkovKernel K := ⟨hp⟩
  convert! (Kernel.id ×ₖ K).measurable using 1
  funext a
  ext s hs
  exact (Measure.map_apply measurable_prodMk_left hs).trans (Kernel.id_prod_apply' K a hs).symm

private theorem map_tagged_bind {A B E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] (μ : Measure A) (F : A → Measure B) (G : A → Measure E)
    (hF : Measurable F) (hG : Measurable G) (pF : ∀ a, IsProbabilityMeasure (F a))
    (pG : ∀ a, IsProbabilityMeasure (G a)) (f : B → E) (hf : Measurable f)
    (eq : ∀ a, (F a).map f = G a) :
    (μ.bind (fun a => (F a).map (Prod.mk a))).map (Prod.map id f) =
      μ.bind (fun a => (G a).map (Prod.mk a)) := by
  ext s hs
  have hh : Measurable (Prod.map (id : A → A) f) := measurable_id.prodMap hf
  rw [Measure.map_apply hh hs,
    Measure.bind_apply (hh hs) (measurable_tag F hF pF).aemeasurable,
    Measure.bind_apply hs (measurable_tag G hG pG).aemeasurable]
  apply lintegral_congr
  intro a
  rw [Measure.map_apply measurable_prodMk_left (hh hs), Measure.map_apply measurable_prodMk_left hs,
    ← eq a, Measure.map_apply hf (measurable_prodMk_left hs)]
  rfl

variable {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)

def RecordKernelsOn : Prop :=
  ∀ {d : ℕ} (T : FiniteTerminalGenealogy d),
    Measurable (fun z : Couplings m × (Fin m → ℝ) => treeContinuation R z.1 q T z.2) ∧
    ∀ g x, IsProbabilityMeasure (treeContinuation R g q T x)

theorem recordKernelsOn_of_rowKernel (ker : RowKernelStatement) (hR : AdmissibleRow R)
    (hq : q 0 = 1) (hm : Antitone q) : RecordKernelsOn R q := by
  intro d T
  obtain ⟨hmT, hpT⟩ := (ker m R hR).2.2.2.1 d q T
  exact ⟨hmT, hpT hq hm⟩

theorem projectOld_continuation (hK : RecordKernelsOn R q)
    {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T)
    (g : Couplings m) (x : Fin m → ℝ) :
    (treeContinuation R g q (finiteCascadeVertexGraft v) x).map (projectOld v) =
      treeContinuation R g q T x := by
  induction v generalizing x with
  | @root j T =>
    let := (hK (finiteCascadeLinearTerminalTree j)).2 g x
    change ((treeContinuation R g q T x).prod
      (treeContinuation R g q (finiteCascadeLinearTerminalTree j) x)).map Prod.fst = _
    simp
  | @child d T v ih =>
    let a := q (d+1)
    let b := q d
    let step := fun w : VectorBrownianSample m => edgeField R a x w b
    have hs : Measurable step := by
      apply Measurable.of_eval
      intro i
      exact measurable_const.add ((Paper.measurable_canonicalBrownian _).comp (measurable_pi_apply i))
    exact map_tagged_bind (freshEdge R g a b x)
      (fun w => treeContinuation R g q (finiteCascadeVertexGraft v) (step w))
      (fun w => treeContinuation R g q T (step w))
      ((hK _).1.comp (measurable_const.prodMk hs)) ((hK _).1.comp (measurable_const.prodMk hs))
      (fun _ => (hK _).2 _ _) (fun _ => (hK _).2 _ _) _ (measurable_projectOld v) (fun w => ih _)
  | @left d T U v ih =>
    let := (hK (finiteCascadeVertexGraft v)).2 g x
    let := (hK U).2 g x
    change ((treeContinuation R g q (finiteCascadeVertexGraft v) x).prod
      (treeContinuation R g q U x)).map (Prod.map (projectOld v) id) = _
    rw [← Measure.map_prod_map _ _ (measurable_projectOld v) measurable_id, ih, Measure.map_id]
    rfl
  | @right d T U v ih =>
    let := (hK T).2 g x
    let := (hK (finiteCascadeVertexGraft v)).2 g x
    change ((treeContinuation R g q T x).prod
      (treeContinuation R g q (finiteCascadeVertexGraft v) x)).map (Prod.map id (projectOld v)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_projectOld v), ih, Measure.map_id]
    rfl

theorem projectOld_rawLaw (hK : RecordKernelsOn R q)
    {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T) :
    (rawLaw R q (finiteCascadeVertexGraft v)).map (Prod.map id (projectOld v)) = rawLaw R q T :=
  map_tagged_bind (rowRoot R) _ _
    ((hK _).1.comp (measurable_id.prodMk measurable_const))
    ((hK _).1.comp (measurable_id.prodMk measurable_const))
    (fun _ => (hK _).2 _ _) (fun _ => (hK _).2 _ _)
    _ (measurable_projectOld v) (fun g => projectOld_continuation R q hK v g 0)

theorem projectTwice_rawLaw (hK : RecordKernelsOn R q)
    {d : ℕ} {T : FiniteTerminalGenealogy d} (v : FiniteCascadeRecordVertex T)
    (w : FiniteCascadeRecordVertex (finiteCascadeVertexGraft v)) :
    (rawLaw R q (finiteCascadeVertexGraft w)).map
      (Prod.map id (projectOld v) ∘ Prod.map id (projectOld w)) = rawLaw R q T := by
  rw [← Measure.map_map (measurable_id.prodMap (measurable_projectOld v))
    (measurable_id.prodMap (measurable_projectOld w)), projectOld_rawLaw R q hK w,
    projectOld_rawLaw R q hK v]

end SKUpper.Marked
