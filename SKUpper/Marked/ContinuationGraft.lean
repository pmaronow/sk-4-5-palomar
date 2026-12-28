module
public import SKUpper.Marked.Continuation
public import FourPapersCommon.FiniteCascadeContinuationGraft
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SKUpper

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy

abbrev RowRecords (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  Records (VectorBrownianSample m) (Configuration m) T

def rowVertexEntrance {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) :
    {j : ℕ} → {T : FiniteTerminalGenealogy j} → FiniteCascadeRecordVertex T →
      RowEntrance m × RowRecords m T → RowEntrance m
  | _, _, .root _ => Prod.fst
  | _, _, @FiniteCascadeRecordVertex.child d T v => fun z =>
    rowVertexEntrance R q v
      (advanceRowEntrance R (q (d+1)) (q d) (z.1,z.2.1),z.2.2)
  | _, _, .left v => fun z => rowVertexEntrance R q v (z.1,z.2.1)
  | _, _, .right v => fun z => rowVertexEntrance R q v (z.1,z.2.2)

@[fun_prop] theorem measurable_rowVertexEntrance {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) :
    Measurable (rowVertexEntrance R q v) := by
  induction v with
  | root T => exact measurable_fst
  | child v ih =>
    exact ih.comp (((measurable_advanceRowEntrance _ _ _).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  | left v ih => exact ih.comp (measurable_fst.prodMk measurable_snd.fst)
  | right v ih => exact ih.comp (measurable_fst.prodMk measurable_snd.snd)

theorem lintegral_rowRecordKernel_advance {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d)) (T : FiniteTerminalGenealogy j) (x : RowEntrance m)
    (F : RowRecords m (.advance T) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r, F r ∂rowRecordKernel R q edge (.advance T) x) =
      ∫⁻ w, ∫⁻ r, F (w,r)
        ∂rowRecordKernel R q edge T (advanceRowEntrance R (q (j+1)) (q j) (x,w))
        ∂edge j x := by
  let := he j
  let := rowRecordKernel_markov R q edge he T
  rw [rowRecordKernel]
  exact Kernel.lintegral_compProd _ _ _ hF

def rowGraftKernel {m j : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (U : (d : ℕ) → FiniteTerminalGenealogy d) (extract : (d : ℕ) → RowRecords m (U d) → A)
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) :
    Kernel (RowEntrance m × RowRecords m T) A :=
  ((rowRecordKernel R q edge (U v.depth)).map (extract v.depth)).comap
    (rowVertexEntrance R q v) (measurable_rowVertexEntrance R q v)

theorem rowGraftKernel_markov {m j : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (U : (d : ℕ) → FiniteTerminalGenealogy d) (extract : (d : ℕ) → RowRecords m (U d) → A)
    (hx : ∀ d, Measurable (extract d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) :
    IsMarkovKernel (rowGraftKernel R q edge U extract v) := by
  let := rowRecordKernel_markov R q edge he (U v.depth)
  let := Kernel.IsMarkovKernel.map (rowRecordKernel R q edge (U v.depth)) (hx v.depth)
  unfold rowGraftKernel
  infer_instance

theorem rowGraftKernel_fork {m j : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (U V : (d : ℕ) → FiniteTerminalGenealogy d)
    (f : (d : ℕ) → RowRecords m (U d) → A) (g : (d : ℕ) → RowRecords m (V d) → B)
    (hf : ∀ d, Measurable (f d)) (hg : ∀ d, Measurable (g d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) :
    rowGraftKernel R q edge (fun d => .fork (U d) (V d)) (fun d => Prod.map (f d) (g d)) v =
      rowGraftKernel R q edge U f v ×ₖ rowGraftKernel R q edge V g v := by
  let := rowRecordKernel_markov R q edge he (U v.depth)
  let := rowRecordKernel_markov R q edge he (V v.depth)
  let := Kernel.IsMarkovKernel.map (rowRecordKernel R q edge (U v.depth)) (hf v.depth)
  let := Kernel.IsMarkovKernel.map (rowRecordKernel R q edge (V v.depth)) (hg v.depth)
  simp only [rowGraftKernel, rowRecordKernel]
  rw [← Kernel.map_prod_map _ _ (hf v.depth) (hg v.depth), ← Kernel.comap_prod]

private theorem measurable_graft_integral {m j : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (U : (d : ℕ) → FiniteTerminalGenealogy d) (f : (d : ℕ) → RowRecords m (U d) → A)
    (hf : ∀ d, Measurable (f d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) (x : RowEntrance m)
    (F : RowRecords m T × A → ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun r => ∫⁻ a, F (r,a) ∂
      (rowRecordKernel R q edge (U v.depth)).map (f v.depth) (rowVertexEntrance R q v (x,r))) := by
  let κ := (rowGraftKernel R q edge U f v).comap (Prod.mk x) measurable_prodMk_left
  let := rowGraftKernel_markov R q edge he U f hf v
  let _ : IsMarkovKernel κ := inferInstance
  exact hF.lintegral_kernel_prod_right' (κ := κ)

set_option maxHeartbeats 1000000 in
theorem lintegral_rowContinuationGraft {m j : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (U : (d : ℕ) → FiniteTerminalGenealogy d) (f : (d : ℕ) → RowRecords m (U d) → A)
    (hf : ∀ d, Measurable (f d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) (x : RowEntrance m)
    (F : RowRecords m T × A → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r, F (finiteCascadeContinuationExtract U f v r)
      ∂rowRecordKernel R q edge (finiteCascadeContinuationGraft U v) x) =
      ∫⁻ r, ∫⁻ a, F (r,a) ∂
        (rowRecordKernel R q edge (U v.depth)).map (f v.depth) (rowVertexEntrance R q v (x,r))
        ∂rowRecordKernel R q edge T x := by
  induction v generalizing x with
  | @root j T =>
    let := rowRecordKernel_markov R q edge he T
    let := rowRecordKernel_markov R q edge he (U j)
    let := Kernel.IsMarkovKernel.map (rowRecordKernel R q edge (U j)) (hf j)
    change (∫⁻ r, F (Prod.map id (f j) r) ∂rowRecordKernel R q edge (.fork T (U j)) x) =
      ∫⁻ r, ∫⁻ a, F (r,a) ∂(rowRecordKernel R q edge (U j)).map (f j) x
        ∂rowRecordKernel R q edge T x
    rw [← Kernel.lintegral_map _ (measurable_id.prodMap (hf j)) _ hF, rowRecordKernel,
      ← Kernel.map_prod_map _ _ measurable_id (hf j), Kernel.map_id,
      Kernel.lintegral_prod _ _ _ hF]
  | @child j T v ih =>
    rw [lintegral_rowRecordKernel_advance R q edge he _ _ _
      (hF.comp (measurable_finiteCascadeContinuationExtract U f hf _))]
    rw [lintegral_rowRecordKernel_advance R q edge he T x _]
    · apply lintegral_congr
      intro w
      simpa only [finiteCascadeContinuationExtract, FiniteCascadeRecordVertex.depth,
        rowVertexEntrance] using
        ih (advanceRowEntrance R (q (j+1)) (q j) (x,w)) (fun z => F ((w,z.1),z.2))
          (hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    · exact measurable_graft_integral R q edge he U f hf (.child v) x F hF
  | @left j T S v ih =>
    let := rowRecordKernel_markov R q edge he T
    let := rowRecordKernel_markov R q edge he S
    let := rowRecordKernel_markov R q edge he (finiteCascadeContinuationGraft U v)
    let := rowRecordKernel_markov R q edge he (U v.depth)
    let := Kernel.IsMarkovKernel.map (rowRecordKernel R q edge (U v.depth)) (hf v.depth)
    simp only [finiteCascadeContinuationGraft, rowRecordKernel, FiniteCascadeRecordVertex.depth]
    change (∫⁻ r, F (((finiteCascadeContinuationExtract U f v r.1).1,r.2),
      (finiteCascadeContinuationExtract U f v r.1).2) ∂(_ ×ₖ _) x) =
      ∫⁻ r, ∫⁻ a, F (r,a) ∂
        (rowRecordKernel R q edge (U v.depth)).map (f v.depth) (rowVertexEntrance R q v (x,r.1))
        ∂(_ ×ₖ _) x
    have hm : Measurable (fun r : RowRecords m (finiteCascadeContinuationGraft U v) × RowRecords m S =>
        F (((finiteCascadeContinuationExtract U f v r.1).1,r.2),
          (finiteCascadeContinuationExtract U f v r.1).2)) := by
      simpa only [Function.comp_def] using hF.comp
        ((((measurable_finiteCascadeContinuationExtract U f hf v).fst.comp measurable_fst).prodMk
          measurable_snd).prodMk
            ((measurable_finiteCascadeContinuationExtract U f hf v).snd.comp measurable_fst))
    rw [Kernel.lintegral_prod _ _ _ hm]
    rw [ih x (fun r => ∫⁻ s, F ((r.1,s),r.2) ∂rowRecordKernel R q edge S x)
      ((hF.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
        measurable_fst.snd)).lintegral_prod_right')]
    rw [Kernel.lintegral_prod _ _ _]
    · apply lintegral_congr
      intro r
      exact MeasureTheory.lintegral_lintegral_swap
        (hF.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
    · exact measurable_graft_integral R q edge he U f hf (.left v) x F hF
  | @right j T S v ih =>
    let := rowRecordKernel_markov R q edge he T
    let := rowRecordKernel_markov R q edge he S
    let := rowRecordKernel_markov R q edge he (finiteCascadeContinuationGraft U v)
    simp only [finiteCascadeContinuationGraft, rowRecordKernel, FiniteCascadeRecordVertex.depth]
    change (∫⁻ r, F ((r.1,(finiteCascadeContinuationExtract U f v r.2).1),
      (finiteCascadeContinuationExtract U f v r.2).2) ∂(_ ×ₖ _) x) =
      ∫⁻ r, ∫⁻ a, F (r,a) ∂
        (rowRecordKernel R q edge (U v.depth)).map (f v.depth) (rowVertexEntrance R q v (x,r.2))
        ∂(_ ×ₖ _) x
    have hm : Measurable (fun r : RowRecords m T × RowRecords m (finiteCascadeContinuationGraft U v) =>
        F ((r.1,(finiteCascadeContinuationExtract U f v r.2).1),
          (finiteCascadeContinuationExtract U f v r.2).2)) := by
      simpa only [Function.comp_def] using hF.comp
        ((measurable_fst.prodMk ((measurable_finiteCascadeContinuationExtract U f hf v).fst.comp
          measurable_snd)).prodMk
            ((measurable_finiteCascadeContinuationExtract U f hf v).snd.comp measurable_snd))
    rw [Kernel.lintegral_prod _ _ _ hm]
    rw [Kernel.lintegral_prod _ _ _]
    · apply lintegral_congr
      intro r
      exact ih x (fun s => F ((r,s.1),s.2))
        (hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    · exact measurable_graft_integral R q edge he U f hf (.right v) x F hF

theorem rowContinuationGraft_kernel {m j : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (U : (d : ℕ) → FiniteTerminalGenealogy d) (f : (d : ℕ) → RowRecords m (U d) → A)
    (hf : ∀ d, Measurable (f d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) :
    (rowRecordKernel R q edge (finiteCascadeContinuationGraft U v)).map
        (finiteCascadeContinuationExtract U f v) =
      rowRecordKernel R q edge T ⊗ₖ rowGraftKernel R q edge U f v := by
  let := rowRecordKernel_markov R q edge he T
  let := rowGraftKernel_markov R q edge he U f hf v
  ext x : 1
  apply Measure.ext_of_lintegral
  intro F hF
  rw [Kernel.lintegral_map _ (measurable_finiteCascadeContinuationExtract U f hf _) _ hF,
    lintegral_rowContinuationGraft R q edge he U f hf v x F hF,
    Kernel.lintegral_compProd _ _ _ hF]
  rfl

theorem rawLaw_graft_eq_compProd {m j : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (q : ℕ → Level) [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    (U : (d : ℕ) → FiniteTerminalGenealogy d) (f : (d : ℕ) → RowRecords m (U d) → A)
    (hf : ∀ d, Measurable (f d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) :
    (rawLaw R q (finiteCascadeContinuationGraft U v)).map
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (finiteCascadeContinuationExtract U f v)) =
      rawLaw R q T ⊗ₘ
        (rowGraftKernel R q edge U f v).comap
          (fun (z : Couplings m × RowRecords m T) => ((z.1,0),z.2))
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) := by
  let := rowRecordKernel_markov R q edge he T
  let := rowRecordKernel_markov R q edge he (finiteCascadeContinuationGraft U v)
  let := rowGraftKernel_markov R q edge he U f hf v
  have hK :
      (rowRootRecordKernel R q edge (finiteCascadeContinuationGraft U v)).map
        (finiteCascadeContinuationExtract U f v) =
      rowRootRecordKernel R q edge T ⊗ₖ
        (rowGraftKernel R q edge U f v).comap
          (fun (z : Couplings m × RowRecords m T) => ((z.1,0),z.2))
          ((measurable_fst.prodMk measurable_const).prodMk measurable_snd) := by
    rw [rowRootRecordKernel, ← Kernel.comap_map_comm _ _
      (measurable_finiteCascadeContinuationExtract U f hf _),
      rowContinuationGraft_kernel R q edge he U f hf v, rowRootRecordKernel]
    ext g s hs
    rw [Kernel.comap_apply, Kernel.compProd_apply hs, Kernel.compProd_apply hs]
    rfl
  let _ : IsMarkovKernel (rowRootRecordKernel R q edge (finiteCascadeContinuationGraft U v)) := by
    unfold rowRootRecordKernel
    infer_instance
  have hm := measurable_finiteCascadeContinuationExtract U f hf v
  rw [← Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap hm),
    rawLaw_eq_compProd R q edge he ha, ← Measure.compProd_map hm, hK,
    Measure.compProd_assoc, rawLaw_eq_compProd R q edge he ha]

theorem rawLaw_forkGraft_eq_compProd {m j : ℕ} {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (R : CascadeRow m) (q : ℕ → Level) [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    (U V : (d : ℕ) → FiniteTerminalGenealogy d)
    (f : (d : ℕ) → RowRecords m (U d) → A) (g : (d : ℕ) → RowRecords m (V d) → B)
    (hf : ∀ d, Measurable (f d)) (hg : ∀ d, Measurable (g d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T) :
    let lift := fun (z : Couplings m × RowRecords m T) => ((z.1, (0 : Fin m → ℝ)),z.2)
    let mlift := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    let UV := fun d => FiniteTerminalGenealogy.fork (U d) (V d)
    let obs := fun d => Prod.map (f d) (g d)
    (rawLaw R q (finiteCascadeContinuationGraft UV v)).map
      (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id (finiteCascadeContinuationExtract UV obs v)) =
      rawLaw R q T ⊗ₘ ((rowGraftKernel R q edge U f v).comap lift mlift ×ₖ
        (rowGraftKernel R q edge V g v).comap lift mlift) := by
  let := rowGraftKernel_markov R q edge he U f hf v
  let := rowGraftKernel_markov R q edge he V g hg v
  dsimp only
  rw [rawLaw_graft_eq_compProd R q edge he ha _ _ (fun d => (hf d).prodMap (hg d)),
    rowGraftKernel_fork R q edge he U V f g hf hg, Kernel.comap_prod]

theorem rawLaw_graft_integral {m j : ℕ} {A : Type} [MeasurableSpace A]
    (R : CascadeRow m) (q : ℕ → Level) [IsProbabilityMeasure (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    (U : (d : ℕ) → FiniteTerminalGenealogy d) (f : (d : ℕ) → RowRecords m (U d) → A)
    (hf : ∀ d, Measurable (f d))
    {T : FiniteTerminalGenealogy j} (v : FiniteCascadeRecordVertex T)
    (F : (Couplings m × RowRecords m T) × A → ℝ) (hF : Measurable F) :
    let projection := MeasurableEquiv.prodAssoc.symm ∘
      Prod.map id (finiteCascadeContinuationExtract U f v)
    let κ := (rowGraftKernel R q edge U f v).comap
      (fun (z : Couplings m × RowRecords m T) => ((z.1,0),z.2))
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    Integrable F (rawLaw R q T ⊗ₘ κ) →
      (∫ z, F (projection z) ∂rawLaw R q (finiteCascadeContinuationGraft U v)) =
        ∫ x, ∫ a, F (x,a) ∂κ x ∂rawLaw R q T := by
  dsimp only
  intro hI
  let := rowRecordKernel_markov R q edge he T
  let := rowGraftKernel_markov R q edge he U f hf v
  let _ : IsProbabilityMeasure (rawLaw R q T) := by
    rw [rawLaw_eq_compProd R q edge he ha]
    have _ : IsMarkovKernel (rowRootRecordKernel R q edge T) := by
      unfold rowRootRecordKernel
      infer_instance
    infer_instance
  have hm : Measurable (MeasurableEquiv.prodAssoc.symm ∘
      Prod.map (id : Couplings m → Couplings m) (finiteCascadeContinuationExtract U f v)) :=
    (MeasurableEquiv.measurable _).comp
      (measurable_id.prodMap (measurable_finiteCascadeContinuationExtract U f hf v))
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable,
    rawLaw_graft_eq_compProd R q edge he ha U f hf v, Measure.integral_compProd hI]

end SKUpper
