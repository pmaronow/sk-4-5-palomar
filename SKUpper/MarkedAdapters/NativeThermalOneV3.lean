module
public import SKUpper.MarkedAdapters.NativeTerminalForkV3
public import SKUpper.MarkedAdapters.NativeThermalPrefixV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Classical

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

theorem rowRecordKernel_advance_at_tieV3 {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i)) (U : FiniteTerminalGenealogy d)
    (h : q (d+1) = q d) (z : RowEntrance m) :
    rowRecordKernel R q edge (.advance U) z = (edge d z).prod (rowRecordKernel R q edge U z) := by
  let := he d
  let := rowRecordKernel_markov R q edge he U
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_rowRecordKernel_advance R q edge he U z f hf,
    lintegral_prod _ hf.aemeasurable]
  simp only [h, advanceRowEntrance_self]

private theorem map_const_and_read {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsProbabilityMeasure μ] (b : B) (g : A → C)
    (hg : Measurable g) :
    μ.map (fun y => (b,g y)) = (μ.map (fun _ => b)).prod (μ.map g) := by
  have hPair : Measurable (Prod.mk b : C → B × C) := measurable_const.prodMk measurable_id
  rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod, Measure.map_map hPair hg]
  rfl

private theorem map_keep_first {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] (μ : Measure A) [SFinite μ]
    (ν : Measure B) [SFinite ν] (κ : Measure E) [SFinite κ]
    (f : B → C) (g : B → E) (hf : Measurable f) (hg : Measurable g)
    (h : ν.map (fun y => (f y,g y)) = (ν.map f).prod κ) :
    (μ.prod ν).map (fun y => ((y.1,f y.2),g y.2)) = (μ.prod (ν.map f)).prod κ := by
  let e : A × (C × E) ≃ᵐ (A × C) × E := MeasurableEquiv.prodAssoc.symm
  have hj := (MeasurableEquiv.prodAssoc : (A × C) × E ≃ᵐ A × C × E).measurable
  have hAssoc : (μ.prod ((ν.map f).prod κ)).map e = (μ.prod (ν.map f)).prod κ := by
    rw [← Measure.prodAssoc_prod, Measure.map_map e.measurable hj]
    simp [e]
  calc
    _ = ((μ.prod ν).map (Prod.map id (fun y => (f y,g y)))).map e := by
      rw [Measure.map_map e.measurable (measurable_id.prodMap (hf.prodMk hg))]
      rfl
    _ = _ := by rw [← Measure.map_prod_map μ ν measurable_id (hf.prodMk hg), Measure.map_id, h, hAssoc]

private theorem map_keep_second {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] (μ : Measure A) [SFinite μ]
    (ν : Measure B) [SFinite ν] (κ : Measure E) [SFinite κ]
    (f : A → C) (g : A → E) (hf : Measurable f) (hg : Measurable g)
    (h : μ.map (fun y => (f y,g y)) = (μ.map f).prod κ) :
    (μ.prod ν).map (fun y => ((f y.1,y.2),g y.1)) = ((μ.map f).prod ν).prod κ := by
  let read : B × A → (B × C) × E := fun y => ((y.1,f y.2),g y.2)
  let reorder : (B × C) × E → (C × B) × E := Prod.map Prod.swap id
  have hRead : Measurable read := (measurable_fst.prodMk (hf.comp measurable_snd)).prodMk (hg.comp measurable_snd)
  have hReorder : Measurable reorder := measurable_swap.prodMap measurable_id
  calc
    _ = (((μ.prod ν).map Prod.swap).map read).map reorder := by
      rw [Measure.map_map hRead measurable_swap, Measure.map_map hReorder (hRead.comp measurable_swap)]
      rfl
    _ = _ := by
      rw [Measure.prod_swap, map_keep_first ν μ κ f g hf hg h]
      change (((ν.prod (μ.map f)).prod κ).map (Prod.map Prod.swap id)) = _
      rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id]

theorem retainedThermalRecordV3_eq_self {m d : ℕ} (q : ℕ → Level) (cut : Level)
    (T : FiniteTerminalGenealogy d) (hide : SpinAddress T → Prop) (no : ∀ a, ¬hide a)
    (z : RowRecords m T) : retainedThermalRecordV3 q cut T hide z = z := by
  induction T with
  | leaf => simp [retainedThermalRecordV3, no ()]
  | fork U V ihU ihV =>
    simp only [retainedThermalRecordV3]
    rw [ihU (hide ∘ Sum.inl) (fun a => no (.inl a)) z.1,
      ihV (hide ∘ Sum.inr) (fun a => no (.inr a)) z.2]
  | @advance d U ih =>
    have he : ¬(q (d+1) = cut ∧ cut < q d ∧ ∃ a, hide a) := fun ⟨_,_,a,ha⟩ => no a ha
    simp only [retainedThermalRecordV3, he, ite_false, ih hide no, Prod.eta]

theorem rowRecordKernel_map_retainedSpinAtCutV3 {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ i, IsMarkovKernel (edge i))
    (ha : ∀ i z, edge i z = freshEdge R z.1 (q (i+1)) (q i) z.2)
    (T : FiniteTerminalGenealogy d) (a : SpinAddress T) (z : RowEntrance m) :
    let leave := retainedThermalRecordV3 (m := m) q (q d) T (fun b => b = a)
    let μ := rowRecordKernel R q edge T z
    μ.map (fun y => (leave y,spinAt a y)) = (μ.map leave).prod (rowTerminalFromV3 R (q d) z) := by
  have terminalLaw (i : ℕ) (V : FiniteTerminalGenealogy i) (b : SpinAddress V) :
      (rowRecordKernel R q edge V z).map (spinAt b) = rowTerminalFromV3 R (q i) z := by
    rw [← Kernel.map_apply _ (measurable_observationLeafSpin V b),
      rowRecordKernel_map_spinAtV3 R hR q h0 hq edge he ha]
  have mass (i : ℕ) (V : FiniteTerminalGenealogy i) :
      IsProbabilityMeasure (rowRecordKernel R q edge V z) :=
    (rowRecordKernel_markov R q edge he V).isProbabilityMeasure z
  induction T with
  | leaf =>
    dsimp only
    let := mass 0 .leaf
    rw [← terminalLaw 0 .leaf a]
    cases a
    simp only [retainedThermalRecordV3, ite_true]
    exact map_const_and_read _ _ _ (measurable_observationLeafSpin .leaf ())
  | @fork d U V ihU ihV =>
    dsimp only
    let := mass d U
    let := mass d V
    let := rowRecordKernel_markov R q edge he U
    let := rowRecordKernel_markov R q edge he V
    cases a with
    | inl a =>
      let f := retainedThermalRecordV3 (m := m) q (q d) U (fun b => b = a)
      have hKeep : retainedThermalRecordV3 (m := m) q (q d) (.fork U V) (fun b => b = .inl a) =
          Prod.map f id := by
        funext y
        simp [retainedThermalRecordV3, f, Function.comp_def, retainedThermalRecordV3_eq_self, Prod.map]
      have hf := measurable_retainedThermalRecordV3 (m := m) q (q d) U (fun b => b = a)
      rw [hKeep, rowRecordKernel, Kernel.prod_apply, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
      exact map_keep_second _ _ _ f (spinAt a) hf (measurable_observationLeafSpin U a) (ihU a)
    | inr a =>
      let f := retainedThermalRecordV3 (m := m) q (q d) V (fun b => b = a)
      have hKeep : retainedThermalRecordV3 (m := m) q (q d) (.fork U V) (fun b => b = .inr a) =
          Prod.map id f := by
        funext y
        simp [retainedThermalRecordV3, f, Function.comp_def, retainedThermalRecordV3_eq_self, Prod.map]
      have hf := measurable_retainedThermalRecordV3 (m := m) q (q d) V (fun b => b = a)
      rw [hKeep, rowRecordKernel, Kernel.prod_apply, ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
      exact map_keep_first _ _ _ f (spinAt a) hf (measurable_observationLeafSpin V a) (ihV a)
  | @advance d U ih =>
    dsimp only
    obtain ht | ht := (hq (Nat.le_succ d)).lt_or_eq
    · let := mass (d+1) (.advance U)
      have hKeep : retainedThermalRecordV3 (m := m) q (q (d+1)) (.advance U) (fun b => b = a) =
          fun _ => blankThermalRowRecordV3 (.advance U) := by
        funext y
        simp [retainedThermalRecordV3, ht]
      rw [hKeep, ← terminalLaw _ (.advance U) a]
      exact map_const_and_read _ _ _ (measurable_observationLeafSpin (.advance U) a)
    · let := he d
      let := mass d U
      let f := retainedThermalRecordV3 (m := m) q (q d) U (fun b => b = a)
      have hKeep : retainedThermalRecordV3 (m := m) q (q (d+1)) (.advance U) (fun b => b = a) =
          Prod.map id f := by
        funext y
        simp [retainedThermalRecordV3, f, ht, Prod.map]
      have hf := measurable_retainedThermalRecordV3 (m := m) q (q d) U (fun b => b = a)
      rw [hKeep, rowRecordKernel_advance_at_tieV3 R q edge he U ht, ht,
        ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]
      exact map_keep_first _ _ _ f (spinAt a) hf (measurable_observationLeafSpin U a) (ih a)

end SKUpper.Marked
