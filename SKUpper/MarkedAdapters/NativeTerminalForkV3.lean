module
public import SKUpper.Marked.ContinuationProtected
public import SKUpper.Marked.ContinuationGraft
public import SKUpper.MarkedAdapters.RowLawsV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

def rowFixedEdgeKernelV3 {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Kernel (RowEntrance m) (VectorBrownianSample m) :=
  (rowStieltjesKernel R).comap (fun z => (z.1,a,b,z.2)) (by fun_prop)

private theorem fixedRowEdge_eq {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (z : RowEntrance m) : rowFixedEdgeKernelV3 R a b z = freshEdge R z.1 a b z.2 := by
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  rw [rowFixedEdgeKernelV3, Kernel.comap_apply, rowStieltjesKernel_apply R hclock (measurable_rowPotential R hclock)]

private theorem fixedRowEdge_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (hab : a ≤ b) : IsMarkovKernel (rowFixedEdgeKernelV3 R a b) := by
  refine ⟨fun z => ?_⟩
  rw [fixedRowEdge_eq R hR]
  exact (normalizedRowLawsV3.1 m R hR).2.2.2.2.1 z.1 a b z.2 hab

def rowFieldEndpointV3 {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Kernel (RowEntrance m) (RowEntrance m) :=
  rowEndpointKernel R a b (rowFixedEdgeKernelV3 R a b)

private theorem rowEndpoint_apply_of_fresh {m : ℕ} (R : CascadeRow m) (a b : Level)
    (edge : Kernel (RowEntrance m) (VectorBrownianSample m)) [IsSFiniteKernel edge]
    (hedge : ∀ z, edge z = freshEdge R z.1 a b z.2) (z : RowEntrance m) :
    rowEndpointKernel R a b edge z =
      (edgeEndpoint R z.1 a b z.2).map (fun x => (z.1,x)) := by
  ext s hs
  have hTag : Measurable (fun x : Fin m → ℝ => (z.1,x)) := measurable_const.prodMk measurable_id
  have hField : Measurable (fun w : VectorBrownianSample m => edgeField R a z.2 w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  rw [rowEndpointKernel, Kernel.snd_apply' _ _ hs, Kernel.compProd_apply (measurable_snd hs),
    edgeEndpoint, Measure.map_map hTag hField, Measure.map_apply (hTag.comp hField) hs, hedge]
  rw [← lintegral_indicator_one ((hTag.comp hField) hs)]
  apply lintegral_congr
  intro w
  have hw : Measurable (Prod.mk w : RowEntrance m → VectorBrownianSample m × RowEntrance m) :=
    measurable_const.prodMk measurable_id
  rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (hw (measurable_snd hs))]
  by_cases hwmem : (z.1,edgeField R a z.2 w b) ∈ s <;>
    simp [advanceRowEntrance, Set.indicator, hwmem]

theorem rowFieldEndpointV3_apply {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (hab : a ≤ b) (z : RowEntrance m) :
    rowFieldEndpointV3 R a b z =
      (edgeEndpoint R z.1 a b z.2).map (fun x => (z.1,x)) := by
  unfold rowFieldEndpointV3
  let := fixedRowEdge_markov R hR a b hab
  exact rowEndpoint_apply_of_fresh R a b _ (fixedRowEdge_eq R hR a b) z

theorem rowFieldEndpointV3_comp {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) :
    rowFieldEndpointV3 R b c ∘ₖ rowFieldEndpointV3 R a b = rowFieldEndpointV3 R a c := by
  have hMarkov (p q : Level) (hpq : p ≤ q) : IsMarkovKernel (rowFieldEndpointV3 R p q) := by
    unfold rowFieldEndpointV3 rowEndpointKernel
    let := fixedRowEdge_markov R hR p q hpq
    infer_instance
  let := hMarkov a b hab
  let := hMarkov b c hbc
  ext z : 1
  apply Measure.ext_of_lintegral
  intro f hf
  have hstate : Measurable (fun x : Fin m → ℝ => (z.1,x)) := measurable_const.prodMk measurable_id
  have hnext : Measurable (fun x => ∫⁻ y, f y ∂rowFieldEndpointV3 R b c x) :=
    hf.lintegral_kernel
  rw [Kernel.lintegral_comp _ _ _ hf, rowFieldEndpointV3_apply R hR a b hab,
    lintegral_map hnext hstate, rowFieldEndpointV3_apply R hR a c (hab.trans hbc),
    lintegral_map hf hstate]
  rw [← (rowSemigroupV3 m R hR z.1 a b c z.2 hab hbc).2]
  have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hen : Measurable (edgeEndpoint R z.1 b c) :=
    (measurable_edgeEndpoint R hclock).comp (show Measurable (fun x => (z.1,b,c,x)) by fun_prop)
  change _ = ∫⁻ x, (f ∘ fun y : Fin m → ℝ => (z.1,y)) x ∂
    (edgeEndpoint R z.1 a b z.2).bind (edgeEndpoint R z.1 b c)
  rw [Measure.lintegral_bind hen.aemeasurable (hf.comp hstate).aemeasurable]
  apply lintegral_congr
  intro x
  rw [rowFieldEndpointV3_apply R hR b c hbc, lintegral_map hf hstate]
  rfl

def rowTerminalFromV3 {m : ℕ} (R : CascadeRow m) (a : Level) :
    Kernel (RowEntrance m) (Configuration m) :=
  rowGibbsKernel R ∘ₖ rowFieldEndpointV3 R a 1

theorem rowTerminalFromV3_markov {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (a : Level) :
    IsMarkovKernel (rowTerminalFromV3 R a) := by
  unfold rowTerminalFromV3 rowFieldEndpointV3 rowEndpointKernel
  have ha : a ≤ (1 : Level) := a.property.2
  let := fixedRowEdge_markov R hR a 1 ha
  infer_instance

private theorem rowFieldEndpointV3_self {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) : rowFieldEndpointV3 R a a = Kernel.id := by
  unfold rowFieldEndpointV3
  let := fixedRowEdge_markov R hR a a le_rfl
  exact rowEndpointKernel_self R a _

theorem rowRecordKernel_map_spinAtV3 {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d z, edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    (T : FiniteTerminalGenealogy j) (a : SpinAddress T) :
    (rowRecordKernel R q edge T).map (spinAt a) = rowTerminalFromV3 R (q j) := by
  induction T with
  | leaf =>
    rw [rowRecordKernel, show spinAt a = id from rfl, Kernel.map_id, rowTerminalFromV3,
      h0, rowFieldEndpointV3_self R hR, Kernel.comp_id]
  | @fork j U V ihU ihV =>
    let := rowRecordKernel_markov R q edge he U
    let := rowRecordKernel_markov R q edge he V
    cases a with
    | inl a =>
      rw [rowRecordKernel]
      change (_ ×ₖ _).map (spinAt a ∘ Prod.fst) = _
      rw [Kernel.map_comp_right _ measurable_fst (measurable_observationLeafSpin U a),
        ← Kernel.fst_eq, Kernel.fst_prod, ihU a]
    | inr a =>
      rw [rowRecordKernel]
      change (_ ×ₖ _).map (spinAt a ∘ Prod.snd) = _
      rw [Kernel.map_comp_right _ measurable_snd (measurable_observationLeafSpin V a),
        ← Kernel.snd_eq, Kernel.snd_prod, ihV a]
  | @advance d U ih =>
    let := he d
    let := rowRecordKernel_markov R q edge he U
    have hab : q (d+1) ≤ q d := hq (Nat.le_succ d)
    have htop : q d ≤ 1 := h0 ▸ hq (Nat.zero_le d)
    have hEndpoint : rowEndpointKernel R (q (d+1)) (q d) (edge d) =
        rowFieldEndpointV3 R (q (d+1)) (q d) := by
      ext z : 1
      rw [rowEndpoint_apply_of_fresh _ _ _ _ (ha d), rowFieldEndpointV3_apply R hR _ _ hab]
    have hAdvance : (rowRecordKernel R q edge (.advance U)).map (spinAt a) =
        ((rowRecordKernel R q edge U).map (spinAt a)) ∘ₖ
          rowEndpointKernel R (q (d+1)) (q d) (edge d) := by
      ext z : 1
      apply Measure.ext_of_lintegral
      intro f hf
      have hread := measurable_observationLeafSpin (E := VectorBrownianSample m)
        (S := Configuration m) U a
      have hreadParent := measurable_observationLeafSpin (E := VectorBrownianSample m)
        (S := Configuration m) (.advance U) a
      have hfFuture : Measurable (fun r => ∫⁻ t, f t ∂((rowRecordKernel R q edge U).map (spinAt a)) r) :=
        hf.lintegral_kernel
      have hParent : Measurable (fun r : RowRecords m (.advance U) => f (spinAt a r)) :=
        hf.comp hreadParent
      have hFuturePair : Measurable (fun p : VectorBrownianSample m × RowEntrance m =>
          ∫⁻ t, f t ∂((rowRecordKernel R q edge U).map (spinAt a)) p.2) :=
        hfFuture.comp measurable_snd
      rw [Kernel.lintegral_map _ hreadParent _ hf,
        lintegral_rowRecordKernel_advance R q edge he U z _ hParent,
        Kernel.lintegral_comp _ _ _ hf, rowEndpointKernel, Kernel.lintegral_snd _ _ hfFuture,
        Kernel.lintegral_compProd _ _ _ hFuturePair]
      apply lintegral_congr
      intro w
      rw [Kernel.lintegral_deterministic, Kernel.lintegral_map _ hread _ hf]
      rfl
    rw [hAdvance, ih a, hEndpoint, rowTerminalFromV3, Kernel.comp_assoc,
      rowFieldEndpointV3_comp R hR _ _ _ hab htop]
    rfl

theorem rowRecordKernel_map_oppositeSpinsV3 {m j : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d z, edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    (U V : FiniteTerminalGenealogy j) (a : SpinAddress U) (b : SpinAddress V) :
    (rowRecordKernel R q edge (.fork U V)).map (Prod.map (spinAt a) (spinAt b)) =
      rowTerminalFromV3 R (q j) ×ₖ rowTerminalFromV3 R (q j) := by
  let := rowRecordKernel_markov R q edge he U
  let := rowRecordKernel_markov R q edge he V
  rw [rowRecordKernel, ← Kernel.map_prod_map _ _ (measurable_observationLeafSpin U a)
    (measurable_observationLeafSpin V b), rowRecordKernel_map_spinAtV3 R hR q h0 hq edge he ha,
    rowRecordKernel_map_spinAtV3 R hR q h0 hq edge he ha]

end SKUpper.Marked
