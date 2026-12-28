module
public import SKUpper.Marked.Potential
public import SKUpper.Definitions.Restarts

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SKUpper.Marked

open QuantitativePaper

theorem pruning_of_rowKernel (h : RowKernelStatement) : PruningStatement := by
  intro m j R q S T hR hOne hq g x
  let _ : IsProbabilityMeasure (treeContinuation R g q S x) :=
    ((h m R hR).2.2.2.1 j q S).2 hOne hq g x
  let _ : IsProbabilityMeasure (treeContinuation R g q T x) :=
    ((h m R hR).2.2.2.1 j q T).2 hOne hq g x
  dsimp only
  simp only [treeContinuation, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul,
    and_self]

private def endpointField {m : ℕ} (R : CascadeRow m)
    (z : RowEdgeParameters m × VectorBrownianSample m) : Fin m → ℝ :=
  edgeField R z.1.2.1 z.1.2.2.2 z.2 z.1.2.2.1

private theorem measurable_endpointField {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) : Measurable (endpointField R) :=
  (measurable_edgeField R hc).comp ((measurable_fst.snd.fst).prodMk
    (measurable_fst.snd.snd.snd.prodMk (measurable_snd.prodMk measurable_fst.snd.snd.fst)))

theorem measurable_edgeEndpoint {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : RowEdgeParameters m => edgeEndpoint R z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let η := rowStieltjesKernel R
  let κ := (Kernel.id ×ₖ η).map (endpointField R)
  have hκ : Measurable (fun z => κ z) := κ.measurable
  have h (z : RowEdgeParameters m) : κ z = edgeEndpoint R z.1 z.2.1 z.2.2.1 z.2.2.2 := by
    have htag : (Kernel.id ×ₖ η) z = (η z).map (Prod.mk z) := by
      ext s hs
      rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
    unfold κ
    rw [Kernel.map_apply _ (measurable_endpointField R hc), htag,
      Measure.map_map (measurable_endpointField R hc) measurable_prodMk_left]
    unfold η
    rw [rowStieltjesKernel_apply R hc (measurable_rowPotential R hc)]
    rfl
  simpa only [h] using hκ

theorem edgeEndpoint_self {m : ℕ} (R : CascadeRow m)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    edgeEndpoint R g a a x = Measure.dirac x := by
  unfold edgeEndpoint
  simp only [edgeField_self, freshEdge_self, Measure.map_const, measure_univ, one_smul]

private theorem restartKernel_of_freshEdge_probability
    (h : ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
      ∀ g a b x, a ≤ b → IsProbabilityMeasure (freshEdge R g a b x)) : RestartKernelStatement := by
  intro m R hR
  have hc (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  refine ⟨measurable_edgeEndpoint R hc, ?_⟩
  intro g a b x hab
  let _ := h m R hR g a b x hab
  exact ⟨(Measure.isProbabilityMeasure_map_iff
    ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)).aemeasurable).2
      inferInstance, edgeEndpoint_self R g a x⟩

theorem restartKernel_of_rowKernel (h : RowKernelStatement) : RestartKernelStatement :=
  restartKernel_of_freshEdge_probability (fun m R hR => (h m R hR).2.2.2.2.1)

theorem restartKernel_of_edgeNormalization (h : FreshEdgeNormalizationStatement) : RestartKernelStatement :=
  restartKernel_of_freshEdge_probability (fun _ _ hR => freshEdge_normalization_closed h hR)

end SKUpper.Marked
