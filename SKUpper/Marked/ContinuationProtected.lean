module
public import SKUpper.Marked.Continuation
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SKUpper

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy FiniteCascadeGenealogy

abbrev RowPrefix (m : ℕ) := Couplings m × VectorBrownianSample m

def rowPrefixKernel {m : ℕ} (edge : Kernel (RowEntrance m) (VectorBrownianSample m)) :
    Kernel (Couplings m) (VectorBrownianSample m) :=
  edge.comap (fun g => (g,0)) (measurable_id.prodMk measurable_const)

instance {m : ℕ} (edge : Kernel (RowEntrance m) (VectorBrownianSample m))
    [IsMarkovKernel edge] : IsMarkovKernel (rowPrefixKernel edge) := by
  unfold rowPrefixKernel
  infer_instance

def rowPrefixEntrance {m : ℕ} (R : CascadeRow m) (a b : Level) (z : RowPrefix m) :
    RowEntrance m :=
  advanceRowEntrance R a b ((z.1,0),z.2)

@[fun_prop] theorem measurable_rowPrefixEntrance {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Measurable (rowPrefixEntrance R a b) :=
  (measurable_advanceRowEntrance R a b).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

theorem rawLaw_advance_eq_compProd {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    (T : FiniteTerminalGenealogy j) :
    (rawLaw R q (.advance T)).map MeasurableEquiv.prodAssoc.symm =
      (rowRoot R ⊗ₘ rowPrefixKernel (edge j)) ⊗ₘ
        (rowRecordKernel R q edge T).comap (rowPrefixEntrance R (q (j+1)) (q j))
          (measurable_rowPrefixEntrance _ _ _) := by
  let := he j
  let := rowRecordKernel_markov R q edge he T
  rw [rawLaw_eq_compProd R q edge he ha, ← Measure.compProd_assoc]
  congr 2
  unfold rowRootRecordKernel
  rw [rowRecordKernel]
  ext g s hs
  rw [Kernel.comap_apply, Kernel.compProd_apply hs, Kernel.compProd_apply hs]
  rfl

def rowEndpointKernel {m : ℕ} (R : CascadeRow m) (a b : Level)
    (edge : Kernel (RowEntrance m) (VectorBrownianSample m)) :
    Kernel (RowEntrance m) (RowEntrance m) :=
  (edge ⊗ₖ Kernel.deterministic (advanceRowEntrance R a b)
    (measurable_advanceRowEntrance R a b)).snd

theorem rowEndpointKernel_self {m : ℕ} (R : CascadeRow m) (a : Level)
    (edge : Kernel (RowEntrance m) (VectorBrownianSample m)) [IsMarkovKernel edge] :
    rowEndpointKernel R a a edge = Kernel.id := by
  ext z s hs
  rw [rowEndpointKernel, Kernel.snd_apply' _ _ hs, Kernel.compProd_apply (measurable_snd hs)]
  simp_rw [Kernel.deterministic_apply, advanceRowEntrance_self]
  simp [Set.preimage_preimage, Kernel.id_apply]

def rowSpinKernel {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m)) (T : FiniteTerminalGenealogy j) :
    Kernel (RowEntrance m) (Samples (Configuration m) T.asGenealogy) :=
  (rowRecordKernel R q edge T).map (spins T)

theorem rowSpinKernel_markov {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d)) (T : FiniteTerminalGenealogy j) :
    IsMarkovKernel (rowSpinKernel R q edge T) := by
  let := rowRecordKernel_markov R q edge he T
  exact Kernel.IsMarkovKernel.map _ (measurable_spins T)

@[simp] theorem rowSpinKernel_leaf {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m)) :
    rowSpinKernel R q edge .leaf = rowGibbsKernel R := by
  rw [rowSpinKernel, rowRecordKernel]
  exact Kernel.map_id _

theorem rowSpinKernel_fork {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d)) (T U : FiniteTerminalGenealogy j) :
    rowSpinKernel R q edge (.fork T U) =
      rowSpinKernel R q edge T ×ₖ rowSpinKernel R q edge U := by
  let := rowRecordKernel_markov R q edge he T
  let := rowRecordKernel_markov R q edge he U
  rw [rowSpinKernel, rowRecordKernel]
  exact (Kernel.map_prod_map (rowRecordKernel R q edge T) (rowRecordKernel R q edge U)
    (measurable_spins T) (measurable_spins U)).symm

theorem rowSpinKernel_advance {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d)) (T : FiniteTerminalGenealogy j) :
    rowSpinKernel R q edge (.advance T) =
      rowSpinKernel R q edge T ∘ₖ rowEndpointKernel R (q (j+1)) (q j) (edge j) := by
  let := he j
  let := rowRecordKernel_markov R q edge he T
  let := rowSpinKernel_markov R q edge he T
  ext z : 1
  apply Measure.ext_of_lintegral
  intro f hf
  rw [rowSpinKernel, rowRecordKernel, Kernel.lintegral_map _ (measurable_spins (.advance T)) _ hf]
  change (∫⁻ u : VectorBrownianSample m × Records (VectorBrownianSample m) (Configuration m) T,
    f (spins T u.2) ∂(edge j ⊗ₖ _) z) = _
  have hfun : Measurable (fun u : VectorBrownianSample m ×
      Records (VectorBrownianSample m) (Configuration m) T => f (spins T u.2)) :=
    hf.comp ((measurable_spins T).comp measurable_snd)
  have hnext : Measurable (fun t => ∫⁻ v, f v ∂rowSpinKernel R q edge T t) :=
    hf.lintegral_kernel
  rw [Kernel.lintegral_compProd _ _ _ hfun, Kernel.lintegral_comp _ _ _ hf,
    rowEndpointKernel, Kernel.lintegral_snd _ _ hnext]
  have hnext' : Measurable (fun t : VectorBrownianSample m × RowEntrance m =>
      ∫⁻ v, f v ∂rowSpinKernel R q edge T t.2) := hnext.comp measurable_snd
  rw [Kernel.lintegral_compProd _ _ _ hnext']
  apply lintegral_congr
  intro w
  rw [Kernel.comap_apply, Kernel.lintegral_deterministic, rowSpinKernel,
    Kernel.lintegral_map _ (measurable_spins T) _ hf]

def rowLeafFrom {m : ℕ} (R : CascadeRow m) (a : Level)
    (edge : Kernel (RowEntrance m) (VectorBrownianSample m)) :
    Kernel (RowEntrance m) (Configuration m) :=
  rowGibbsKernel R ∘ₖ rowEndpointKernel R a 1 edge

abbrev ProtectedSpins (m : ℕ) := (Configuration m × Configuration m) ×
  (Configuration m × Configuration m)

def protectedSpinKernel {m : ℕ} (R : CascadeRow m) (p q : Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m)) :
    Kernel (RowEntrance m) (ProtectedSpins m) :=
  let fromP := rowLeafFrom R p (edge 0)
  let earlyStep := rowEndpointKernel R q p (edge 1)
  let fromQ := fromP ∘ₖ earlyStep
  ((fromP ×ₖ fromP) ∘ₖ earlyStep) ×ₖ (fromQ ×ₖ fromQ)

theorem rawLaw_protected_spins {m : ℕ} (R : CascadeRow m) (p q : Level)
    [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1
      (protectedSchedule p q (d+1)) (protectedSchedule p q d) z.2) :
    (rawLaw R (protectedSchedule p q) protectedTree).map
      (fun z => ((z.1,z.2.1), spins protectedTree z.2)) =
      (rowRoot R ⊗ₘ rowPrefixKernel (edge 2)) ⊗ₘ
        (protectedSpinKernel R p q edge).comap (rowPrefixEntrance R 0 q)
          (measurable_rowPrefixEntrance _ _ _) := by
  let sch := protectedSchedule p q
  let T : FiniteTerminalGenealogy 2 :=
    .fork (.advance (.fork (.advance .leaf) (.advance .leaf)))
      (.fork (.advance (.advance .leaf)) (.advance (.advance .leaf)))
  let := he 2
  let := rowRecordKernel_markov R sch edge he T
  change (rawLaw R sch (.advance T)).map
      (Prod.map id (spins T) ∘ MeasurableEquiv.prodAssoc.symm) = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_spins T))
      (MeasurableEquiv.measurable _), rawLaw_advance_eq_compProd R sch edge he ha,
    ← Measure.compProd_map (measurable_spins T)]
  congr 1
  rw [← Kernel.comap_map_comm _ (measurable_rowPrefixEntrance _ _ _) (measurable_spins T)]
  change (rowSpinKernel R sch edge T).comap _ _ = _
  have hT : rowSpinKernel R sch edge T = protectedSpinKernel R p q edge := by
    dsimp only [T]
    simp only [rowSpinKernel_fork R sch edge he, rowSpinKernel_advance R sch edge he,
      rowSpinKernel_leaf, protectedSpinKernel, rowLeafFrom, sch, protectedSchedule]
  rw [hT]
  rfl

theorem rawLaw_protected_spins_tie {m : ℕ} (R : CascadeRow m) (q : Level)
    [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1
      (protectedSchedule q q (d+1)) (protectedSchedule q q d) z.2) :
    let pair := rowLeafFrom R q (edge 0) ×ₖ rowLeafFrom R q (edge 0)
    (rawLaw R (protectedSchedule q q) protectedTree).map
      (fun z => ((z.1,z.2.1), spins protectedTree z.2)) =
      (rowRoot R ⊗ₘ rowPrefixKernel (edge 2)) ⊗ₘ
        (pair ×ₖ pair).comap (rowPrefixEntrance R 0 q) (measurable_rowPrefixEntrance _ _ _) := by
  let := he 1
  rw [rawLaw_protected_spins R q q edge he ha]
  simp only [protectedSpinKernel, rowEndpointKernel_self, Kernel.comp_id]
  rfl

end SKUpper
