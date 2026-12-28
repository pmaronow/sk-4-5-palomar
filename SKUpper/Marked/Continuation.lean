module
public import SKUpper.Definitions.Receiving
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace SKUpper

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy

abbrev RowEntrance (m : ℕ) := Couplings m × (Fin m → ℝ)

theorem measurable_rowEnergy {m : ℕ} (R : CascadeRow m) (σ : Configuration m) :
    Measurable (fun z : RowEntrance m => rowEnergy R z.1 z.2 σ) := by
  unfold rowEnergy
  fun_prop

def gibbsDensity {m : ℕ} (R : CascadeRow m) (z : RowEntrance m) (σ : Configuration m) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (rowEnergy R z.1 z.2 σ) /
    ∑ τ : Configuration m, Real.exp (rowEnergy R z.1 z.2 τ))

private theorem measurable_gibbsDensity {m : ℕ} (R : CascadeRow m) :
    Measurable (Function.uncurry (gibbsDensity R)) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact ((Real.measurable_exp.comp (measurable_rowEnergy R σ)).div
    (Finset.measurable_sum _ fun τ _ => Real.measurable_exp.comp (measurable_rowEnergy R τ))).ennreal_ofReal

def rowGibbsKernel {m : ℕ} (R : CascadeRow m) : Kernel (RowEntrance m) (Configuration m) :=
  (Kernel.const (RowEntrance m) Measure.count).withDensity (gibbsDensity R)

@[simp] theorem rowGibbsKernel_apply {m : ℕ} (R : CascadeRow m) (z : RowEntrance m) :
    rowGibbsKernel R z = rowGibbs R z.1 z.2 :=
  Kernel.withDensity_apply _ (measurable_gibbsDensity R) z

instance isProbabilityMeasure_rowGibbs {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    IsProbabilityMeasure (rowGibbs R g x) := by
  classical
  constructor
  rw [rowGibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
    tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.sum_div]
  rw [div_self (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    Finset.univ_nonempty)), ENNReal.ofReal_one]

instance {m : ℕ} (R : CascadeRow m) : IsMarkovKernel (rowGibbsKernel R) :=
  ⟨fun z => by rw [rowGibbsKernel_apply]; infer_instance⟩

theorem rowRoot_probability {m : ℕ} (R : CascadeRow m)
    (h : Integrable (fun g => Real.exp (R.s * rowPotential R g 0 0)) (couplingLaw m)) :
    IsProbabilityMeasure (rowRoot R) := by
  change IsProbabilityMeasure ((couplingLaw m).tilted (fun g => R.s * rowPotential R g 0 0))
  exact isProbabilityMeasure_tilted h

theorem rootNormalizer_pos {m : ℕ} (R : CascadeRow m)
    (h : Integrable (fun g => Real.exp (R.s * rowPotential R g 0 0)) (couplingLaw m)) :
    0 < rootNormalizer R :=
  integral_exp_pos h

theorem edgeField_self {m : ℕ} (R : CascadeRow m) (a : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) :
    edgeField R a x w a = x := by
  ext i
  simp [edgeField]

@[simp] theorem freshEdge_self {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) :
    freshEdge R g a a x = vectorBrownianMeasure m := by
  simp [freshEdge]

theorem measurable_edgeField_fixed {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m => edgeField R a z.1 z.2 b) := by
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply i).comp measurable_fst).add
    ((Paper.measurable_canonicalBrownian _).comp ((measurable_pi_apply i).comp measurable_snd))

def advanceRowEntrance {m : ℕ} (R : CascadeRow m) (a b : Level)
    (z : RowEntrance m × VectorBrownianSample m) : RowEntrance m :=
  (z.1.1, edgeField R a z.1.2 z.2 b)

@[fun_prop] theorem measurable_advanceRowEntrance {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Measurable (advanceRowEntrance R a b) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_edgeField_fixed R a b).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

@[simp] theorem advanceRowEntrance_self {m : ℕ} (R : CascadeRow m) (a : Level)
    (z : RowEntrance m × VectorBrownianSample m) :
    advanceRowEntrance R a a z = z.1 := by
  simp [advanceRowEntrance, edgeField_self]

def rowFreshKernel {m : ℕ} (R : CascadeRow m) (a b : Level)
    (h : Measurable (fun z : RowEntrance m => freshEdge R z.1 a b z.2)) :
    Kernel (RowEntrance m) (VectorBrownianSample m) :=
  ⟨_, h⟩

@[simp] theorem rowFreshKernel_apply {m : ℕ} (R : CascadeRow m) (a b : Level) (h)
    (z : RowEntrance m) :
    rowFreshKernel R a b h z = freshEdge R z.1 a b z.2 := rfl

def rowRecordKernel {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    {j : ℕ} (T : FiniteTerminalGenealogy j) :
    Kernel (RowEntrance m) (Records (VectorBrownianSample m) (Configuration m) T) :=
  match T with
  | .leaf => rowGibbsKernel R
  | .fork S U => rowRecordKernel R q edge S ×ₖ rowRecordKernel R q edge U
  | @FiniteTerminalGenealogy.advance d U =>
    edge d ⊗ₖ (rowRecordKernel R q edge U).comap
      (advanceRowEntrance R (q (d+1)) (q d)) (measurable_advanceRowEntrance _ _ _)
termination_by structural T

theorem rowRecordKernel_markov {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d)) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsMarkovKernel (rowRecordKernel R q edge T) := by
  induction T with
  | leaf =>
    rw [rowRecordKernel]
    infer_instance
  | fork S U ihS ihU =>
    let := ihS
    let := ihU
    rw [rowRecordKernel]
    infer_instance
  | @advance d U ih =>
    let := he d
    let := ih
    rw [rowRecordKernel]
    infer_instance

theorem rowRecordKernel_sfinite {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsSFiniteKernel (edge d)) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsSFiniteKernel (rowRecordKernel R q edge T) := by
  induction T with
  | leaf =>
    rw [rowRecordKernel]
    infer_instance
  | fork S U ihS ihU =>
    let := ihS
    let := ihU
    rw [rowRecordKernel]
    infer_instance
  | @advance d U ih =>
    let := he d
    let := ih
    rw [rowRecordKernel]
    infer_instance

private theorem kernel_record_apply {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A B) [IsSFiniteKernel κ] (a : A) :
    (Kernel.id ×ₖ κ) a = (κ a).map (Prod.mk a) := by
  ext s hs
  rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]

theorem measure_compProd_eq_bind_record {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ] :
    μ ⊗ₘ κ = μ.bind (fun a => (κ a).map (Prod.mk a)) := by
  simp_rw [← kernel_record_apply κ]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact lintegral_congr fun a => (Kernel.id_prod_apply' κ a hs).symm

theorem rowRecordKernel_eq_treeContinuation_of_sfinite {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsSFiniteKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (z : RowEntrance m) :
    rowRecordKernel R q edge T z = treeContinuation R z.1 q T z.2 := by
  induction T generalizing z with
  | leaf => rw [rowRecordKernel, treeContinuation, rowGibbsKernel_apply]
  | fork S U ihS ihU =>
    let := rowRecordKernel_sfinite R q edge he S
    let := rowRecordKernel_sfinite R q edge he U
    rw [rowRecordKernel, Kernel.prod_apply, treeContinuation, ihS, ihU]
  | @advance d U ih =>
    let := he d
    let := rowRecordKernel_sfinite R q edge he U
    rw [rowRecordKernel, treeContinuation, Kernel.compProd_apply_eq_compProd_sectR,
      measure_compProd_eq_bind_record, ← ha]
    congr 1
    funext w
    rw [Kernel.sectR_apply, Kernel.comap_apply, ih]
    rfl

theorem rowRecordKernel_eq_treeContinuation {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (z : RowEntrance m) :
    rowRecordKernel R q edge T z = treeContinuation R z.1 q T z.2 :=
  rowRecordKernel_eq_treeContinuation_of_sfinite R q edge
    (fun d => by let := he d; infer_instance) ha T z

def rowRootRecordKernel {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    {j : ℕ} (T : FiniteTerminalGenealogy j) :
    Kernel (Couplings m) (Records (VectorBrownianSample m) (Configuration m) T) :=
  (rowRecordKernel R q edge T).comap (fun g => (g,0))
    (measurable_id.prodMk measurable_const)

theorem rawLaw_eq_compProd {m : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    [SFinite (rowRoot R)]
    (edge : ℕ → Kernel (RowEntrance m) (VectorBrownianSample m))
    (he : ∀ d, IsMarkovKernel (edge d))
    (ha : ∀ d (z : RowEntrance m), edge d z = freshEdge R z.1 (q (d+1)) (q d) z.2)
    {j : ℕ} (T : FiniteTerminalGenealogy j) :
    rawLaw R q T = rowRoot R ⊗ₘ rowRootRecordKernel R q edge T := by
  let := rowRecordKernel_markov R q edge he T
  have : IsMarkovKernel (rowRootRecordKernel R q edge T) :=
    Kernel.IsMarkovKernel.comap _ _
  rw [measure_compProd_eq_bind_record, rawLaw]
  congr 1
  funext g
  rw [rowRootRecordKernel, Kernel.comap_apply, rowRecordKernel_eq_treeContinuation R q edge he ha]

end SKUpper
