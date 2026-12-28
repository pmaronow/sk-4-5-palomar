module
public import SKUpper.Marked.DyadicRowLimit
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.ColumnRetimedHeatInputsV3
public import SKUpper.Assemblies.III.ColumnHeatRecordV3
public import SKUpper.Assemblies.III.ColumnMovingHeatV3
public import SKUpper.Marked.ActualRow
public import SKUpper.MarkedAdapters.RowLawsV3
import SKUpper.Marked.Clocks

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open QuantitativeFollowup SKUpper.Marked FiniteTerminalGenealogy
open scoped BigOperators Topology ENNReal NNReal Classical

namespace SKUpper.W.K_III_5_retimed_moment_baseline_V3_3abeb63fbfdb

open SKUpper.ColumnHeat

section Product

private def splitSite {n : ℕ} (p : Fin (n+1)) (S : Type) [MeasurableSpace S] :
    (Fin (n+1) → S) ≃ᵐ (Fin 1 → S) × (Fin n → S) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => S) p).trans
    ((MeasurableEquiv.piUnique (fun _ : Fin 1 => S)).symm.prodCongr (MeasurableEquiv.refl _))

private theorem split_wiener {n : ℕ} (p : Fin (n+1)) :
    MeasurePreserving (splitSite p Paper.BrownianSample) (vectorBrownianMeasure (n+1))
      ((vectorBrownianMeasure 1).prod (vectorBrownianMeasure n)) := by
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Paper.canonicalBrownianMeasure) p
  have h₂ := measurePreserving_piUnique (fun _ : Fin 1 => Paper.canonicalBrownianMeasure)
  exact (h₂.symm (MeasurableEquiv.piUnique _)).prod (MeasurePreserving.id _) |>.comp h₁

private def liftEdge {n : ℕ} (p : Fin (n+1)) (e : Edge n) : Edge (n+1) :=
  ⟨(p.succAbove e.1.1, p.succAbove e.1.2), Fin.strictMono_succAbove p e.2⟩

private def restRow {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) : CascadeRow n :=
  ⟨R.μ, R.s, R.bondVar ∘ liftEdge p, R.bondShift ∘ liftEdge p, R.clock ∘ p.succAbove⟩

private def scalarRow {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) : CascadeRow 1 :=
  ⟨R.μ, R.s, 0, 0, fun _ => R.clock p⟩

private theorem restRow_admissible {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) : AdmissibleRow (restRow p R) :=
  ⟨hR.1, hR.2.1, fun e => hR.2.2.1 (liftEdge p e), fun i => hR.2.2.2 (p.succAbove i)⟩

private theorem scalarRow_admissible {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) : AdmissibleRow (scalarRow p R) :=
  ⟨hR.1, hR.2.1, fun _ => le_rfl, fun _ => hR.2.2.2 p⟩

private theorem split_edgeField {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) (a b : Level)
    (x : Fin (n+1) → ℝ) (w : VectorBrownianSample (n+1)) :
    splitSite p ℝ (edgeField R a x w b) =
      (edgeField (scalarRow p R) a (splitSite p ℝ x).1 (splitSite p _ w).1 b,
        edgeField (restRow p R) a (splitSite p ℝ x).2 (splitSite p _ w).2 b) := rfl

private def Isolated {n : ℕ} (p : Fin (n+1)) (R : CascadeRow (n+1)) : Prop :=
  ∀ e, (e.1.1 = p ∨ e.1.2 = p) → R.bondVar e = 0 ∧ R.bondShift e = 0

private theorem split_energy {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (h : Isolated p R) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ)
    (σ : Configuration (n+1)) :
    rowEnergy R g x σ =
      rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 (splitSite p _ σ).1 +
      rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 (splitSite p _ σ).2 := by
  classical
  let f (e : Edge (n+1)) := (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
    Paper.spinSign (σ e.1.1) * Paper.spinSign (σ e.1.2)
  have hs : ∑ e : Edge n, f (liftEdge p e) = ∑ e : Edge (n+1), f e := by
    let emb : Edge n ↪ Edge (n+1) := ⟨liftEdge p, fun e d he => by
      apply Subtype.ext
      exact Prod.ext (p.succAbove_right_injective (congrArg (fun b : Edge (n+1) => b.1.1) he))
        (p.succAbove_right_injective (congrArg (fun b : Edge (n+1) => b.1.2) he))⟩
    change (∑ e : Edge n, f (emb e)) = _
    rw [← Finset.sum_map (f := f) (e := emb)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    have hin : e.1.1 = p ∨ e.1.2 = p := by
      by_contra! hn
      obtain ⟨i, hi⟩ : e.1.1 ∈ Set.range p.succAbove := by simpa using hn.1
      obtain ⟨j, hj⟩ : e.1.2 ∈ Set.range p.succAbove := by simpa using hn.2
      have hij : i < j := (Fin.strictMono_succAbove p).lt_iff_lt.mp (by rw [hi, hj]; exact e.2)
      apply he
      exact Finset.mem_map.mpr ⟨⟨(i,j), hij⟩, Finset.mem_univ _, Subtype.ext (Prod.ext hi hj)⟩
    obtain ⟨hv, hd⟩ := h e hin
    simp [f, hv, hd]
  have he : IsEmpty (Edge 1) := ⟨fun e => by have ht := e.2; omega⟩
  unfold rowEnergy
  rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  change (x p * Paper.spinSign (σ p) + _) + (∑ e, f e) =
    x p * Paper.spinSign (σ p) + (_ + ∑ e, f (liftEdge p e))
  rw [hs, add_assoc]
  rfl

private theorem split_partition {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (h : Isolated p R) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) :
    (∑ σ : Configuration (n+1), Real.exp (rowEnergy R g x σ)) =
      (∑ σ : Configuration 1, Real.exp (rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 σ)) *
      (∑ σ : Configuration n,
        Real.exp (rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 σ)) := by
  classical
  let e := splitSite p Bool
  let f (u : Configuration 1) := Real.exp (rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 u)
  let F (v : Configuration n) :=
    Real.exp (rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 v)
  calc
    _ = ∑ z : Configuration 1 × Configuration n, Real.exp (rowEnergy R g x (e.symm z)) :=
      (e.toEquiv.symm.sum_comp _).symm
    _ = ∑ z : Configuration 1 × Configuration n, f z.1 * F z.2 := by
      apply Finset.sum_congr rfl
      intro z _
      have hs := split_energy p h g x (e.symm z)
      change _ = rowEnergy (scalarRow p R) 0 (splitSite p ℝ x).1 (e (e.symm z)).1 +
        rowEnergy (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2 (e (e.symm z)).2 at hs
      rw [hs, e.apply_symm_apply, Real.exp_add]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]

private theorem split_grid {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (g : Couplings (n+1))
    (q : ℕ → Level) (hq : Antitone q) (hq0 : q 0 = 1) (j : ℕ) (x : Fin (n+1) → ℝ) :
    markedGridPotential R g q j x =
      markedGridPotential (scalarRow p R) 0 q j (splitSite p ℝ x).1 +
      markedGridPotential (restRow p R) (g ∘ liftEdge p) q j (splitSite p ℝ x).2 := by
  induction j generalizing x with
  | zero =>
    simp only [markedGridPotential]
    rw [split_partition p h,
      Real.log_mul (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'
        (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne']
  | succ j ih =>
    let a := q (j+1)
    let b := q j
    let c := Paper.parisiCDF R.μ a
    let x₁ := (splitSite p ℝ x).1
    let x₂ := (splitSite p ℝ x).2
    let f := fun w => Real.exp (c * markedGridPotential (scalarRow p R) 0 q j
      (edgeField (scalarRow p R) a x₁ w b))
    let F := fun w => Real.exp (c * markedGridPotential (restRow p R) (g ∘ liftEdge p) q j
      (edgeField (restRow p R) a x₂ w b))
    have hc : 0 < c := hR.1.1.trans_le (scalarFloor_cdf_lower hR.2.1 a.property.1)
    have hf : Integrable f (vectorBrownianMeasure 1) := markedGridExponentialIntegrability 1 (scalarRow p R) (scalarRow_admissible p hR)
      0 q hq hq0 j x₁
    have hF : Integrable F (vectorBrownianMeasure n) := markedGridExponentialIntegrability n (restRow p R) (restRow_admissible p hR)
      (g ∘ liftEdge p) q hq hq0 j x₂
    have hh : (∫ w, Real.exp (c * markedGridPotential R g q j (edgeField R a x w b))
        ∂vectorBrownianMeasure (n+1)) =
          (∫ w, f w ∂vectorBrownianMeasure 1) * (∫ w, F w ∂vectorBrownianMeasure n) := by
      simp_rw [ih, split_edgeField, mul_add, Real.exp_add]
      calc
        _ = ∫ z : VectorBrownianSample 1 × VectorBrownianSample n, f z.1 * F z.2
            ∂(vectorBrownianMeasure 1).prod (vectorBrownianMeasure n) :=
          (split_wiener p).integral_comp (splitSite p _).measurableEmbedding _
        _ = _ := integral_prod_mul f F
    simp only [markedGridPotential]
    change (if c = 0 then _ else _) = (if c = 0 then _ else _) + (if c = 0 then _ else _)
    simp only [ite_eq_right hc.ne']
    change Real.log _ / c = Real.log (∫ w, f w ∂vectorBrownianMeasure 1) / c +
      Real.log (∫ w, F w ∂vectorBrownianMeasure n) / c
    rw [hh, Real.log_mul (integral_exp_pos hf).ne' (integral_exp_pos hF).ne', add_div]

private theorem rowGridLevel_antitone (a : Level) (k : ℕ) : Antitone (rowGridLevel a k) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem rowGridLevel_zero (a : Level) (k : ℕ) : rowGridLevel a k 0 = 1 := by
  simp [rowGridLevel]

private theorem split_potential {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (g : Couplings (n+1)) (a : Level)
    (x : Fin (n+1) → ℝ) :
    rowPotential R g a x =
      rowPotential (scalarRow p R) 0 a (splitSite p ℝ x).1 +
      rowPotential (restRow p R) (g ∘ liftEdge p) a (splitSite p ℝ x).2 := by
  have lim {m : ℕ} (S : CascadeRow m) (hS : AdmissibleRow S) (g) (a) (x) :=
    dyadicPotentialLimit retainedDyadicPotentialLocalUniform S hS g a x
  refine tendsto_nhds_unique (lim R hR g a x) (((lim (scalarRow p R)
    (scalarRow_admissible p hR) 0 a (splitSite p ℝ x).1).add
    (lim (restRow p R) (restRow_admissible p hR) (g ∘ liftEdge p) a (splitSite p ℝ x).2)).congr' ?_)
  apply Eventually.of_forall
  intro k
  simp only [gridPotential_eq_markedGridPotential]
  exact (split_grid p hR h g _ (rowGridLevel_antitone _ _) (rowGridLevel_zero _ _) _ x).symm

private theorem measurable_clock {m : ℕ} {R : CascadeRow m} (h : AdmissibleRow R) (i : Fin m) :
    Measurable (R.clock i) := (h.2.2.2 i).2.1.measurable

private theorem potential_along_edge_integrable {m : ℕ} {R : CascadeRow m}
    (hR : AdmissibleRow R) (g : Couplings m) (a b : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) :
    IntegrableOn (fun q => rowPotential R g q (edgeField R a x w q)) (Ioo a b)
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  have hy : Continuous (fun q : Level => edgeField R a x w q) := by
    apply continuous_pi
    intro i
    exact continuous_const.add ((Paper.continuous_canonicalBrownian (w i)).comp
      (continuous_real_toNNReal.comp ((hR.2.2.2 i).2.2.choose_spec.continuous.sub continuous_const)))
  have hU := (rowPotentialJointContinuity m R hR g).comp (continuous_id.prodMk hy)
  exact (hU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn

private theorem map_split_density {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (f : β → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (f ∘ e)).map e = ν.withDensity f := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  change (∫⁻ a in e ⁻¹' s, f (e a) ∂μ) = _
  rw [← lintegral_map hf e.measurable, ← Measure.restrict_map e.measurable hs, he.map_eq]

private theorem split_fresh {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)} (hR : AdmissibleRow R)
    (h : Isolated p R) (g : Couplings (n+1)) (a b : Level) (x : Fin (n+1) → ℝ) :
    (freshEdge R g a b x).map (splitSite p Paper.BrownianSample) =
      (freshEdge (scalarRow p R) 0 a b (splitSite p ℝ x).1).prod
        (freshEdge (restRow p R) (g ∘ liftEdge p) a b (splitSite p ℝ x).2) := by
  let L := scalarRow p R
  let P := restRow p R
  let v := g ∘ liftEdge p
  let x₁ := (splitSite p ℝ x).1
  let x₂ := (splitSite p ℝ x).2
  let e := splitSite p Paper.BrownianSample
  let f := rowEdgeDensity L (0,a,b,x₁)
  let F := rowEdgeDensity P (v,a,b,x₂)
  have hL := scalarRow_admissible p hR
  have hP := restRow_admissible p hR
  have hf : Measurable f :=
    (measurable_rowEdgeDensity L (measurable_clock hL)
      (Marked.measurable_rowPotential L (measurable_clock hL))).comp
        (measurable_const.prodMk (measurable_id : Measurable (id : VectorBrownianSample 1 → _)))
  have hF : Measurable F :=
    (measurable_rowEdgeDensity P (measurable_clock hP)
      (Marked.measurable_rowPotential P (measurable_clock hP))).comp
        (measurable_const.prodMk (measurable_id : Measurable (id : VectorBrownianSample n → _)))
  let H := fun z : VectorBrownianSample 1 × VectorBrownianSample n => f z.1 * F z.2
  have heq : rowEdgeDensity R (g,a,b,x) = H ∘ e := by
    funext w
    let w₁ := (e w).1
    let w₂ := (e w).2
    let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
    have he : ∀ q, rowPotential R g q (edgeField R a x w q) =
      rowPotential L 0 q (edgeField L a x₁ w₁ q) +
        rowPotential P v q (edgeField P a x₂ w₂ q) := by
      intro q
      rw [split_potential p hR h, split_edgeField]
    change rowEdgeDensity R (g,a,b,x) w = f w₁ * F w₂
    dsimp only [rowEdgeDensity, f, F, Prod.fst, Prod.snd]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    by_cases hab : a = b
    · simp [hab]
    · simp only [ite_eq_right hab, he, split_potential p hR h]
      change _ - (∫ q in Ioo a b, _ + _ ∂ν) = _
      have i₁ : IntegrableOn (fun q => rowPotential L 0 q (edgeField L a x₁ w₁ q)) (Ioo a b) ν :=
        potential_along_edge_integrable hL 0 a b x₁ w₁
      have i₂ : IntegrableOn (fun q => rowPotential P v q (edgeField P a x₂ w₂ q)) (Ioo a b) ν :=
        potential_along_edge_integrable hP v a b x₂ w₂
      rw [integral_add i₁ i₂]
      dsimp only [L, P, scalarRow, restRow, v, x₁, x₂, ν]
      ring
  change ((vectorBrownianMeasure (n+1)).withDensity (rowEdgeDensity R (g,a,b,x))).map e =
    ((vectorBrownianMeasure 1).withDensity f).prod ((vectorBrownianMeasure n).withDensity F)
  rw [heq, map_split_density e (split_wiener p) H ((hf.comp measurable_fst).mul
    (hF.comp measurable_snd))]
  exact (prod_withDensity hf hF).symm

private theorem split_gibbs {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)} (h : Isolated p R)
    (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) :
    (rowGibbs R g x).map (splitSite p Bool) =
      (rowGibbs (scalarRow p R) 0 (splitSite p ℝ x).1).prod
        (rowGibbs (restRow p R) (g ∘ liftEdge p) (splitSite p ℝ x).2) := by
  apply Measure.ext_of_singleton
  intro z
  let e := splitSite p Bool
  have hs : e ⁻¹' {z} = {e.symm z} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    exact e.eq_symm_apply.symm
  rw [Measure.map_apply e.measurable (measurableSet_singleton _), hs,
    show ({z} : Set (Configuration 1 × Configuration n)) = {z.1} ×ˢ {z.2} by
      ext w; simp [Prod.ext_iff], Measure.prod_prod]
  simp only [rowGibbs, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one]
  rw [split_partition p h, split_energy p h]
  change ENNReal.ofReal ((Real.exp (_ + _)) / _) = _
  have he : splitSite p Bool (e.symm z) = z := e.apply_symm_apply z
  rw [he, Real.exp_add, ← ENNReal.ofReal_mul (by positivity), div_mul_div_comm]

private def shuffle {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] : (A × B) × (C × E) ≃ᵐ (A × C) × (B × E) :=
  (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl A).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl E)).trans
          MeasurableEquiv.prodAssoc)))).trans MeasurableEquiv.prodAssoc.symm

private theorem shuffle_preserves {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) (ν : Measure B) (ξ : Measure C) (η : Measure E)
    [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η] :
    MeasurePreserving (shuffle : (A × B) × (C × E) ≃ᵐ (A × C) × (B × E))
      ((μ.prod ν).prod (ξ.prod η)) ((μ.prod ξ).prod (ν.prod η)) := by
  have swap : MeasurePreserving (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B)
      (ν.prod ξ) (ξ.prod ν) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact ((measurePreserving_prodAssoc μ ξ (ν.prod η)).symm _).comp
    (((MeasurePreserving.id μ).prod
      ((measurePreserving_prodAssoc ξ ν η).comp
        ((swap.prod (MeasurePreserving.id η)).comp
          ((measurePreserving_prodAssoc ν ξ η).symm _)))).comp
            (measurePreserving_prodAssoc μ ν (ξ.prod η)))

private theorem map_compProd_pair {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (τ : Kernel C E) [IsSFiniteKernel τ] {f : A → C} {g : B → E}
    (hf : Measurable f) (hg : Measurable g) (h : ∀ᵐ x ∂μ, (κ x).map g = τ (f x)) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ τ := by
  have : SFinite (μ.map f) := inferInstance
  have hfg := hf.prodMap hg
  ext s hs
  rw [Measure.map_apply hfg hs, Measure.compProd_apply (hfg hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  apply lintegral_congr_ae
  filter_upwards [h] with a ha
  rw [← ha, Measure.map_apply hg (measurable_prodMk_left hs)]
  rfl

private theorem comp_parallel {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (ν : Measure C) [SFinite ν]
    (κ : Kernel A B) [IsSFiniteKernel κ] (τ : Kernel C E) [IsSFiniteKernel τ] :
    (κ ∥ₖ τ) ∘ₘ (μ.prod ν) = (κ ∘ₘ μ).prod (τ ∘ₘ ν) := by
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp, Kernel.id_comp, Kernel.comp_id]

private theorem kernel_with_input {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A B) [IsSFiniteKernel κ] (a : A) :
    (Kernel.id ×ₖ κ) a = (κ a).map (Prod.mk a) := by
  ext s hs
  rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]

private theorem shuffle_compProd {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (ν : Measure C) [SFinite ν]
    (κ : Kernel A B) [IsSFiniteKernel κ] (τ : Kernel C E) [IsSFiniteKernel τ] :
    ((μ.prod ν) ⊗ₘ (κ ∥ₖ τ)).map shuffle = (μ ⊗ₘ κ).prod (ν ⊗ₘ τ) := by
  simp only [Measure.compProd_eq_comp_prod]
  rw [Measure.map_comp _ _ shuffle.measurable, ← comp_parallel]
  congr 1
  ext1 z
  rw [Kernel.map_apply _ shuffle.measurable, kernel_with_input, Kernel.parallelComp_apply,
    Kernel.parallelComp_apply, kernel_with_input, kernel_with_input,
    Measure.map_map shuffle.measurable measurable_prodMk_left,
    Measure.map_prod_map _ _ measurable_prodMk_left measurable_prodMk_left]
  rfl

private abbrev RowTreeRecord (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  Records (VectorBrownianSample m) (Configuration m) T

private def splitRecord {n : ℕ} (p : Fin (n+1)) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) →
      RowTreeRecord (n+1) T ≃ᵐ RowTreeRecord 1 T × RowTreeRecord n T
  | _, .leaf => splitSite p Bool
  | _, .advance U => ((splitSite p Paper.BrownianSample).prodCongr (splitRecord p U)).trans shuffle
  | _, .fork U V => ((splitRecord p U).prodCongr (splitRecord p V)).trans shuffle

private abbrev recordKernel {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) {d : ℕ}
    (T : FiniteTerminalGenealogy d) :=
  rowRecordKernel R q (rowScheduleKernel R q) T

private theorem recordKernel_sfinite {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) {d : ℕ}
    (T : FiniteTerminalGenealogy d) : IsSFiniteKernel (recordKernel R q T) :=
  rowRecordKernel_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance) T

private theorem recordKernel_eq {m : ℕ} {R : CascadeRow m} (h : AdmissibleRow R)
    (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) :
    recordKernel R q T (g,x) = treeContinuation R g q T x :=
  rowRecordKernel_eq_treeContinuation_of_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance)
    (rowScheduleKernel_apply R q (measurable_clock h)
      (Marked.measurable_rowPotential R (measurable_clock h))) T (g,x)

private theorem continuation_sfinite {m d : ℕ} {R : CascadeRow m} (h : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) :
    SFinite (treeContinuation R g q T x) := by
  let := recordKernel_sfinite R q T
  rw [← recordKernel_eq h]
  infer_instance

private abbrev advanceKernel {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) :=
  (recordKernel R q T).comap (fun w => (g, edgeField R (q (d+1)) x w (q d)))
    (measurable_const.prodMk ((measurable_edgeField_fixed R (q (d+1)) (q d)).comp
      (measurable_const.prodMk measurable_id)))

private theorem advanceKernel_sfinite {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) :
    IsSFiniteKernel (advanceKernel R q T g x) := by
  let := recordKernel_sfinite R q T
  exact Kernel.IsSFiniteKernel.comap _ _

private theorem continuation_advance {m : ℕ} {R : CascadeRow m} (h : AdmissibleRow R)
    (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) :
    treeContinuation R g q (.advance T) x =
      (freshEdge R g (q (d+1)) (q d) x) ⊗ₘ advanceKernel R q T g x := by
  let := advanceKernel_sfinite R q T g x
  have : SFinite (freshEdge R g (q (d+1)) (q d) x) := by unfold freshEdge; infer_instance
  rw [treeContinuation, measure_compProd_eq_bind_record]
  congr 1
  funext w
  rw [advanceKernel, Kernel.comap_apply, recordKernel_eq h]

private theorem rawLaw_compProd_of_admissible {m d : ℕ} {R : CascadeRow m} (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    rawLaw R q T = rowRoot R ⊗ₘ rowRootRecordKernel R q (rowScheduleKernel R q) T := by
  have : SFinite (rowRoot R) := by unfold rowRoot; infer_instance
  let := recordKernel_sfinite R q T
  have : IsSFiniteKernel (rowRootRecordKernel R q (rowScheduleKernel R q) T) :=
    Kernel.IsSFiniteKernel.comap _ _
  rw [measure_compProd_eq_bind_record, rawLaw]
  simp only [rowRootRecordKernel, Kernel.comap_apply, recordKernel_eq hR]

private theorem split_continuation {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings (n+1)) (x : Fin (n+1) → ℝ) :
    (treeContinuation R g q T x).map (splitRecord p T) =
      (treeContinuation (scalarRow p R) 0 q T (splitSite p ℝ x).1).prod
        (treeContinuation (restRow p R) (g ∘ liftEdge p) q T (splitSite p ℝ x).2) := by
  let L := scalarRow p R
  let P := restRow p R
  have hL := scalarRow_admissible p hR
  have hP := restRow_admissible p hR
  induction T generalizing x with
  | leaf => exact split_gibbs p h g x
  | fork U V ihU ihV =>
    let u := splitRecord p U
    let v := splitRecord p V
    let x₁ := (splitSite p ℝ x).1
    let x₂ := (splitSite p ℝ x).2
    let g₂ := g ∘ liftEdge p
    let := continuation_sfinite hR q U g x
    let := continuation_sfinite hR q V g x
    let := continuation_sfinite hL q U 0 x₁
    let := continuation_sfinite hL q V 0 x₁
    let := continuation_sfinite hP q U g₂ x₂
    let := continuation_sfinite hP q V g₂ x₂
    have : SFinite ((treeContinuation R g q V x).map v) := inferInstance
    simp only [treeContinuation, splitRecord]
    change ((treeContinuation R g q U x).prod (treeContinuation R g q V x)).map
      (shuffle ∘ Prod.map u v) = _
    rw [← Measure.map_map shuffle.measurable (u.measurable.prodMap v.measurable),
      ← Measure.map_prod_map _ _ u.measurable v.measurable, ihU, ihV]
    exact (shuffle_preserves _ _ _ _).map_eq
  | @advance d U ih =>
    let a := q (d+1)
    let b := q d
    let x₁ := (splitSite p ℝ x).1
    let x₂ := (splitSite p ℝ x).2
    let v := g ∘ liftEdge p
    let e := splitSite p Paper.BrownianSample
    let E := splitRecord p U
    let κ {m : ℕ} (S : CascadeRow m) := advanceKernel S q U
    let := advanceKernel_sfinite R q U g x
    let := advanceKernel_sfinite L q U 0 x₁
    let := advanceKernel_sfinite P q U v x₂
    have sf {m : ℕ} (S : CascadeRow m) (g : Couplings m) (y : Fin m → ℝ) :
        SFinite (freshEdge S g a b y) := by unfold freshEdge; infer_instance
    let := sf R g x
    let := sf L 0 x₁
    let := sf P v x₂
    rw [continuation_advance hR, continuation_advance hL, continuation_advance hP]
    change ((freshEdge R g a b x) ⊗ₘ κ R g x).map (shuffle ∘ Prod.map e E) =
      ((freshEdge L 0 a b x₁) ⊗ₘ κ L 0 x₁).prod ((freshEdge P v a b x₂) ⊗ₘ κ P v x₂)
    rw [← Measure.map_map shuffle.measurable (e.measurable.prodMap E.measurable),
      map_compProd_pair _ (κ R g x) (κ L 0 x₁ ∥ₖ κ P v x₂) e.measurable E.measurable,
      split_fresh p hR h]
    · exact shuffle_compProd _ _ _ _
    · apply Eventually.of_forall
      intro w
      simp only [κ, advanceKernel, Kernel.comap_apply, Kernel.parallelComp_apply]
      rw [recordKernel_eq hR, recordKernel_eq hL, recordKernel_eq hP]
      simpa only [split_edgeField] using ih (edgeField R a x w b)

private theorem constant_prod_comp {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [SFinite μ] (ν : Measure B) [SFinite ν]
    (κ : Kernel A C) [IsSFiniteKernel κ] :
    (Kernel.const A ν ×ₖ κ) ∘ₘ μ = ν.prod (κ ∘ₘ μ) := by
  rw [Measure.prod_comp_right]
  have h : (Kernel.const A ν ×ₖ Kernel.id) ∘ₘ μ = ν.prod μ := by
    rw [← Measure.prod_swap, ← Measure.compProd_const, Measure.compProd_eq_comp_prod,
      Measure.map_comp _ _ measurable_swap]
    have he : Kernel.const A ν ×ₖ Kernel.id = ((Kernel.id ×ₖ Kernel.const A ν).map Prod.swap) := by
      ext1 a
      rw [Kernel.map_apply _ measurable_swap, Kernel.prod_apply, Kernel.prod_apply]
      simp only [Kernel.const_apply, Measure.prod_swap]
    rw [he]
  rw [← h, Measure.comp_assoc, Kernel.parallelComp_comp_prod, Kernel.comp_id, Kernel.id_comp]

private theorem split_raw {n : ℕ} (p : Fin (n+1)) {R : CascadeRow (n+1)}
    (hR : AdmissibleRow R) (h : Isolated p R) (q : ℕ → Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    ∃ ν : Measure (RowTreeRecord n T), SFinite ν ∧
      (rawLaw R q T).map (splitRecord p T ∘ Prod.snd) =
        (treeContinuation (scalarRow p R) 0 q T 0).prod ν := by
  let E := splitRecord p T
  let K := rowRootRecordKernel R q (rowScheduleKernel R q) T
  let Rest := restRow p R
  let F := (recordKernel Rest q T).comap
    (fun g : Couplings (n+1) => ((fun e : Edge n => g (liftEdge p e)), 0))
    ((Measurable.of_eval (fun e : Edge n => measurable_pi_apply (liftEdge p e))).prodMk measurable_const)
  let μ := rowRoot R
  let ν := treeContinuation (scalarRow p R) 0 q T 0
  have : SFinite μ := by unfold μ rowRoot; infer_instance
  have : IsSFiniteKernel K := by
    have : IsSFiniteKernel (recordKernel R q T) := recordKernel_sfinite R q T
    unfold K rowRootRecordKernel
    infer_instance
  have : IsSFiniteKernel F := by
    have : IsSFiniteKernel (recordKernel Rest q T) := recordKernel_sfinite Rest q T
    unfold F
    infer_instance
  have : SFinite ν := by
    have : IsSFiniteKernel (recordKernel (scalarRow p R) q T) := recordKernel_sfinite _ _ _
    unfold ν
    rw [← recordKernel_eq (scalarRow_admissible p hR)]
    infer_instance
  refine ⟨F ∘ₘ μ, inferInstance, ?_⟩
  have hK : K.map E = Kernel.const (Couplings (n+1)) ν ×ₖ F := by
    ext1 g
    rw [Kernel.map_apply _ E.measurable, Kernel.prod_apply, Kernel.const_apply]
    change (recordKernel R q T (g, 0)).map E = ν.prod (F g)
    rw [recordKernel_eq hR, split_continuation p hR h]
    change _ = ν.prod (F g)
    unfold F
    rw [Kernel.comap_apply, recordKernel_eq (restRow_admissible p hR)]
    rfl
  rw [rawLaw_compProd_of_admissible hR, ← Measure.map_map E.measurable measurable_snd]
  change ((μ ⊗ₘ K).snd).map E = _
  rw [Measure.snd_compProd, Measure.map_comp _ _ E.measurable, hK, constant_prod_comp]

end Product

section Clock

private theorem monotoneOn_gapInterpolation {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (fun x => if x ∈ A then f x else
      f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) / (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))) (Icc (0 : ℝ) 1) := by
  let l := fun x => sSup (A ∩ Iic x)
  let r := fun x => sInf (A ∩ Ici x)
  let E := fun x => if x ∈ A then f x else f (l x) + (x - l x) / (r x - l x) * (f (r x) - f (l x))
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsGreatest (A ∩ Iic x) (l x) :=
    (hA.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, hx.1⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsLeast (A ∩ Ici x) (r x) :=
    (hA.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, hx.2⟩
  have hspan (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f (l x) ≤ E x ∧ E x ≤ f (r x) := by
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    by_cases hxA : x ∈ A
    · simpa only [E, ite_eq_left hxA] using
        And.intro (hf hleft.1 hxA hleft.2) (hf hxA hright.1 hright.2)
    · have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
      have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
      have hratio : (x - l x) / (r x - l x) ≤ 1 :=
        div_le_one_of_le₀ (sub_le_sub_right hright.2 _) hden
      simp only [E, ite_eq_right hxA]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hleft.2) hden) hf')
      · have hh := mul_le_mul_of_nonneg_right hratio hf'
        linarith
  change MonotoneOn E (Icc 0 1)
  intro x hx y hy hxy
  by_cases h : ∃ a ∈ A, a ∈ Icc x y
  · obtain ⟨a, ha, haxy⟩ := h
    have hxle : r x ≤ a := (hr x hx).2 ⟨ha, haxy.1⟩
    have hyle : a ≤ l y := (hl y hy).2 ⟨ha, haxy.2⟩
    exact (hspan x hx).2.trans ((hf (hr x hx).1.1 (hl y hy).1.1 (hxle.trans hyle)).trans
      (hspan y hy).1)
  · have hxA : x ∉ A := fun h' => h ⟨x, h', le_rfl, hxy⟩
    have hyA : y ∉ A := fun h' => h ⟨y, h', hxy, le_rfl⟩
    have hL : A ∩ Iic x = A ∩ Iic y := by
      refine le_antisymm (fun a ha => ⟨ha.1, ha.2.trans hxy⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, h', ha.2⟩)⟩
    have hR : A ∩ Ici y = A ∩ Ici x := by
      refine le_antisymm (fun a ha => ⟨ha.1, hxy.trans ha.2⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, ha.2, h'⟩)⟩
    have hl' : l x = l y := congrArg sSup hL
    have hr' : r y = r x := congrArg sInf hR
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
    have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
    simp only [E, ite_eq_right hxA, ite_eq_right hyA, ← hl', hr']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden) hf')

private theorem anchorMean_monotoneOn (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hmem (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · rfl
  have hx₁ : x ≠ 1 := ne_of_lt (hxy.trans_le hy.2)
  have hy₀ : y ≠ 0 := ne_of_gt (hx.1.trans_lt hxy)
  by_cases h₀ : x = 0 <;> by_cases h₁ : y = 1
  · simp [anchorMean, h₀, h₁]
  · simp [anchorMean, h₀, h₁, hy₀, (hmem _).1]
  · simp [anchorMean, h₀, h₁, hx₁, (hmem _).2]
  · simpa only [anchorMean, ite_eq_right hx₁, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hy₀] using
      hmono (monotone_projIcc (show (0 : ℝ) ≤ 1 by norm_num) hxy.le)

private theorem extendedMean_monotone (D : Trial) (hρ : 0 < D.ρ) : Monotone (extendedMean D) := by
  have hclosed : IsClosed (clockAnchors D) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hm := monotoneOn_gapInterpolation hcompact (by simp [clockAnchors]) (by simp [clockAnchors])
    ((anchorMean_monotoneOn D hρ).mono hsub)
  exact fun q r hqr => hm q.property r.property hqr

private theorem trialTime_interior {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ ∧ D.ρ < 1 := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact ⟨hd.2.1, hd.2.2.1⟩
  | hard =>
    obtain ⟨standing, interval, _⟩ := hd
    obtain ⟨_, hfirst, hhard, _, hmiddle, hstable, _⟩ := standing
    exact ⟨(hfirst.trans hhard).trans_le interval.1,
      (interval.2.trans (hmiddle.le.trans hstable)).trans_lt (by norm_num)⟩
  | middle =>
    obtain ⟨standing, interval, _⟩ := hd
    obtain ⟨_, hfirst, hhard, hmiddle, _, hstable, _⟩ := standing
    exact ⟨((hfirst.trans hhard).trans hmiddle).trans_le interval.1,
      (interval.2.trans hstable).trans_lt (by norm_num)⟩

private theorem incidentVariance_pos {D : Trial} (hN : 2 ≤ D.N) (hρ : D.ρ < 1) :
    0 < incidentVariance D := by
  have hN' : (1 : ℝ) < D.N := by exact_mod_cast (show 1 < D.N by omega)
  unfold incidentVariance oldTime
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos D.positiveBeta) (sub_pos.mpr hρ))
    (sub_pos.mpr hN')) (zero_lt_one.trans hN')

private theorem retimed_admissible (D : Trial) (hρ : 0 < D.ρ)
    (hα : 0 < incidentVariance D) (hR : AdmissibleRow (columnRow D 0))
    (b : ℝ) (hb : b < incidentVariance D) :
    AdmissibleRow (retimedShiftRow D b 0) := by
  let α := incidentVariance D
  let c := fieldSpeed D.β D.ρ
  let E := extendedMean D
  have hc : 0 < c := mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hE : Monotone E := extendedMean_monotone D hρ
  have hE₀ : E 0 = 0 := extendedMean_zero D
  have base (q : Level) :
      scalarSpeed D * (varianceMap D q : ℝ) = c * (q : ℝ) + α * E q := by
    have he₀ : 0 ≤ E q := hE₀ ▸ hE q.property.1
    have he₁ : E q ≤ 1 := extendedMean_one D ▸ hE q.property.2
    have hs : 0 < scalarSpeed D := add_pos hc hα
    have hv : (c * (q : ℝ) + α * E q) / scalarSpeed D ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (add_nonneg (mul_nonneg hc.le q.property.1)
        (mul_nonneg hα.le he₀)) hs.le, (div_le_one hs).2 ?_⟩
      change c * (q : ℝ) + α * E q ≤ c + α
      simpa only [mul_one] using add_le_add
        (mul_le_mul_of_nonneg_left q.property.2 hc.le)
        (mul_le_mul_of_nonneg_left he₁ hα.le)
    change scalarSpeed D * (↑(projIcc 0 1 (by norm_num)
      ((c * (q : ℝ) + α * E q) / scalarSpeed D)) : ℝ) = _
    rw [projIcc_of_mem _ hv]
    exact mul_div_cancel₀ _ hs.ne'
  have hlast (q : Level) :
      (retimedShiftRow D b 0).clock (Fin.last D.N) q =
        c * (q : ℝ) + (α - b) * E q := by
    change (if D.N = D.N then
      (if D.N < D.N then c * (q : ℝ) else scalarSpeed D * (varianceMap D q : ℝ)) - b * E q
      else _) = _
    simp only [ite_true, lt_self_iff_false, ite_false, base]
    ring
  refine ⟨hR.1, hR.2.1, hR.2.2.1, ?_⟩
  intro i
  by_cases hi : i.val = D.N
  · have hi' : i = Fin.last D.N := Fin.ext hi
    subst i
    rw [funext hlast]
    refine ⟨by simp [hE₀], ?_, ?_⟩
    · intro p q hpq
      exact add_le_add (mul_le_mul_of_nonneg_left (show (p : ℝ) ≤ (q : ℝ) from hpq) hc.le)
        (mul_le_mul_of_nonneg_left (hE hpq) (show 0 ≤ α - b from sub_nonneg.mpr hb.le))
    ·
      obtain ⟨L, hL⟩ := (hR.2.2.2 (Fin.last D.N)).2.2
      have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
      have hLip := ((lipschitzWith_smul (β := ℝ) (1 - b / α)).comp hL).add
        ((lipschitzWith_smul (β := ℝ) (b / α * c)).comp hlin)
      have he : (fun q : Level => (1 - b / α) * (columnRow D 0).clock (Fin.last D.N) q
        + (b / α * c) * (q : ℝ)) =
          fun q : Level => c * (q : ℝ) + (α - b) * E q := by
        funext q
        change (1 - b / α) * (if D.N < D.N then _ else
          scalarSpeed D * (varianceMap D q : ℝ)) + b / α * c * (q : ℝ) = _
        simp only [lt_self_iff_false, ite_false, base]
        have hα₀ : α ≠ 0 := hα.ne'
        field_simp [hα₀]
        ring
      rw [← he]
      exact ⟨_, hLip⟩
  · simpa only [retimedShiftRow, ite_eq_right hi, columnRow] using hR.2.2.2 i

end Clock

section ColumnProduct

private theorem retimed_isolated (D : Trial) (b : ℝ) :
    Isolated (Fin.last D.N) (retimedShiftRow D b 0) := by
  intro e he
  have h₂ : e.1.2.val = D.N := by
    rcases he with he | he
    · have he' : e.1.1.val = D.N := congrArg Fin.val he
      have hlt : e.1.1.val < e.1.2.val := e.property
      have hsize := e.1.2.isLt
      omega
    · exact congrArg Fin.val he
  simp [retimedShiftRow, columnRow, h₂]

private def activeRecord {m : ℕ} (i : Fin m) (z : RowTreeRecord m protectedTree) : ℝ :=
  let σ := spins protectedTree z
  Paper.spinSign (σ.1.1 i) * Paper.spinSign (σ.1.2 i)

private def priorRecord (D : Trial) (q : Level) (z : RowTreeRecord D.N protectedTree) : ℝ :=
  let σ := spins protectedTree z
  centeredPairClip D q σ.2.1 σ.2.2

private theorem activeRecord_measurable {m : ℕ} (i : Fin m) :
    Measurable (activeRecord i) :=
  (Measurable.of_discrete :
    Measurable (fun σ : (Configuration m × Configuration m) × (Configuration m × Configuration m) =>
      Paper.spinSign (σ.1.1 i) * Paper.spinSign (σ.1.2 i))).comp
    (measurable_spins protectedTree)

private theorem priorRecord_measurable (D : Trial) (q : Level) :
    Measurable (priorRecord D q) :=
  (Measurable.of_discrete :
    Measurable (fun σ : (Configuration D.N × Configuration D.N) × (Configuration D.N × Configuration D.N) =>
      centeredPairClip D q σ.2.1 σ.2.2)).comp
    (measurable_spins protectedTree)

private theorem retimed_zero_factor (hK : RowKernelStatement) (D : Trial) (p q : Level)
    (hpq : q ≤ p) (b : ℝ) (hR : AdmissibleRow (retimedShiftRow D b 0)) :
    retimedMoment D p q .joint (b, 0) =
      retimedMoment D p q .active (b, 0) * retimedMoment D p q .prior (b, 0) := by
  let R := retimedShiftRow D b 0
  let Q := protectedSchedule p q
  let P := rawLaw R Q protectedTree
  let i := Fin.last D.N
  let J := splitRecord i protectedTree ∘ (Prod.snd : ColumnSample D → _)
  have hQ : Antitone Q := (protectedSchedule_antitone_iff p q).2 hpq
  have hJ : Measurable J := (splitRecord i protectedTree).measurable.comp measurable_snd
  let μ := treeContinuation (scalarRow i R) 0 Q protectedTree 0
  let : IsProbabilityMeasure μ :=
    ((hK _ _ (scalarRow_admissible i hR)).2.2.2.1 _ Q protectedTree).2 rfl hQ 0 0
  obtain ⟨ν, hν, hmap⟩ := split_raw i hR (retimed_isolated D b) Q protectedTree
  change P.map J = μ.prod ν at hmap
  have hP : IsProbabilityMeasure P :=
    (hK _ R hR).2.2.2.2.2.2.2 _ Q protectedTree rfl hQ rfl
  have hμν : μ univ * ν univ = 1 := by
    rw [← Measure.prod_prod, univ_prod_univ, ← hmap, Measure.map_apply hJ MeasurableSet.univ]
    simpa only [preimage_univ] using hP.measure_univ
  let : IsProbabilityMeasure ν := ⟨by simpa only [measure_univ, one_mul] using hμν⟩
  let f := activeRecord (0 : Fin 1)
  let F := priorRecord D q
  have hf : Measurable f := activeRecord_measurable _
  have hF : Measurable F := priorRecord_measurable _ _
  have ha (z : ColumnSample D) : columnActive D z = f (J z).1 := rfl
  have hp (z : ColumnSample D) : columnProtected D q z = F (J z).2 := by
    change centeredPairClip D q (fun j => (spins protectedTree z.2).2.1 j.castSucc)
      (fun j => (spins protectedTree z.2).2.2 j.castSucc) =
      centeredPairClip D q (fun j => (spins protectedTree z.2).2.1 (i.succAbove j))
        (fun j => (spins protectedTree z.2).2.2 (i.succAbove j))
    simp only [i, Fin.succAbove_last_apply]
  simp only [retimedMoment, spinMomentTest, ha, hp]
  have jInt (g : RowTreeRecord 1 protectedTree × RowTreeRecord D.N protectedTree → ℝ)
      (hg : Measurable g) : (∫ z, g (J z) ∂P) = ∫ v, g v ∂μ.prod ν := by
    rw [← hmap, integral_map hJ.aemeasurable hg.aestronglyMeasurable]
  rw [jInt (fun z => f z.1 * F z.2) ((hf.comp measurable_fst).mul (hF.comp measurable_snd)),
    jInt (fun z => f z.1) (hf.comp measurable_fst),
    jInt (fun z => F z.2) (hF.comp measurable_snd),
    integral_prod_mul, integral_fun_fst, integral_fun_snd]
  simp

end ColumnProduct

section Reflection

private def mapSite {m : ℕ} {A : Type} (i : Fin m) (f : A → A) (x : Fin m → A) :
    Fin m → A :=
  fun j => if j = i then f (x j) else x j

private theorem measurable_mapSite {m : ℕ} {A : Type} [MeasurableSpace A]
    (i : Fin m) {f : A → A} (hf : Measurable f) : Measurable (mapSite i f) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j = i
  · simp only [mapSite, ite_eq_left hj]
    change Measurable (f ∘ fun x : Fin m → A => x j)
    exact hf.comp (measurable_pi_apply j)
  · simpa only [mapSite, ite_eq_right hj] using (measurable_pi_apply j : Measurable fun x : Fin m → A => x j)

private def siteEquiv {m : ℕ} {A : Type} [MeasurableSpace A]
    (i : Fin m) (f : A → A) (hf : Function.Involutive f) (hm : Measurable f) :
    (Fin m → A) ≃ᵐ (Fin m → A) :=
  MeasurableEquiv.ofInvolutive (mapSite i f)
    (fun x => funext fun j => by
      by_cases hj : j = i
      · subst j
        simpa only [mapSite, ite_true] using hf (x i)
      · simp only [mapSite, ite_eq_right hj])
    (measurable_mapSite i hm)

private def spinReflection {m : ℕ} (i : Fin m) : Configuration m ≃ᵐ Configuration m :=
  siteEquiv i Bool.not (by intro b; cases b <;> rfl) Measurable.of_discrete

private theorem measurable_neg_brownianSample : Measurable (fun w : Paper.BrownianSample => -w) :=
  measurable_pi_iff.mpr fun t => (measurable_pi_apply t).neg

private def wienerReflection {m : ℕ} (i : Fin m) :
    VectorBrownianSample m ≃ᵐ VectorBrownianSample m :=
  siteEquiv i Neg.neg neg_neg measurable_neg_brownianSample

private theorem brownianSample_neg :
    MeasurePreserving (fun w : Paper.BrownianSample => -w)
      Paper.canonicalBrownianMeasure Paper.canonicalBrownianMeasure := by
  refine ⟨measurable_neg_brownianSample, ?_⟩
  exact (isPreBrownianReal_preBrownian.neg.hasLaw_gaussianLimit
    measurable_neg_brownianSample.aemeasurable).map_eq

private theorem vectorBrownian_reflection {m : ℕ} (i : Fin m) :
    MeasurePreserving (wienerReflection i) (vectorBrownianMeasure m) (vectorBrownianMeasure m) := by
  refine ⟨(wienerReflection i).measurable, ?_⟩
  change (Measure.pi (fun _ : Fin m => Paper.canonicalBrownianMeasure)).map
    (fun w j => if j = i then -w j else w j) = _
  rw [Measure.pi_map_pi (f := fun j w => if j = i then -w else w)]
  · congr 1
    funext j
    by_cases h : j = i
    · simpa only [h, ite_true] using brownianSample_neg.map_eq
    · simp [h]
  · intro j
    by_cases h : j = i
    · simpa only [h, ite_true] using measurable_neg_brownianSample.aemeasurable
    · simp only [ite_eq_right h]
      change AEMeasurable (id : Paper.BrownianSample → Paper.BrownianSample) _
      exact aemeasurable_id

private theorem canonicalBrownian_reflection :
    ∀ᵐ w ∂Paper.canonicalBrownianMeasure, ∀ t,
      Paper.canonicalBrownian t (-w) = -Paper.canonicalBrownian t w := by
  obtain ⟨S, hS, hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have heval (t : ℝ≥0) : Paper.canonicalBrownian t =ᵐ[Paper.canonicalBrownianMeasure]
      fun w => w t :=
    (Paper.canonicalBrownian_ae_eq t).trans (brownian_ae_eq_preBrownian t)
  have hEq : ∀ᵐ w ∂Paper.canonicalBrownianMeasure, ∀ t ∈ S,
      Paper.canonicalBrownian t (-w) = -Paper.canonicalBrownian t w := by
    apply (ae_ball_iff hS).2
    intro t _
    filter_upwards [brownianSample_neg.quasiMeasurePreserving.ae_eq_comp (heval t), heval t]
      with w hneg h
    exact hneg.trans (congrArg Neg.neg h.symm)
  filter_upwards [hEq] with w hw t
  exact congrFun (Continuous.ext_on hDense (Paper.continuous_canonicalBrownian (-w))
    (Paper.continuous_canonicalBrownian w).neg hw) t

private theorem edgeField_reflection {m : ℕ} (i : Fin m) (R S : CascadeRow m)
    (hc : ∀ j t, S.clock j t = R.clock j t) (a : Level) (x : Fin m → ℝ) :
    ∀ᵐ w ∂vectorBrownianMeasure m, ∀ t,
      edgeField S a (mapSite i Neg.neg x) (wienerReflection i w) t =
        mapSite i Neg.neg (edgeField R a x w t) := by
  have hEval : MeasurePreserving (fun w : VectorBrownianSample m => w i)
      (vectorBrownianMeasure m) Paper.canonicalBrownianMeasure :=
    measurePreserving_eval (fun _ : Fin m => Paper.canonicalBrownianMeasure) i
  filter_upwards [hEval.quasiMeasurePreserving.ae canonicalBrownian_reflection] with w hw t
  funext j
  change (mapSite i Neg.neg x j +
      Paper.canonicalBrownian (S.clock j t - S.clock j a).toNNReal (mapSite i Neg.neg w j)) = _
  simp only [hc, edgeField, mapSite]
  by_cases h : j = i
  · subst j
    simp only [ite_true, hw, neg_add_rev, add_comm]
  · simp only [ite_eq_right h]

private theorem columnEnergy_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (x : Fin (D.N + 1) → ℝ) (σ : Configuration (D.N + 1)) :
    let i := Fin.last D.N
    rowEnergy (columnRow D (-θ)) g (mapSite i Neg.neg x) (spinReflection i σ) =
      rowEnergy (columnRow D θ) g x σ := by
  let i := Fin.last D.N
  have hsign (j : Fin (D.N + 1)) :
      Paper.spinSign (spinReflection i σ j) =
        if j = i then -Paper.spinSign (σ j) else Paper.spinSign (σ j) := by
    change Paper.spinSign (mapSite i Bool.not σ j) = _
    by_cases hj : j = i <;> simp [mapSite, hj]
  change rowEnergy (columnRow D (-θ)) g (mapSite i Neg.neg x) (spinReflection i σ) = _
  unfold rowEnergy
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i <;> simp [hsign, mapSite, hj]
  · apply Finset.sum_congr rfl
    intro e _
    have horder : e.1.1.val < e.1.2.val := e.property
    have hsize := e.1.2.isLt
    have h₁ : e.1.1.val < D.N := by omega
    have hleft : e.1.1 ≠ i := fun h => h₁.ne (congrArg Fin.val h)
    by_cases h₂ : e.1.2.val = D.N
    · have hright : e.1.2 = i := Fin.ext h₂
      have hi : i.val = D.N := rfl
      simp [columnRow, h₁, hi, hsign, hleft, hright]
    · have h₂' : e.1.2.val < D.N := by omega
      have hright : e.1.2 ≠ i := fun h => h₂ (congrArg Fin.val h)
      simp [columnRow, h₂', h₂, hsign, hleft, hright]

private theorem columnPartition_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (x : Fin (D.N + 1) → ℝ) :
    (∑ σ, Real.exp (rowEnergy (columnRow D (-θ)) g (mapSite (Fin.last D.N) Neg.neg x) σ)) =
      ∑ σ, Real.exp (rowEnergy (columnRow D θ) g x σ) := by
  rw [← (spinReflection (Fin.last D.N)).toEquiv.sum_comp
    (fun σ => Real.exp (rowEnergy (columnRow D (-θ)) g (mapSite (Fin.last D.N) Neg.neg x) σ))]
  simp only [MeasurableEquiv.coe_toEquiv, columnEnergy_reflection]

private theorem columnGrid_reflection (D : Trial) (θ : Fin D.N → ℝ) (g : Couplings (D.N + 1))
    (q : ℕ → Level) (j : ℕ) (x : Fin (D.N + 1) → ℝ) :
    markedGridPotential (columnRow D (-θ)) g q j (mapSite (Fin.last D.N) Neg.neg x) =
      markedGridPotential (columnRow D θ) g q j x := by
  let R := columnRow D θ
  let S := columnRow D (-θ)
  let i := Fin.last D.N
  induction j generalizing x with
  | zero => simp only [markedGridPotential, columnPartition_reflection]
  | succ j ih =>
    let a := q (j+1)
    let b := q j
    have hEdge := edgeField_reflection i R S (fun _ _ => rfl) a x
    let u := fun w => markedGridPotential S g q j (edgeField S a (mapSite i Neg.neg x) w b)
    let v := fun w => markedGridPotential R g q j (edgeField R a x w b)
    have hI (F : ℝ → ℝ) :
        (∫ w, F (u w) ∂vectorBrownianMeasure (D.N+1)) =
          ∫ w, F (v w) ∂vectorBrownianMeasure (D.N+1) := by
      rw [← (vectorBrownian_reflection i).integral_comp (wienerReflection i).measurableEmbedding
        (fun w => F (u w))]
      apply integral_congr_ae
      filter_upwards [hEdge] with w hw
      exact congrArg F ((congrArg (markedGridPotential S g q j) (hw b)).trans (ih _))
    let c := Paper.parisiCDF D.profile.val a
    change (if c = 0 then ∫ w, u w ∂vectorBrownianMeasure (D.N+1) else
        Real.log (∫ w, Real.exp (c * u w) ∂vectorBrownianMeasure (D.N+1)) / c) =
      (if c = 0 then ∫ w, v w ∂vectorBrownianMeasure (D.N+1) else
        Real.log (∫ w, Real.exp (c * v w) ∂vectorBrownianMeasure (D.N+1)) / c)
    rw [hI (fun w => w), hI (fun w => Real.exp (c * w))]

private theorem columnPotential_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (a : Level) (x : Fin (D.N + 1) → ℝ) :
    rowPotential (columnRow D (-θ)) g a (mapSite (Fin.last D.N) Neg.neg x) =
      rowPotential (columnRow D θ) g a x := by
  unfold rowPotential
  simp_rw [gridPotential_eq_markedGridPotential, columnGrid_reflection]

private theorem columnGibbs_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) (x : Fin (D.N + 1) → ℝ) :
    (rowGibbs (columnRow D θ) g x).map (spinReflection (Fin.last D.N)) =
      rowGibbs (columnRow D (-θ)) g (mapSite (Fin.last D.N) Neg.neg x) := by
  let e := spinReflection (Fin.last D.N)
  apply Measure.ext_of_singleton
  intro τ
  obtain ⟨σ, rfl⟩ := e.surjective τ
  have hpre : e ⁻¹' {e σ} = {σ} := by
    ext y
    simpa only [mem_preimage, mem_singleton_iff] using e.injective.eq_iff (a := y) (b := σ)
  change (Measure.map e _ ) {e σ} = _
  rw [Measure.map_apply e.measurable (measurableSet_singleton _), hpre]
  simp only [rowGibbs, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
    Measure.count_singleton, mul_one]
  rw [columnEnergy_reflection, columnPartition_reflection]

private theorem columnFresh_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (hS : AdmissibleRow (columnRow D (-θ))) (g : Couplings (D.N + 1))
    (a b : Level) (x : Fin (D.N + 1) → ℝ) :
    (freshEdge (columnRow D θ) g a b x).map (wienerReflection (Fin.last D.N)) =
      freshEdge (columnRow D (-θ)) g a b (mapSite (Fin.last D.N) Neg.neg x) := by
  let R := columnRow D θ
  let S := columnRow D (-θ)
  let i := Fin.last D.N
  let e := wienerReflection i
  let y := mapSite i Neg.neg x
  let f := rowEdgeDensity S (g,a,b,y)
  have hf : Measurable f :=
    (measurable_rowEdgeDensity S (measurable_clock hS)
      (Marked.measurable_rowPotential S (measurable_clock hS))).comp
      (measurable_const.prodMk measurable_id)
  have heq : rowEdgeDensity R (g,a,b,x) =ᵐ[vectorBrownianMeasure (D.N+1)] f ∘ e := by
    filter_upwards [edgeField_reflection i R S (fun _ _ => rfl) a x] with w hw
    have hpot (t : Level) : rowPotential S g t (edgeField S a y (e w) t) =
        rowPotential R g t (edgeField R a x w t) := by
      rw [hw t, columnPotential_reflection]
    change rowEdgeDensity R (g,a,b,x) w = rowEdgeDensity S (g,a,b,y) (e w)
    simp only [rowEdgeDensity, hpot, y, i, S, R, columnPotential_reflection]
    rfl
  change ((vectorBrownianMeasure (D.N+1)).withDensity (rowEdgeDensity R (g,a,b,x))).map e =
    (vectorBrownianMeasure (D.N+1)).withDensity f
  rw [withDensity_congr_ae heq, map_split_density e (vectorBrownian_reflection i) f hf]

private theorem columnRootPotential_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (g : Couplings (D.N + 1)) :
    rowPotential (columnRow D (-θ)) g 0 0 = rowPotential (columnRow D θ) g 0 0 := by
  have hz : mapSite (Fin.last D.N) Neg.neg (0 : Fin (D.N+1) → ℝ) = 0 := by
    ext j
    simp [mapSite]
  simpa only [hz] using columnPotential_reflection D θ g 0 0

private theorem columnNormalizer_reflection (D : Trial) (θ : Fin D.N → ℝ) :
    rootNormalizer (columnRow D (-θ)) = rootNormalizer (columnRow D θ) := by
  change (∫ g, Real.exp (D.s * rowPotential (columnRow D (-θ)) g 0 0) ∂couplingLaw _) =
    ∫ g, Real.exp (D.s * rowPotential (columnRow D θ) g 0 0) ∂couplingLaw _
  simp only [columnRootPotential_reflection]

private theorem columnRoot_reflection (D : Trial) (θ : Fin D.N → ℝ) :
    rowRoot (columnRow D (-θ)) = rowRoot (columnRow D θ) := by
  change (couplingLaw _).withDensity (fun g => ENNReal.ofReal
    (Real.exp (D.s * rowPotential (columnRow D (-θ)) g 0 0) / rootNormalizer (columnRow D (-θ)))) =
      (couplingLaw _).withDensity (fun g => ENNReal.ofReal
    (Real.exp (D.s * rowPotential (columnRow D θ) g 0 0) / rootNormalizer (columnRow D θ)))
  simp only [columnRootPotential_reflection, columnNormalizer_reflection]

private def reflectRecords {m : ℕ} (i : Fin m) :
    {d : ℕ} → (T : FiniteTerminalGenealogy d) → RowTreeRecord m T ≃ᵐ RowTreeRecord m T
  | _, .leaf => spinReflection i
  | _, .advance U => (wienerReflection i).prodCongr (reflectRecords i U)
  | _, .fork U V => (reflectRecords i U).prodCongr (reflectRecords i V)

private theorem columnContinuation_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (hR : AdmissibleRow (columnRow D θ)) (hS : AdmissibleRow (columnRow D (-θ)))
    (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) (g : Couplings (D.N+1))
    (x : Fin (D.N+1) → ℝ) :
    (treeContinuation (columnRow D θ) g q T x).map (reflectRecords (Fin.last D.N) T) =
      treeContinuation (columnRow D (-θ)) g q T (mapSite (Fin.last D.N) Neg.neg x) := by
  let R := columnRow D θ
  let S := columnRow D (-θ)
  let i := Fin.last D.N
  induction T generalizing x with
  | leaf => exact columnGibbs_reflection D θ g x
  | fork U V ihU ihV =>
    let := continuation_sfinite (R := R) hR q U g x
    let := continuation_sfinite (R := R) hR q V g x
    have : SFinite ((treeContinuation R g q V x).map (reflectRecords i V)) := inferInstance
    simp only [treeContinuation, reflectRecords]
    change ((treeContinuation R g q U x).prod (treeContinuation R g q V x)).map
      (Prod.map (reflectRecords i U) (reflectRecords i V)) = _
    rw [← Measure.map_prod_map _ _ (reflectRecords i U).measurable (reflectRecords i V).measurable,
      ihU, ihV]
  | @advance d U ih =>
    let a := q (d+1)
    let b := q d
    let κ (A : CascadeRow (D.N+1)) := advanceKernel A q U g
    let := advanceKernel_sfinite R q U g x
    let := advanceKernel_sfinite S q U g (mapSite i Neg.neg x)
    have : SFinite (freshEdge R g a b x) := by unfold freshEdge; infer_instance
    rw [continuation_advance hR, continuation_advance hS]
    change ((freshEdge R g a b x) ⊗ₘ κ R x).map (Prod.map (wienerReflection i) (reflectRecords i U)) =
      (freshEdge S g a b (mapSite i Neg.neg x)) ⊗ₘ κ S (mapSite i Neg.neg x)
    rw [map_compProd_pair _ (κ R x) (κ S (mapSite i Neg.neg x))
      (wienerReflection i).measurable (reflectRecords i U).measurable, columnFresh_reflection D θ hS]
    have hEdge := (withDensity_absolutelyContinuous _ (rowEdgeDensity R (g,a,b,x))).ae_le
      (edgeField_reflection i R S (fun _ _ => rfl) a x)
    filter_upwards [hEdge] with w hw
    simp only [κ, advanceKernel, Kernel.comap_apply]
    rw [recordKernel_eq (R := R) hR, recordKernel_eq (R := S) hS, hw b]
    exact ih _

private theorem columnRaw_reflection (D : Trial) (θ : Fin D.N → ℝ)
    (hR : AdmissibleRow (columnRow D θ)) (hS : AdmissibleRow (columnRow D (-θ)))
    (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    (rawLaw (columnRow D θ) q T).map (Prod.map id (reflectRecords (Fin.last D.N) T)) =
      rawLaw (columnRow D (-θ)) q T := by
  let R := columnRow D θ
  let S := columnRow D (-θ)
  let e := reflectRecords (Fin.last D.N) T
  let K (A : CascadeRow (D.N+1)) := rowRootRecordKernel A q (rowScheduleKernel A q) T
  have hk (A : CascadeRow (D.N+1)) : IsSFiniteKernel (K A) := by
    let := recordKernel_sfinite A q T
    exact Kernel.IsSFiniteKernel.comap _ _
  let := hk R
  let := hk S
  have : SFinite (rowRoot R) := by unfold rowRoot; infer_instance
  rw [rawLaw_compProd_of_admissible hR, rawLaw_compProd_of_admissible hS]
  change ((rowRoot R) ⊗ₘ K R).map (Prod.map id e) = rowRoot S ⊗ₘ K S
  rw [map_compProd_pair _ (K R) (K S) measurable_id e.measurable,
    Measure.map_id, columnRoot_reflection D θ]
  apply Eventually.of_forall
  intro g
  have hz : mapSite (Fin.last D.N) Neg.neg (0 : Fin (D.N+1) → ℝ) = 0 := by
    ext j
    simp [mapSite]
  change (recordKernel R q T (g, 0)).map e = recordKernel S q T (g, 0)
  rw [recordKernel_eq (R := R) hR, recordKernel_eq (R := S) hS]
  simpa only [hz] using columnContinuation_reflection D θ hR hS q T g 0

private theorem activeRecord_reflection {m : ℕ} (i : Fin m) (z : RowTreeRecord m protectedTree) :
    activeRecord i (reflectRecords i protectedTree z) = activeRecord i z := by
  let σ := spins protectedTree z
  change Paper.spinSign (mapSite i Bool.not σ.1.1 i) *
    Paper.spinSign (mapSite i Bool.not σ.1.2 i) = Paper.spinSign (σ.1.1 i) * Paper.spinSign (σ.1.2 i)
  simp [mapSite]

private theorem retimed_active_even (D : Trial) (p q : Level) (x : Field D.N)
    (hR : AdmissibleRow (columnRow D (fun i => x i)))
    (hS : AdmissibleRow (columnRow D (fun i => -x i))) :
    retimedMoment D p q .active (0, -x) = retimedMoment D p q .active (0, x) := by
  let θ : Fin D.N → ℝ := fun i => x i
  let i := Fin.last D.N
  let e := reflectRecords i protectedTree
  let J : ColumnSample D → ColumnSample D := Prod.map id e
  have hJ : Measurable J := measurable_id.prodMap e.measurable
  have hA : Measurable (columnActive D) := (activeRecord_measurable i).comp measurable_snd
  have hLaw := columnRaw_reflection D θ hR hS (protectedSchedule p q) protectedTree
  simp only [retimedMoment, retimedShiftRow_zero, spinMomentTest]
  change (∫ w, columnActive D w ∂rawLaw (columnRow D (-θ)) (protectedSchedule p q) protectedTree) =
    ∫ w, columnActive D w ∂rawLaw (columnRow D θ) (protectedSchedule p q) protectedTree
  rw [← hLaw, integral_map hJ.aemeasurable hA.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun z => activeRecord_reflection i z.2)

end Reflection

private theorem fderiv_zero_of_even {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → ℝ) (hF : ∀ x, F (-x) = F x) : fderiv ℝ F 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ F 0
  · have hcomp : HasFDerivAt (fun x => F (-x))
        ((fderiv ℝ F 0).comp (-ContinuousLinearMap.id ℝ V)) 0 := by
      have hn : HasFDerivAt (fun x : V => -x) (-ContinuousLinearMap.id ℝ V) 0 :=
        (hasFDerivAt_id (0 : V)).neg
      have hd0 : DifferentiableAt ℝ F (-0) := by simpa using hd
      simpa only [Function.comp_def, neg_zero] using hd0.hasFDerivAt.comp 0 hn
    rw [funext hF] at hcomp
    have he := hd.hasFDerivAt.unique hcomp
    ext x
    have hx := congrArg (fun L : V →L[ℝ] ℝ => L x) he
    change (fderiv ℝ F 0) x = (fderiv ℝ F 0) (-x) at hx
    rw [map_neg] at hx
    change (fderiv ℝ F 0) x = 0
    linarith
  · exact fderiv_zero_of_not_differentiableAt hd

public theorem main : SKUpper.Marked.TrialRowsAdmissibleStatement → SKUpper.RowKernelStatement →
    SKUpper.ColumnHeat.RetimedMomentBaselineV3Statement := by
  intro rows kernels D K tag domain p q hpq
  have hColumn := (rows D K tag domain.2.1 domain.2.2).2
  obtain ⟨hρ₀, hρ₁⟩ := trialTime_interior domain
  have hα := incidentVariance_pos domain.2.1 hρ₁
  refine ⟨-incidentVariance D, incidentVariance D, ⟨neg_lt_zero.mpr hα, hα⟩, ?_, ?_, ?_⟩
  · intro b hb
    exact retimed_zero_factor kernels D p q hpq.2.2 b (retimed_admissible D hρ₀ hα (hColumn 0) b hb.2)
  · apply fderiv_zero_of_even
    intro x
    simp only [retimedNormalizer, retimedShiftRow_zero]
    exact columnNormalizer_reflection D (fun i => x i)
  · apply fderiv_zero_of_even
    intro x
    exact retimed_active_even D p q x (hColumn _) (hColumn _)

end SKUpper.W.K_III_5_retimed_moment_baseline_V3_3abeb63fbfdb
