module
public import EnergyQuadratic

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def historyEnergy (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ)
    (p : FiniteHistory (VectorState n) (k+2) × Configuration n) : ℝ :=
  (∑ i, vectorPosteriorFeatureWeight s a i * (κ (vectorProfileAtom s i))^2 *
    vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) p.2
      (p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)))) / (n:ℝ)^2

theorem measurable_historyEnergy (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ) :
    Measurable (historyEnergy (n := n) s β t a κ) := by
  unfold historyEnergy
  refine (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_).div_const _
  apply measurable_from_prod_countable_left
  intro σ
  exact ((continuous_vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) σ).comp
    (continuous_apply (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)))).measurable

theorem historyEnergy_euclidean (s : RSBScheme k) (β t a : ℝ) (κ : Paper.Overlap → ℝ)
    (p : VectorGaussianSpace n k × Configuration n) :
    historyEnergy s β t a κ (vectorEuclideanJointMap s β t p) =
      vectorWeightedHessianEnergy s β t a (fun q => κ (projIcc 0 1 zero_le_one q)) p.2 p.1 := by
  unfold historyEnergy vectorWeightedHessianEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (vectorEuclideanJointMap s β t p).1
      (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)) =
      vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) p.1 :=
    (vectorEuclideanStateLinear_apply s β t (vectorPosteriorFeatureTime i) p.1).symm
  rw [h]
  congr 2
  unfold vectorPosteriorFeatureKernel
  change (κ (vectorProfileAtom s i))^2 = (κ (projIcc 0 1 zero_le_one
    (vectorProfileAtom s i : ℝ)))^2
  rw [projIcc_of_mem zero_le_one (vectorProfileAtom s i).property]

def finiteMarkedEnergy (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : VectorDisorderBrownianSample n × Configuration n) : ℝ :=
  let u := vectorFiniteState s β t ht (q:ℝ).toNNReal p.1
  quadratic (vectorFiniteTailHessian s β t q p.1.1 u)
    (spinVector p.2 - vectorFiniteTailGradient s β t q p.1.1 u)

theorem measurable_uncurry_finiteMarkedEnergy (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1) :
    Measurable (fun x : Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n) =>
      finiteMarkedEnergy s β t ht x.1 x.2) := by
  let Ω := Paper.Overlap × (VectorDisorderBrownianSample n × Configuration n)
  let q := fun x : Ω => x.1
  let p := fun x : Ω => x.2.1.1
  let σ := fun x : Ω => x.2.2
  let X := fun x : Ω => vectorFiniteState s β t ht (q x : ℝ).toNNReal x.2.1
  have hq : Measurable q := measurable_fst
  have hp : Measurable p := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have hσ : Measurable σ := measurable_snd.comp measurable_snd
  let Y : Ω → ℝ≥0 × VectorDisorderBrownianSample n := fun x => ((q x:ℝ).toNNReal,x.2.1)
  have hY₁ : Measurable (fun x : Ω => (q x:ℝ).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_subtype_coe.comp hq)
  have hY₂ : Measurable (fun x : Ω => x.2.1) := measurable_fst.comp measurable_snd
  have hY : Measurable Y := hY₁.prodMk hY₂
  have hX0 : Measurable (Function.uncurry (vectorFiniteState (n := n) s β t ht) ∘ Y) :=
    (measurable_uncurry_vectorFiniteState s β t ht).comp hY
  have hX : Measurable X := by
    simpa only [Function.uncurry,Function.comp_def,Y,X] using hX0
  let Z := fun x : Ω => (q x,(p x,X x))
  have hZ : Measurable Z := hq.prodMk (hp.prodMk hX)
  let H := fun x : Ω => vectorFiniteTailHessian s β t (q x) (p x) (X x)
  let v := fun x : Ω => spinVector (σ x) - vectorFiniteTailGradient s β t (q x) (p x) (X x)
  have hH (j l : Fin n) : Measurable (fun x => H x (EuclideanSpace.single j 1) l) := by
    let f := fun z : Paper.Overlap × VectorParameter n =>
      vectorFiniteTailHessian s β t z.1 z.2.1 z.2.2 (EuclideanSpace.single j 1) l
    have hf : Measurable f := measurable_vectorFiniteTailHessian_entry s β t j l
    have h : Measurable (f ∘ Z) := hf.comp hZ
    simpa only [Function.comp_def,f,Z,H] using h
  have hG : Measurable (fun x : Ω => vectorFiniteTailGradient s β t (q x) (p x) (X x)) := by
    let f := fun z : Paper.Overlap × VectorParameter n => vectorFiniteTailGradient s β t z.1 z.2.1 z.2.2
    have hf : Measurable f := measurable_vectorFiniteTailGradient s β t
    have h : Measurable (f ∘ Z) := hf.comp hZ
    simpa only [Function.comp_def,f,Z] using h
  have hSpin : Measurable (fun x : Ω => spinVector (σ x)) :=
    (measurable_of_finite spinVector).comp hσ
  have hv : Measurable v := hSpin.sub hG
  change Measurable (fun x : Ω => quadratic (H x) (v x))
  exact measurable_quadratic_entries (H := H) (v := v) hH hv

theorem historyEnergy_finite (s : RSBScheme k) (β t a : ℝ) (ht : t ≤ 1)
    (ha0 : 0 ≤ a) (ha : a ≤ s.m 1) (hq : s.q 1 = 0) (κ : Paper.Overlap → ℝ)
    (p : VectorDisorderBrownianSample n × Configuration n) :
    historyEnergy s β t a κ (vectorFiniteHistory s β t ht (k+2) p.1,p.2) =
      (∫ q, κ q^2 * finiteMarkedEnergy s β t ht q p
        ∂parisiFreeMeasure (Paper.parisiSchemeMeasure s) a) / (n:ℝ)^2 := by
  rw [← vectorProfileFreeMeasure_eq_actual_free s a ha0 ha hq,
    integral_vectorProfileFreeMeasure s a ha]
  unfold historyEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : vectorPosteriorFeatureTime i ≤ k+2 := by
    cases i <;> dsimp [vectorPosteriorFeatureTime] <;> omega
  have he : (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i)).val = vectorPosteriorFeatureTime i := by
    simp only [Fin.ofNat_eq_cast,Fin.val_natCast]
    exact Nat.mod_eq_of_lt (by omega)
  rw [← mul_assoc]
  congr 1
  change vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) p.2
    (vectorFiniteHistory s β t ht (k+2) p.1 (Fin.ofNat (k+3) (vectorPosteriorFeatureTime i))) =
    finiteMarkedEnergy s β t ht ⟨s.q (vectorPosteriorFeatureTime i),s.q_nonneg hi,s.q_le_one hi⟩ p
  unfold vectorFiniteHistory historySample vectorFiniteJointState finiteMarkedEnergy
  simp only [he]
  rw [vectorFiniteTailGradient_at_node s β t _ hi]
  unfold vectorFiniteTailHessian
  rw [vectorTailRecursion_at_node s β t _ hi]
  rfl

theorem finiteMarkedEnergy_bound (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : VectorDisorderBrownianSample n × Configuration n) :
    ‖finiteMarkedEnergy s β t ht q p‖ ≤ 4*(n:ℝ)^2 :=
  norm_quadratic_spin _ _ _ (norm_vectorFiniteTailHessian_le s β t q p.1.1 _)
    (norm_vectorFiniteTailGradient_le s β t q p.1.1 _)

end
end SKSharp.Energy
