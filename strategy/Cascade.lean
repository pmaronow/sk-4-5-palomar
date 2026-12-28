module
public import GaussianStep

@[expose] public section

open FourPapersCommon OverlapPaper MeasureTheory ProbabilityTheory Real SpinGlass.AT
namespace SKSharp.Reciprocal
noncomputable section

variable {S I : Type*} [Fintype S] [Fintype I] [Nonempty S]

def cost (V : S → ℝ) (L : ℕ → Direction I S) (d : ℝ)
    (a b c : ℕ → ℝ) (i : ℕ) (H : FiniteStateField S) :=
  gap d (finiteStateGaussianTerminalCascade V a L i H)
    (finiteStateGaussianTerminalCascade V b L i H)
    (finiteStateGaussianTerminalCascade V c L i H)

variable (V : S → ℝ) (L : ℕ → Direction I S)
  {a b c : ℕ → ℝ} {d k K : ℝ}

abbrev schedule (a : ℕ → ℝ) (p j : ℕ) :=
  finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) (p+j)

theorem propagate (h : ∀ i, Compatible d (a i) (b i) (c i)) (hk : 1 ≤ k)
    (p j : ℕ) {f g : FiniteStateField S → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hK : 0 ≤ K) (hF : ∀ y, |f y| ≤ K) (hG : ∀ y, |g y| ≤ K) (hp : ∀ y, 0 < g y)
    (hfg : ∀ y, f y ≤ log (g y) + k * cost V L d a b c p y) (H : FiniteStateField S) :
    (∫ y, f y ∂sourceKernelLaw (schedule V L a p) j H) ≤
      log (∫ y, g y ∂sourceKernelLaw (schedule V L b p) j H) +
      k * cost V L d a b c (p+j) H := by
  have ha := fun i => (h i).aPos.le
  have hb := fun i => (h i).bPos.le
  have hc := fun i => (h i).cPos.le
  have hP : ∀ i, IsMarkovKernel (schedule V L a p i) :=
    fun i => isMarkovKernel_finiteStateGaussianTerminalCascadeKernel V a ha L (p+i)
  have hQ : ∀ i, IsMarkovKernel (schedule V L b p i) :=
    fun i => isMarkovKernel_finiteStateGaussianTerminalCascadeKernel V b hb L (p+i)
  rw [← sourceKernelExpectation_eq_integral _ hP f hf K hF,
      ← sourceKernelExpectation_eq_integral _ hQ g hg K hG]
  induction j generalizing H with
  | zero => exact hfg H
  | succ j ih =>
    have hg0 (y) : 0 < sourceKernelExpectation (schedule V L b p) j g y := by
      rw [sourceKernelExpectation_eq_integral _ hQ g hg K hG]
      let := isMarkovKernel_sourceKernelLaw _ hQ j
      exact positiveMean (source_bounded_integrable _ _ hg K hG) hp
    exact gaussianStep (L (p+j)) H (h (p+j)) hk
      (finiteStateGaussianTerminalCascade_lipschitz V a ha L (p+j))
      (finiteStateGaussianTerminalCascade_lipschitz V b hb L (p+j))
      (finiteStateGaussianTerminalCascade_lipschitz V c hc L (p+j))
      (sourceKernelExpectation_measurable _ f hf j)
      (sourceKernelExpectation_measurable _ g hg j)
      (sourceKernelExpectation_abs_le _ hP f hf K hK hF j)
      (sourceKernelExpectation_abs_le _ hQ g hg K hK hG j) hg0 ih

variable [MeasurableSpace S] [MeasurableSingletonClass S]

private theorem boundedPair {T : Type*} [Fintype T] (f g : T → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ x, |f x| ≤ K) ∧ (∀ x, |g x| ≤ K) := by
  refine ⟨∑ x, (|f x| + |g x|), Finset.sum_nonneg (fun _ _ => by positivity), ?_, ?_⟩
  · exact fun x => (le_add_of_nonneg_right (abs_nonneg (g x))).trans
      (Finset.single_le_sum (f := fun y => |f y| + |g y|) (fun _ _ => by positivity)
        (Finset.mem_univ x))
  · exact fun x => (le_add_of_nonneg_left (abs_nonneg (f x))).trans
      (Finset.single_le_sum (f := fun y => |f y| + |g y|) (fun _ _ => by positivity)
        (Finset.mem_univ x))

private theorem finiteBound {T : Type*} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (P : Measure T) [IsProbabilityMeasure P] (f : T → ℝ) (h : ∀ x, |f x| ≤ K) :
    |∫ x, f x ∂P| ≤ K := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa using (integral_mono (Integrable.of_finite (f := fun x => |f x|) (μ := P))
    (integrable_const _) h)

omit [Nonempty S] in
private theorem finiteJensen (P : Measure S) [IsProbabilityMeasure P] (f g : S → ℝ)
    (hp : ∀ x, 0 < g x) (h : ∀ x, f x ≤ log (g x)) :
    (∫ x, f x ∂P) ≤ log (∫ x, g x ∂P) := by
  let G := ∫ x, g x ∂P
  have hG : 0 < G := positiveMean Integrable.of_finite hp
  have hi : ∀ x, f x ≤ g x / G - 1 + log G := by
    intro x
    have h' := log_le_sub_one_of_pos (div_pos (hp x) hG)
    rw [log_div (hp x).ne' hG.ne'] at h'
    linarith only [h x,h']
  have hu := integral_mono (μ := P) (f := f) (g := fun x => g x / G - 1 + log G)
    Integrable.of_finite Integrable.of_finite hi
  rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_div,
      show (∫ x, g x ∂P) = G from rfl, div_self hG.ne'] at hu
  simpa only [integral_const, probReal_univ, one_smul, sub_self, zero_add] using hu

theorem continuation (h : ∀ i, Compatible d (a i) (b i) (c i))
    (p : ℕ) (H : FiniteStateField S) (f g : S → ℝ) (hp : ∀ x, 0 < g x)
    (hfg : ∀ x, f x ≤ log (g x)) :
    (∫ x, f x ∂finiteStateCascadeGibbsKernel V a L p H) ≤
      log (∫ x, g x ∂finiteStateCascadeGibbsKernel V b L p H) + cost V L d a b c p H := by
  let := isMarkovKernel_finiteStateGibbsKernel V
  let := isMarkovKernel_finiteStateCascadeFieldKernel V a (fun i => (h i).aPos.le) L p
  let := isMarkovKernel_finiteStateCascadeFieldKernel V b (fun i => (h i).bPos.le) L p
  obtain ⟨K,hK,hF,hG⟩ := boundedPair f g
  let R := finiteStateGibbsKernel V
  have h₀ (u : S → ℝ) : Measurable (fun y => ∫ x, u x ∂(R y)) :=
    (measurable_of_finite u).stronglyMeasurable.integral_kernel.measurable
  have hx := propagate V L h le_rfl 0 p (h₀ f) (h₀ g) hK
    (fun y => finiteBound (R y) f hF) (fun y => finiteBound (R y) g hG)
    (fun _ => positiveMean Integrable.of_finite hp)
    (fun y => by
      simpa only [cost, gap, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
        sub_self, mul_zero, add_zero] using finiteJensen (R y) f g hp hfg) H
  unfold finiteStateCascadeGibbsKernel
  rw [Kernel.integral_comp Integrable.of_finite, Kernel.integral_comp Integrable.of_finite]
  have h0 (u) : schedule V L u 0 = finiteStateGaussianCascadeKernel u L (gtStateLogPartition V) := by
    funext i
    simp only [schedule, zero_add]
  rw [h0, h0, zero_add, one_mul] at hx
  exact hx

omit [Nonempty S] in
private theorem twoCopies (P Q : Measure S) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (D : ℝ)
    (hc : ∀ f g : S → ℝ, (∀ x, 0 < g x) → (∀ x, f x ≤ log (g x)) →
      (∫ x, f x ∂P) ≤ log (∫ x, g x ∂Q) + D)
    (f g : S × S → ℝ) (hp : ∀ x, 0 < g x) (hfg : ∀ x, f x ≤ log (g x)) :
    (∫ z, f z ∂P.prod P) ≤ log (∫ z, g z ∂Q.prod Q) + 2*D := by
  have hu := hc (fun x => (∫ y, f (x,y) ∂P) - D) (fun x => ∫ y, g (x,y) ∂Q)
    (fun x => positiveMean Integrable.of_finite (fun y => hp (x,y))) fun x =>
      sub_le_iff_le_add.mpr (hc (fun y => f (x,y)) (fun y => g (x,y))
        (fun _ => hp _) (fun _ => hfg _))
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul] at hu
  rw [integral_prod _ Integrable.of_finite, integral_prod _ Integrable.of_finite]
  linarith only [hu]

theorem split (h : ∀ i, Compatible d (a i) (b i) (c i))
    (p j : ℕ) (H : FiniteStateField S) (f g : S × S → ℝ)
    (hp : ∀ x, 0 < g x) (hfg : ∀ x, f x ≤ log (g x)) :
    (∫ z, f z ∂finiteStateCascadeSplitLaw V a L p j H) ≤
      log (∫ z, g z ∂finiteStateCascadeSplitLaw V b L p j H) +
      2 * cost V L d a b c (p+j) H := by
  have ha := fun i => (h i).aPos.le
  have hb := fun i => (h i).bPos.le
  let := isMarkovKernel_finiteStateCascadeGibbsKernel V a ha L p
  let := isMarkovKernel_finiteStateCascadeGibbsKernel V b hb L p
  let := isMarkovKernel_sourceKernelLaw (schedule V L a p)
    (fun i => isMarkovKernel_finiteStateGaussianTerminalCascadeKernel V a ha L (p+i)) j
  let := isMarkovKernel_sourceKernelLaw (schedule V L b p)
    (fun i => isMarkovKernel_finiteStateGaussianTerminalCascadeKernel V b hb L (p+i)) j
  let P := finiteStateCascadeGibbsKernel V a L p
  let Q := finiteStateCascadeGibbsKernel V b L p
  obtain ⟨K,hK,hF,hG⟩ := boundedPair f g
  have hf : Measurable (fun H => ∫ z, f z ∂(P ×ₖ P) H) :=
    (measurable_of_finite f).stronglyMeasurable.integral_kernel.measurable
  have hg : Measurable (fun H => ∫ z, g z ∂(Q ×ₖ Q) H) :=
    (measurable_of_finite g).stronglyMeasurable.integral_kernel.measurable
  have hfg' (y) : (∫ z, f z ∂(P ×ₖ P) y) ≤
      log (∫ z, g z ∂(Q ×ₖ Q) y) + 2 * cost V L d a b c p y := by
    rw [Kernel.prod_apply, Kernel.prod_apply]
    exact twoCopies (P y) (Q y) _ (continuation V L h p y) f g hp hfg
  rw [finiteStateCascadeSplitLaw,finiteStateCascadeSplitLaw,
    Measure.comp_eq_comp_const_apply, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp Integrable.of_finite, Kernel.integral_comp Integrable.of_finite]
  exact propagate V L h (by norm_num : (1:ℝ) ≤ 2) p j hf hg hK
    (fun _ => finiteBound _ f hF) (fun _ => finiteBound _ g hG)
    (fun _ => positiveMean Integrable.of_finite hp) hfg' H

end
end SKSharp.Reciprocal
