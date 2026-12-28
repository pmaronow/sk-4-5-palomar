module
public import SKUpper.Definitions.Local.VI.RowStrictSquare
public import SKUpper.Marked.ComparisonRootGrid
public import QuantitativeFollowup.AnisotropicFiniteMeasureAgreement
public import QuantitativePaper.VectorBrownianIncrements

public section

noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass.Targets
open scoped BigOperators NNReal

namespace SKUpper

private def restEdgeEmbedding (n : ℕ) : Edge n ↪ AnisotropicCouplingIndex n where
  toFun e := ⟨e.val, e.property.le⟩
  inj' := by
    intro e f h
    exact Subtype.ext (congrArg (fun z : AnisotropicCouplingIndex n => z.val) h)

private theorem stableRestRowEnergy_eq (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (g : AnisotropicDisorder (stableRestSize D)) (x : Fin (stableRestSize D) → ℝ)
    (σ : Configuration (stableRestSize D)) :
    rowEnergy (stableRestRestartRow D) (fun e => g (restEdgeEmbedding _ e)) x σ =
      anisotropicHamiltonian (stableRestRow D ht) g (WithLp.toLp 2 x) σ := by
  have hsize : stableRestSize D + 1 = D.N := by
    change D.N - 1 + 1 = D.N
    have := D.positiveSize
    omega
  have htime : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hcoeff : Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) =
      followupCavityRestCoupling (stableRestSize D) D.β D.ρ := by
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) htime), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq D.positiveBeta.le]
    simp [followupCavityRestCoupling, oldTime, ← Nat.cast_succ, hsize]
  let term := fun e : AnisotropicCouplingIndex (stableRestSize D) =>
    (stableRestRow D ht).coupling e * g e * Paper.spinSign (σ e.val.1) *
      Paper.spinSign (σ e.val.2)
  have hsum : (∑ e, term e) = ∑ e : Edge (stableRestSize D),
      term (restEdgeEmbedding _ e) := by
    rw [← Finset.sum_map]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro e _ he
    have heq : e.val.1 = e.val.2 := by
      by_contra hne
      exact he (Finset.mem_map.mpr
        ⟨⟨e.val, lt_of_le_of_ne e.property hne⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    simp [term, stableRestRow, followupCavityRestSpinModel, heq]
  unfold rowEnergy anisotropicHamiltonian
  rw [hsum, add_comm]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro e _
  have heq : (stableRestRow D ht).coupling (restEdgeEmbedding _ e) =
      followupCavityRestCoupling (stableRestSize D) D.β D.ρ := by
    change (if e.val.1 = e.val.2 then 0 else _) = _
    rw [ite_eq_right (ne_of_lt e.property)]
  simp only [stableRestRestartRow, hcoeff, add_zero, term, heq]
  rfl

private theorem map_vectorBrownian_fieldIncrementLaw (n : ℕ) (v : ℝ≥0) :
    (vectorBrownianMeasure n).map (vectorBrownian v) = fieldIncrementLaw n v := by
  let f := fun w : Paper.BrownianSample => Paper.canonicalBrownian v w
  have hm : Measurable f := Paper.measurable_canonicalBrownian v
  have hf : Paper.canonicalBrownianMeasure.map f = gaussianReal 0 v := by
    simpa [f] using (FRSB.hasLaw_scaledBrownian 1 v).map_eq
  have hp := Measure.pi_map_pi
    (μ := fun _ : Fin n => Paper.canonicalBrownianMeasure)
    (f := fun _ => f) (fun _ => hm.aemeasurable)
  simp only [hf] at hp
  rw [fieldIncrementLaw_eq_pi]
  change (Measure.pi (fun _ : Fin n => Paper.canonicalBrownianMeasure)).map
    (WithLp.toLp 2 ∘ (fun (w : VectorBrownianSample n) i => f (w i))) = _
  rw [← hp]
  have hg : Measurable (fun (w : VectorBrownianSample n) (i : Fin n) => f (w i)) :=
    Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  exact (Measure.map_map (WithLp.measurable_toLp 2 _) hg).symm

private theorem integral_vectorBrownian_eq_fieldGaussian {n : ℕ} (v : ℝ) (hv : 0 ≤ v)
    (f : Field n → ℝ) (hf : Continuous f) :
    (∫ w, f (vectorBrownian v.toNNReal w) ∂vectorBrownianMeasure n) =
      ∫ z, f (Real.sqrt v • z) ∂fieldGaussian n := by
  rw [← integral_map (measurable_vectorBrownian (n := n) v.toNNReal).aemeasurable
    hf.aestronglyMeasurable, map_vectorBrownian_fieldIncrementLaw, fieldIncrementLaw,
    integral_map (by fun_prop : Measurable
      (fun z : Field n => Real.sqrt (v.toNNReal : ℝ) • z)).aemeasurable
      hf.aestronglyMeasurable, Real.coe_toNNReal _ hv]

private theorem stableRestHeat_eq (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (g : AnisotropicDisorder (stableRestSize D)) (a b : Level) (hab : a ≤ b)
    (x : Fin (stableRestSize D) → ℝ) (m : ℝ)
    (f : AnisotropicParameter (stableRestSize D) → ℝ) (hf : Continuous f) :
    (let F := fun w => f (anisotropicParameterPoint g
        (WithLp.toLp 2 (edgeField (stableRestRestartRow D) a x w b)))
      if m = 0 then ∫ w, F w ∂vectorBrownianMeasure (stableRestSize D)
      else Real.log (∫ w, Real.exp (m * F w) ∂vectorBrownianMeasure (stableRestSize D)) / m) =
    gaussianShiftColeHopf (Real.sqrt ((b : ℝ) - (a : ℝ)) •
      anisotropicUnitInput (stableRestRow D ht)) m f (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  let n := stableRestSize D
  let c := fieldSpeed D.β D.ρ
  let v := c * ((b : ℝ) - (a : ℝ))
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hv : 0 ≤ v := mul_nonneg hc (sub_nonneg.mpr hab)
  have hfield (w : VectorBrownianSample n) :
      WithLp.toLp 2 (edgeField (stableRestRestartRow D) a x w b) =
        WithLp.toLp 2 x + vectorBrownian v.toNNReal w := by
    ext i
    change x i + Paper.canonicalBrownian (c * (b : ℝ) - c * (a : ℝ)).toNNReal (w i) =
      x i + Paper.canonicalBrownian v.toNNReal (w i)
    rw [show c * (b : ℝ) - c * (a : ℝ) = v by dsimp [v]; ring]
  have hadd (y : Field n) : anisotropicParameterPoint g (WithLp.toLp 2 x + y) =
      anisotropicParameterPoint g (WithLp.toLp 2 x) + anisotropicFieldInjection n y := by
    ext i
    cases i <;> simp [anisotropicFieldInjection_apply, anisotropicParameterPoint]
  have hinput (z : Field n) :
      anisotropicFieldInjection n (Real.sqrt v • z) =
        (Real.sqrt ((b : ℝ) - (a : ℝ)) • anisotropicUnitInput (stableRestRow D ht)) z := by
    simp only [smul_apply, anisotropicUnitInput,
      ContinuousLinearMap.comp_apply, ← map_smul]
    congr 1
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, anisotropicNoiseMap_apply]
    have hvar : (stableRestRow D ht).variance i = c := rfl
    rw [hvar, show v = ((b : ℝ) - (a : ℝ)) * c by dsimp [v]; ring,
      Real.sqrt_mul (sub_nonneg.mpr hab)]
    ring
  let P := anisotropicParameterPoint g (WithLp.toLp 2 x)
  let F := fun z : Field n => f (P + anisotropicFieldInjection n z)
  have hF : Continuous F := hf.comp (continuous_const.add (anisotropicFieldInjection n).continuous)
  dsimp only
  simp_rw [hfield, hadd]
  unfold gaussianShiftColeHopf gaussianShiftAverage gaussianShiftPartition
  by_cases hm : m = 0
  · simp only [ite_eq_left hm]
    change (∫ w, F (vectorBrownian v.toNNReal w) ∂vectorBrownianMeasure n) = _
    rw [integral_vectorBrownian_eq_fieldGaussian v hv F hF]
    simp only [F, P, hinput]
    rfl
  · simp only [ite_eq_right hm]
    change Real.log (∫ w, Real.exp (m * F (vectorBrownian v.toNNReal w))
      ∂vectorBrownianMeasure n) / m = _
    rw [integral_vectorBrownian_eq_fieldGaussian v hv (fun y => Real.exp (m * F y))
      (Real.continuous_exp.comp (continuous_const.mul hF))]
    simp only [F, P, hinput]
    rfl

private theorem restGridOrder (a : Level) (k j : ℕ) :
    rowGridLevel a k (j + 1) ≤ rowGridLevel a k j := by
  unfold rowGridLevel
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ j) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

theorem stableRestGridPotential_eq_tailScheme (D : Trial) (ht : D.ρ ∈ Ioc (0 : ℝ) 1)
    (g : AnisotropicDisorder (stableRestSize D)) (a : Level) (k j l : ℕ) (s : RSBScheme l)
    (hj : j ≤ k) (hk : k ≤ l + 1)
    (hq : ∀ i ≤ k, s.q (l + 1 - i) = (rowGridLevel a k i : ℝ))
    (hm : ∀ i < k, s.m (l - i) = Paper.parisiCDF D.profile.val (rowGridLevel a k (i + 1)))
    (x : Fin (stableRestSize D) → ℝ) :
    gridPotential (stableRestRestartRow D) (fun e => g ⟨e.val, e.property.le⟩) a k j x =
      anisotropicFinitePotential (stableRestRow D ht) s (j+1)
        (anisotropicParameterPoint g (WithLp.toLp 2 x)) := by
  induction j generalizing x with
  | zero =>
    have ht₁ : s.q (l+1) = 1 := by simpa [rowGridLevel] using hq 0 (Nat.zero_le k)
    have hzero : anisotropicSchemeInput (stableRestRow D ht) s 0 = 0 := by
      unfold anisotropicSchemeInput
      rw [Nat.sub_zero, Nat.sub_zero, s.q_top, ht₁, sub_self, Real.sqrt_zero]
      ext z i
      simp
    rw [anisotropicFinitePotential_gaussianShiftColeHopf, hzero,
      gaussianShiftColeHopf_zero_input, anisotropicFinitePotential_terminal_softmax]
    simp only [gridPotential, finiteLinearSoftmax, finiteLinearPartition, anisotropicTerminalLinear_apply]
    simp_rw [← stableRestRowEnergy_eq D ht]
    rfl
  | succ j ih =>
    let u := rowGridLevel a k (j+1)
    let v := rowGridLevel a k j
    let mass := Paper.parisiCDF D.profile.val u
    let F := anisotropicFinitePotential (stableRestRow D ht) s (j+1)
    have hF := (anisotropicFinitePotential_lipschitz (stableRestRow D ht) s (j+1)).continuous
    have hrec : gridPotential (stableRestRestartRow D) (fun e => g ⟨e.val,e.property.le⟩)
          a k (j+1) x =
        (let f := fun w => gridPotential (stableRestRestartRow D)
          (fun e => g ⟨e.val,e.property.le⟩) a k j (edgeField (stableRestRestartRow D) u x w v)
         if mass = 0 then ∫ w, f w ∂vectorBrownianMeasure (stableRestSize D)
         else Real.log (∫ w, Real.exp (mass * f w) ∂vectorBrownianMeasure (stableRestSize D)) / mass) := rfl
    rw [hrec]
    simp_rw [ih (Nat.le_of_succ_le hj)]
    rw [stableRestHeat_eq D ht g u v (restGridOrder a k j) x mass F hF,
      anisotropicFinitePotential_gaussianShiftColeHopf]
    unfold anisotropicSchemeInput anisotropicSchemeMass
    have hq' : s.q (l-j) = (rowGridLevel a k (j+1) : ℝ) := by
      rw [← show l + 1 - (j + 1) = l - j by omega]
      exact hq (j+1) hj
    rw [show l + 2 - (j + 1) = l + 1 - j by omega,
      show l + 1 - (j + 1) = l - j by omega,
      hq j (Nat.le_of_succ_le hj), hq', hm j hj]
    rfl

end SKUpper
