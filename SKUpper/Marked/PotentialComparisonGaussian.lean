module
public import SKUpper.Marked.ContinuationDensityLimit
public import QuantitativePaper.VectorInterpolationNoise
public import OverlapPaper.ReplicaSourceGroupBaseline
public import FourPapersCommon.GenericFiniteStateCascadeC1

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper SpinGlass.AT

def rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) : Field m →L[ℝ] Field m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => Real.sqrt (v i : ℝ) * z i)
      map_add' := by
        intro z w
        ext i
        simp [mul_add]
      map_smul' := by
        intro c z
        ext i
        simp [mul_left_comm] }

@[simp] theorem rowGaussianDiagonal_apply {m : ℕ} (v : Fin m → ℝ≥0)
    (z : Field m) (i : Fin m) :
    rowGaussianDiagonal v z i = Real.sqrt (v i : ℝ) * z i := rfl

def rowGaussianEnergy (m : ℕ) : Field m →L[ℝ] FiniteStateField (Configuration m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun σ => ∑ i, x i * Paper.spinSign (σ i))
      map_add' := by
        intro x y
        ext σ
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext σ
        simp [Finset.mul_sum, mul_assoc] }

@[simp] theorem rowGaussianEnergy_apply {m : ℕ} (x : Field m) (σ : Configuration m) :
    rowGaussianEnergy m x σ = ∑ i, x i * Paper.spinSign (σ i) := rfl

private theorem map_rowGaussianDiagonal {m : ℕ} (v : Fin m → ℝ≥0) :
    (stdGaussian (Field m)).map (fun z => WithLp.ofLp (rowGaussianDiagonal v z)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  have hscale (i : Fin m) :
      (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (v i : ℝ) * z) = gaussianReal 0 (v i) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt (v i).coe_nonneg]
  let D : (Fin m → ℝ) → (Fin m → ℝ) := fun z i => Real.sqrt (v i : ℝ) * z i
  have hD : Measurable D := Measurable.of_eval fun i => (measurable_pi_apply i).const_mul _
  change (stdGaussian (Field m)).map (D ∘ WithLp.ofLp) = _
  rw [← Measure.map_map hD (WithLp.measurable_ofLp 2 _), stdGaussian_map_ofLp]
  simpa only [hscale, D] using
    (Measure.pi_map_pi (μ := fun _ : Fin m => gaussianReal 0 1)
      (f := fun i (z : ℝ) => Real.sqrt (v i : ℝ) * z) (fun _ => by fun_prop))

private theorem map_rowWienerIncrement {m : ℕ} (v : Fin m → ℝ≥0) :
    (vectorBrownianMeasure m).map
      (fun w i => Paper.canonicalBrownian (v i) (w i)) =
      Measure.pi (fun i => gaussianReal 0 (v i)) := by
  unfold vectorBrownianMeasure
  rw [Measure.pi_map_pi (fun i => (Paper.measurable_canonicalBrownian (v i)).aemeasurable)]
  simp_rw [(Paper.isBrownianReal_canonicalBrownian.toIsPreBrownianReal.hasLaw_eval _).map_eq]

theorem rowWienerLogAverage_eq_gaussian {m : ℕ} (R : CascadeRow m)
    (a b : Level) (x : Fin m → ℝ) (mass : ℝ) (F : (Fin m → ℝ) → ℝ) (hF : Measurable F) :
    OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
        (fun w => F (edgeField R a x w b)) =
      OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass
        (fun z => F (x + WithLp.ofLp
          (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal) z))) := by
  let v : Fin m → ℝ≥0 := fun i => (R.clock i b - R.clock i a).toNNReal
  let W : VectorBrownianSample m → (Fin m → ℝ) :=
    fun w i => Paper.canonicalBrownian (v i) (w i)
  let G : Field m → (Fin m → ℝ) := fun z => WithLp.ofLp (rowGaussianDiagonal v z)
  have hW : Measurable W :=
    Measurable.of_eval fun i => (Paper.measurable_canonicalBrownian (v i)).comp
      (measurable_pi_apply i)
  have hG : Measurable G :=
    (WithLp.measurable_ofLp 2 _).comp (rowGaussianDiagonal v).continuous.measurable
  have h : Measurable (fun z : Fin m → ℝ => F (x + z)) :=
    hF.comp (measurable_const.add measurable_id)
  change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass (fun w => F (x + W w)) =
    OverlapPaper.sourceLogAverage (stdGaussian (Field m)) mass (fun z => F (x + G z))
  rw [← OverlapPaper.sourceLogAverage_map _ W hW mass _ h, map_rowWienerIncrement,
    ← map_rowGaussianDiagonal, OverlapPaper.sourceLogAverage_map _ G hG mass _ h]

def rowGaussianInput {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Field m →L[ℝ] FiniteStateField (Configuration m) :=
  (rowGaussianEnergy m).comp (rowGaussianDiagonal (fun i => (R.clock i b - R.clock i a).toNNReal))

theorem markedGridPotential_eq_finiteStateGaussianTerminalCascade {m : ℕ}
    (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q j x =
      finiteStateGaussianTerminalCascade (rowEnergy R g 0)
        (fun l => Paper.parisiCDF R.μ (q (l + 1)))
        (fun l => rowGaussianInput R (q (l + 1)) (q l)) j
        (rowGaussianEnergy m (WithLp.toLp 2 x)) := by
  induction j generalizing x with
  | zero =>
    simp [markedGridPotential, finiteStateGaussianTerminalCascade, finiteStateGaussianCascade,
      gtStateLogPartition, gtStatePartition, rowEnergy]
  | succ j ih =>
    let mass := Paper.parisiCDF R.μ (q (j + 1))
    let a := q (j + 1)
    let b := q j
    let F := markedGridPotential R g q j
    change OverlapPaper.sourceLogAverage (vectorBrownianMeasure m) mass
      (fun w => F (edgeField R a x w b)) = _
    rw [rowWienerLogAverage_eq_gaussian R a b x mass F (measurable_markedGridPotential R g q j)]
    unfold finiteStateGaussianTerminalCascade
    rw [finiteStateGaussianCascade]
    unfold finiteStateGaussianStep
    congr 1
    funext z
    dsimp only [F, a, b]
    rw [ih]
    congr 1
    rw [rowGaussianInput, ContinuousLinearMap.comp_apply, ← map_add]
    rfl

end SKUpper.Marked
