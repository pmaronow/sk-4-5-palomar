module
public import SKUpper.MarkedAdapters.FiniteProfileRegularityV4
public import SKUpper.MarkedAdapters.SourceFiniteCovarianceV3
public import SKUpper.MarkedAdapters.FiniteGaussianRootReflectionV4
public import SKUpper.MarkedAdapters.EvenAmplitudeC2V4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical NNReal

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

def incidentDirectionVarianceV4 (D : Trial) (color : Fin 2)
    (e : Edge ((D.N-1)+2)) : ℝ :=
  if e.val.1.val < D.N-1 ∧ e.val.2 = probeSite D color then
    incidentVariance D / ((D.N-1 : ℕ) : ℝ) else 0

def sourceIncidentGaussianDirectionV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2) :=
  rowBondGaussianInput { twoProbeRow D ζ with bondVar := incidentDirectionVarianceV4 D color }

private theorem sourceAxis_bondVar_zero_selectedV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (e : Edge ((D.N-1)+2)) (he : e.val.1.val < D.N-1 ∧ e.val.2 = probeSite D color) :
    (twoProbeRow D (sourceAxis ζ color 0)).bondVar e = 0 := by
  have hval : e.val.2.val = D.N-1+color.val := by rw [he.2]; rfl
  have hrest : ¬ e.val.2.val < D.N-1 := by omega
  change (if e.val.2.val < D.N-1 then D.β^2 * oldTime D / (D.N:ℝ)
    else if e.val.1.val < D.N-1 then
      (if e.val.2.val = D.N-1 then (sourceAxis ζ color 0 0 : ℝ) else (sourceAxis ζ color 0 1 : ℝ)) *
        incidentVariance D / ((D.N-1 : ℕ) : ℝ) else 0) = 0
  fin_cases color
  · simp [hrest,he.1,hval,sourceAxis,sourceParameter]
  · simp [hrest,he.1,hval,sourceAxis,sourceParameter,show D.N - 1 + 1 ≠ D.N - 1 by omega]

private theorem sourceAxis_bondVar_eq_sumV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (e : Edge ((D.N-1)+2)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (twoProbeRow D (sourceAxis ζ color x)).bondVar e =
      (twoProbeRow D (sourceAxis ζ color 0)).bondVar e + x * incidentDirectionVarianceV4 D color e := by
  have h := NumeratorCovariance.axis_bondVar_sub D ζ color hx e
  have h₀ := NumeratorCovariance.axis_bondVar_sub D ζ color (left_mem_Icc.mpr zero_le_one) e
  unfold incidentDirectionVarianceV4
  by_cases he : e.val.1.val < D.N-1 ∧ e.val.2 = probeSite D color
  · simp only [ite_eq_left he] at h h₀ ⊢
    linear_combination h - h₀
  · simp only [ite_eq_right he] at h h₀ ⊢
    linarith

private theorem sourceAxis_bondGaussian_eq_smul_directionV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color x)) =
      rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color 0)) +
        Real.sqrt x • sourceIncidentGaussianDirectionV4 D ζ color := by
  have hSqrt (e : Edge ((D.N-1)+2)) :
      Real.sqrt ((twoProbeRow D (sourceAxis ζ color x)).bondVar e) =
        Real.sqrt ((twoProbeRow D (sourceAxis ζ color 0)).bondVar e) +
          Real.sqrt x * Real.sqrt (incidentDirectionVarianceV4 D color e) := by
    rw [sourceAxis_bondVar_eq_sumV4 D ζ color e hx]
    by_cases he : e.val.1.val < D.N-1 ∧ e.val.2 = probeSite D color
    · rw [sourceAxis_bondVar_zero_selectedV4 D ζ color e he,zero_add,Real.sqrt_zero,zero_add,Real.sqrt_mul hx.1]
    · simp [incidentDirectionVarianceV4,he]
  apply ContinuousLinearMap.ext
  intro g
  ext σ
  simp only [add_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, sourceIncidentGaussianDirectionV4, rowBondGaussianInput_apply, hSqrt]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem sourceIncidentGaussianDirection_separatedV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (e : Edge ((D.N-1)+2)) :
    rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color 0)) (EuclideanSpace.single e 1) = 0 ∨
      sourceIncidentGaussianDirectionV4 D ζ color (EuclideanSpace.single e 1) = 0 := by
  have hzero (R : CascadeRow ((D.N-1)+2)) (h : R.bondVar e = 0) :
      rowBondGaussianInput R (EuclideanSpace.single e 1) = 0 := by
    ext σ
    simp only [rowBondGaussianInput_apply, PiLp.zero_apply]
    apply Finset.sum_eq_zero
    intro f _
    by_cases hef : f = e
    · subst f
      simp [h]
    · simp [hef]
  by_cases he : e.val.1.val < D.N-1 ∧ e.val.2 = probeSite D color
  · exact Or.inl (hzero _ (sourceAxis_bondVar_zero_selectedV4 D ζ color e he))
  · exact Or.inr (hzero _ (by simp [incidentDirectionVarianceV4,he]))

def sourceSignedFieldMapV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (t : ℝ) :
    FiniteStateGaussianInput (Fin ((D.N-1)+2)) →L[ℝ] FiniteStateField (SourceSpin D) :=
  let Δ := fun x i => (twoProbeRow D (sourceAxis ζ color x)).clock i b -
    (twoProbeRow D (sourceAxis ζ color x)).clock i a
  (rowGaussianEnergy _).comp (rowGaussianDiagonal
    (fun i => ((1-t^2)*Δ 0 i + t^2*Δ 1 i).toNNReal))

private theorem sourceSignedFieldMap_sqrtV4 (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    sourceSignedFieldMapV4 D ζ color a b (Real.sqrt x) =
      rowGaussianInput (twoProbeRow D (sourceAxis ζ color x)) a b := by
  let Δ := fun y i => (twoProbeRow D (sourceAxis ζ color y)).clock i b -
    (twoProbeRow D (sourceAxis ζ color y)).clock i a
  have he :
      (fun i => ((1-(Real.sqrt x)^2)*Δ 0 i + (Real.sqrt x)^2*Δ 1 i).toNNReal) =
        (fun i => (Δ x i).toNNReal) := by
    funext i
    rw [Real.sq_sqrt hx.1]
    congr 1
    dsimp [Δ]
    rw [sourceAxis_clock_affineV3 D ζ color hx i b,sourceAxis_clock_affineV3 D ζ color hx i a]
    ring
  exact congrArg (fun v => (rowGaussianEnergy _).comp (rowGaussianDiagonal v)) he

def finiteProfileGaussianSignedAtomV4 (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D) (t : ℝ) : ℝ :=
  let R₀ := (sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color 0)) j
  finiteGaussianSpinNumeratorV4 (rowEnergy R₀ 0 0)
    (fun i => Paper.parisiCDF R₀.μ (G.level (i+1)))
    (fun i => sourceSignedFieldMapV4 D ζ color (G.level (i+1)) (G.level i) t)
    R₀.s G.tree (rowBondGaussianInput R₀ + t • sourceIncidentGaussianDirectionV4 D ζ color)
    (finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ))

theorem finiteProfileGaussianAtom_eq_signedV4 (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D) :
    EqOn (finiteProfileGaussianAtomV4 D H G ζ color j σ)
      (fun x => finiteProfileGaussianSignedAtomV4 D H G ζ color j σ (Real.sqrt x)) (Icc 0 1) := by
  intro x hx
  unfold finiteProfileGaussianAtomV4 finiteProfileGaussianSignedAtomV4
  simp only [sourceSignedFieldMap_sqrtV4 _ _ _ _ _ hx]
  have hV : rowEnergy ((sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color x)) j) 0 0 =
      rowEnergy ((sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color 0)) j) 0 0 := by
    funext τ
    simp [RetainedMesh.row,twoProbeRow,rowEnergy]
  have hB (y : ℝ) : rowBondGaussianInput ((sourceMesh H.original).row
      (twoProbeRow D (sourceAxis ζ color y)) j) =
      rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color y)) := rfl
  rw [hV,hB,hB,sourceAxis_bondGaussian_eq_smul_directionV4 D ζ color hx]
  rfl

theorem finiteProfileGaussianSignedAtom_evenV4 (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D) (t : ℝ) :
    finiteProfileGaussianSignedAtomV4 D H G ζ color j σ (-t) =
      finiteProfileGaussianSignedAtomV4 D H G ζ color j σ t := by
  let R := (sourceMesh H.original).row (twoProbeRow D (sourceAxis ζ color 0)) j
  let V := rowEnergy R 0 0
  let a := fun i => Paper.parisiCDF R.μ (G.level (i+1))
  let L := fun u i => sourceSignedFieldMapV4 D ζ color (G.level (i+1)) (G.level i) u
  let B := rowBondGaussianInput (twoProbeRow D (sourceAxis ζ color 0))
  let I := sourceIncidentGaussianDirectionV4 D ζ color
  let P := finiteProfileLabeledTestV4 D G (sourceSpinAtomV4 D σ)
  have hL (x : ℝ) : L (-x) = L x := by
    funext i
    simp [L,sourceSignedFieldMapV4]
  have hP : Measurable P :=
    (show Measurable (sourceSpinAtomV4 D σ) from Measurable.of_discrete).comp
      (Measurable.of_eval fun i => FiniteCascadeGenealogy.measurable_eval G.tree.asGenealogy
        (genealogySpinAddress G.tree (G.labels i)))
  change finiteGaussianSpinNumeratorV4 V a (L (-t)) R.s G.tree (B + (-t) • I) P =
    finiteGaussianSpinNumeratorV4 V a (L t) R.s G.tree (B + t • I) P
  exact finiteGaussianSpinNumeratorV4_even_disjoint_root V a (fun i => Paper.parisiCDF_nonneg _ _)
    L hL R.s G.tree B I (sourceIncidentGaussianDirection_separatedV4 D ζ color) P hP t

theorem finiteProfileGaussianAtom_of_signedC2V4 (D : Trial) {k : ℕ} (H : HistoryTree k) (G : OriginalTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ) (σ : Fin k → SourceSpin D)
    (r : ℝ) (hr : 1 < r)
    (smooth : ContDiffOn ℝ 2 (finiteProfileGaussianSignedAtomV4 D H G ζ color j σ) (Ioo (-r) r)) :
    let f := finiteProfileGaussianAtomV4 D H G ζ color j σ
    DifferentiableOn ℝ f (Ioo 0 1) ∧ ContinuousOn f (Icc 0 1) ∧
      ∃ slope : ℝ → ℝ, ContinuousOn slope (Icc 0 1) ∧ EqOn slope (deriv f) (Ioo 0 1) := by
  obtain ⟨S,hS,hWithin,_,hOpen⟩ := radialC1_of_localEvenC2V4 _ _ r hr smooth
    (fun t _ => finiteProfileGaussianSignedAtom_evenV4 D H G ζ color j σ t)
    (finiteProfileGaussianAtom_eq_signedV4 D H G ζ color j σ)
  exact ⟨fun x hx => (hOpen x hx).differentiableAt.differentiableWithinAt,
    fun x hx => (hWithin x hx).continuousWithinAt, S,hS,fun x hx => (hOpen x hx).deriv.symm⟩

end SKUpper.Marked
