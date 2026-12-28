module
public import SKUpper.MarkedAdapters.FiniteProfilePhysicalPairV4
public import SKUpper.MarkedAdapters.FiniteRootOldDisorderLawV4
public import SKUpper.MarkedAdapters.FiniteSplitKernelV4
public import SKUpper.MarkedAdapters.FiniteRootGaussianKernelsV4

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon OverlapPaper SpinGlass.AT

private theorem prefixKernel_congr {A : Type*} [MeasurableSpace A] (Q R : ℕ → Kernel A A)
    (n : ℕ) (h : ∀ j < n, Q j = R j) : sourceKernelLaw Q n = sourceKernelLaw R n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sourceKernelLaw,sourceKernelLaw,ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),h n (Nat.lt_succ_self _)]

theorem independentPair_full_splitLawV4 (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (p k : ℕ) (hroot : q (p+k) = 0)
    (hMass : ∀ j < p+k, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0) (P : SourceTest D 2) :
    rowTestValue D R (independentPairTreeV4 (q p)) P =
      ∫ σ, finiteProfileLabeledTestV4 D (independentPairTreeV4 (q p)) P σ ∂
        finiteStateCascadeSplitLaw (rowEnergy R 0 0) (finiteRootScheduleMass R q (p+k))
          (finiteRootScheduleInput R q (p+k)) p (k+1) 0 := by
  let n := p+k
  let V := rowEnergy R 0 0
  let a := finiteRootScheduleMass R q n
  let L := finiteRootScheduleInput R q n
  let b := fun j => Paper.parisiCDF R.μ (q (j+1))
  let A := fun j => rowGaussianInput R (q (j+1)) (q j)
  let φ := finiteOldDisorderStateV4 R
  let F : SourceSpin D × SourceSpin D → ℝ := finiteProfileLabeledTestV4 D (independentPairTreeV4 (q p)) P
  let K := finiteSplitKernelV4 V a L p k
  let Q := finiteStateGaussianCascadeKernel a L (gtStateLogPartition V) n
  have ha (j : ℕ) : 0 ≤ a j := by
    simp only [a,finiteRootScheduleMass]
    split
    · exact Paper.parisiCDF_nonneg _ _
    · exact hr.1.1.le
  have hG : finiteStateCascadeGibbsKernel V a L p = finiteStateCascadeGibbsKernel V b A p := by
    unfold finiteStateCascadeGibbsKernel finiteStateCascadeFieldKernel
    rw [prefixKernel_congr _ _ p (fun j hj => finiteRootSchedule_fieldKernel R q n j (by dsimp [n]; omega))]
  have small := finiteSplitKernel_congrV4 V a b L A p k hG
    (fun j hj => finiteRootSchedule_fieldKernel R q n (p+j) (Nat.add_lt_add_left hj _))
  have cond (g) : finiteStateCascadeSplitLaw (rowEnergy R g 0) b A p k (finiteProfileField 0) =
      K (φ g) := by
    rw [rowEnergy_eq_oldStateV4, ←finiteSplitKernelV4_apply,
      finiteSplitKernel_terminal_addV4 V (φ g) b (fun _ => Paper.parisiCDF_nonneg _ _) A,
      Kernel.comap_apply]
    rw [show finiteProfileField (0 : Fin ((D.N-1)+2) → ℝ) = 0 by simp [finiteProfileField],zero_add,←small]
  have hQ : (rowRoot R).map φ = Q 0 := by
    rw [show Q = _ from finiteRootSchedule_oldKernel R q n,
      finiteStateGaussianStepKernel_apply _ _ _ (finiteStateGaussianTerminalCascade_lipschitz V b
        (fun _ => Paper.parisiCDF_nonneg _ _) A n).continuous.measurable]
    exact finiteProfile_oldDisorderRootLawV4 R hr q hq h0 n hroot hMass
  have : IsMarkovKernel K := ⟨fun H => isProbabilityMeasure_finiteStateCascadeSplitLaw V a ha L p k H⟩
  have : IsMarkovKernel Q := isMarkovKernel_finiteStateGaussianTerminalCascadeKernel V a ha L n
  have hF : Measurable F := Measurable.of_discrete
  rw [independentPair_root_splitLawV4 D R hr q h0 hq p k hroot hMass P, ← finiteSplitKernelV4_apply,
    finiteSplitKernelV4_succ]
  change _ = ∫ σ, F σ ∂(K ∘ₖ Q) 0
  rw [Kernel.integral_comp (f := F) (κ := Q) (η := K) (a := 0) Integrable.of_finite, ← hQ, integral_map (measurable_finiteOldDisorderStateV4 R).aemeasurable
    (hF.stronglyMeasurable.integral_kernel (κ := K)).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun g => congrArg (fun μ => ∫ σ, F σ ∂μ) (cond g))

end SKUpper.Marked
