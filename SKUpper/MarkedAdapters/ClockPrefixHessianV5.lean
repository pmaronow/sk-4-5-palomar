module
public import SKUpper.MarkedAdapters.FiniteProfileSplitLawV4
public import FourPapersCommon.FiniteCascadeBinaryFeature
public import FourPapersCommon.FiniteStateCascadePairs

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper
open scoped Classical ContDiff

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.ClockRetained
open FourPapersCommon SpinGlass.AT

def nativePrefixProbePairV5 (D : Trial) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (g : Couplings ((D.N-1)+2))
    (a r : Level) (x : Fin ((D.N-1)+2) → ℝ) : ℝ :=
  ∫ σ, sourceProbeFeature D color σ.1 * sourceProbeFeature D color σ.2
    ∂((rowTerminalFromV3 R r ×ₖ rowTerminalFromV3 R r) ∘ₖ rowFieldEndpointV3 R a r) (g,x)

private theorem finiteProfileField_shift (D : Trial) (color : Fin 2)
    (x : Fin ((D.N-1)+2) → ℝ) (t : ℝ) :
    finiteProfileField (rowFieldPerturbation x (probeSite D color) t) =
      finiteProfileField x + t • WithLp.toLp 2 (sourceProbeFeature D color) := by
  classical
  ext σ
  let i := probeSite D color
  have h (j : Fin ((D.N-1)+2)) : rowFieldPerturbation x i t j * Paper.spinSign (σ j) =
      x j * Paper.spinSign (σ j) + if j = i then t * Paper.spinSign (σ i) else 0 := by
    by_cases hj : j = i
    · subst j
      simp [rowFieldPerturbation,add_mul]
    · simp [rowFieldPerturbation,hj]
  simp only [finiteProfileField,rowGaussianEnergy_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change (∑ j, rowFieldPerturbation x i t j * Paper.spinSign (σ j)) =
    (∑ j, x j * Paper.spinSign (σ j)) + t * Paper.spinSign (σ i)
  simp only [h,Finset.sum_add_distrib]
  simp

theorem finiteClockPrefix_hessianV5 (D : Trial) (color : Fin 2)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R) (g : Couplings ((D.N-1)+2))
    (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q) (d : ℕ)
    (hMass : ∀ j < d, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin ((D.N-1)+2) → ℝ) (c : ℝ) :
    let U := fun t => rowPotential R g (q d) (rowFieldPerturbation x (probeSite D color) t)
    let a := fun j => Paper.parisiCDF R.μ (q (j+1))
    let m := nativePrefixProbePairV5 D color R g (q d)
    deriv (deriv U) 0 + c * (deriv U 0)^2 =
      1 - (1-a 0) * m (q 0) x - ∑ p ∈ Finset.range d, (a p-a (p+1)) * m (q (p+1)) x +
        (c - a d) * m (q d) x := by
  let U := fun t => rowPotential R g (q d) (rowFieldPerturbation x (probeSite D color) t)
  let V := rowEnergy R g 0
  let a := fun j => Paper.parisiCDF R.μ (q (j+1))
  let L := fun j => rowGaussianInput R (q (j+1)) (q j)
  let H := finiteProfileField x
  let K := WithLp.toLp 2 (sourceProbeFeature D color)
  let F := finiteStateGaussianTerminalCascade V a L d
  have ha (j : ℕ) : 0 ≤ a j := Paper.parisiCDF_nonneg _ _
  have hu : U = fun t : ℝ => F (H + t • K) := by
    funext t
    rw [show U t = _ from rowPotential_finiteGaussian_of_openMassZeroV3 R hr g q h0 hq d hMass _]
    change F (finiteProfileField (rowFieldPerturbation x (probeSite D color) t)) = F (H + t • K)
    rw [finiteProfileField_shift]
  have hF := (finiteStateGaussianTerminalCascade_smooth_bounded_jets V a ha L 2 d).1
  have hLine (t : ℝ) : HasDerivAt (fun u : ℝ => H + u • K) K t := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const K).const_add H)
  have ht (t : ℝ) : HasDerivAt U (fderiv ℝ F (H+t • K) K) t := by
    rw [hu]
    exact (hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (hLine t)
  have hG := (hF.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hh : HasDerivAt (deriv U) (fderiv ℝ (fderiv ℝ F) H K K) 0 := by
    rw [show deriv U = _ from funext fun t => (ht t).deriv]
    simpa only [Function.comp_apply,zero_smul,add_zero,map_zero] using
      (((hG (H+(0:ℝ) • K)).hasFDerivAt.comp_hasDerivAt 0
        (hLine 0)).clm_apply (hasDerivAt_const (x:=(0:ℝ)) K))
  have hK (σ) : K σ * K σ = 1 := by
    change sourceProbeFeature D color σ * sourceProbeFeature D color σ = 1
    rw [← pow_two]
    exact Paper.spinSign_sq _
  have hNative (p : ℕ) (hp : p ≤ d) :
      (∫ z, K z.1 * K z.2 ∂finiteStateCascadeSplitLaw V a L p (d-p) H) =
        nativePrefixProbePairV5 D color R g (q d) (q p) x := by
    have hp' : p+(d-p) = d := Nat.add_sub_of_le hp
    have hS := finiteProfile_splitLawV4 R hr g q h0 hq p (d-p)
      (fun i hi => hMass i (hp' ▸ hi)) x
    rw [hp'] at hS
    exact congrArg (fun μ => ∫ z, K z.1 * K z.2 ∂μ) hS.symm
  have hDiag : (fderiv ℝ F H K)^2 = nativePrefixProbePairV5 D color R g (q d) (q d) x := by
    have h := hNative d le_rfl
    rw [Nat.sub_self,integral_finiteStateCascadeSplitLaw_coordinates V a ha L] at h
    simpa only [OverlapPaper.sourceKernelLaw,Kernel.id_apply,integral_dirac,pow_two] using h
  have he := finiteStateCascadeBinaryFeature_second V a ha L d H K hK
  have hSum : (∑ p ∈ Finset.range d, (a p-a (p+1)) *
      (∫ z, K z.1 * K z.2 ∂finiteStateCascadeSplitLaw V a L (p+1) (d-(p+1)) H)) =
      ∑ p ∈ Finset.range d, (a p-a (p+1)) * nativePrefixProbePairV5 D color R g (q d) (q (p+1)) x := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [hNative (p+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hp))]
  have hz := hNative 0 (Nat.zero_le d)
  rw [Nat.sub_zero] at hz
  rw [hSum,hz] at he
  change deriv (deriv U) 0 + c * (deriv U 0)^2 = _
  rw [hh.deriv, (ht 0).deriv,zero_smul,add_zero]
  linear_combination he + (c-a d) * hDiag

end SKUpper.Marked.ClockRetained
