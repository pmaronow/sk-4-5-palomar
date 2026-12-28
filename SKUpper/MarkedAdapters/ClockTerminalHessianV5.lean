module
public import SKUpper.MarkedAdapters.FiniteProfileGaussianMomentV4
public import FourPapersCommon.FiniteCascadeBinaryFeature
public import FourPapersCommon.FiniteCascadeTreeGaussianRowResponse

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical ContDiff

namespace SKUpper.Marked.ClockRetained
open FourPapersCommon SpinGlass.AT

private theorem binaryGibbsJets {S : Type} [Fintype S] [Nonempty S]
    (E K : S → ℝ) (hK : ∀ σ, K σ ^ 2 = 1) :
    let Z := fun t : ℝ => ∑ σ, Real.exp (E σ + t * K σ)
    let M := fun t : ℝ => (∑ σ, Real.exp (E σ + t * K σ) * K σ) / Z t
    (∀ t, HasDerivAt (fun u => Real.log (Z u)) (M t) t) ∧
    (∀ t, HasDerivAt M (1 - (M t)^2) t) := by
  let Z := fun t : ℝ => ∑ σ, Real.exp (E σ + t * K σ)
  let N := fun t : ℝ => ∑ σ, Real.exp (E σ + t * K σ) * K σ
  have hpos (t : ℝ) : 0 < Z t :=
    Finset.sum_pos (fun σ _ => Real.exp_pos (E σ + t * K σ)) Finset.univ_nonempty
  have hTerm (t : ℝ) (σ : S) : HasDerivAt (fun u : ℝ => Real.exp (E σ + u * K σ))
      (Real.exp (E σ + t * K σ) * K σ) t := by
    simpa only [id_eq,one_mul,mul_one,mul_comm] using
      (((hasDerivAt_id t).mul_const (K σ)).const_add (E σ)).exp
  have hZ (t : ℝ) : HasDerivAt Z (N t) t := HasDerivAt.fun_sum fun σ _ => hTerm t σ
  have hN (t : ℝ) : HasDerivAt N (Z t) t := by
    apply HasDerivAt.fun_sum
    intro σ _
    simpa only [mul_assoc,← pow_two,hK,mul_one] using (hTerm t σ).mul_const (K σ)
  refine ⟨fun t => (hZ t).log (hpos t).ne', fun t => ?_⟩
  change HasDerivAt (N / Z) _ t
  have hEq : (Z t * Z t - N t * N t) / Z t ^ 2 = 1 - (N t / Z t)^2 := by
    field_simp [(hpos t).ne']
  simpa only [hEq] using (hN t).div (hZ t) (hpos t).ne'

def terminalProbeMean {S : Type} [Fintype S] (E K : S → ℝ) (t : ℝ) : ℝ :=
  (∑ σ, Real.exp (E σ + t * K σ) * K σ) /
    (∑ σ, Real.exp (E σ + t * K σ))

def terminalClockAtom {S : Type} [Fintype S] {k : ℕ}
    (E K : S → ℝ) (a : ℝ) (σ : Fin k → S) (t : ℝ) : ℝ :=
  Real.exp ((∑ i, (E (σ i) + t * K (σ i))) +
    (a - (k : ℝ)) * Real.log (∑ τ, Real.exp (E τ + t * K τ)))

private theorem terminalClockAtom_first {S : Type} [Fintype S] [Nonempty S] {k : ℕ}
    (E K : S → ℝ) (hK : ∀ σ, K σ ^ 2 = 1) (a : ℝ) (σ : Fin k → S) (t : ℝ) :
    HasDerivAt (terminalClockAtom E K a σ)
      (terminalClockAtom E K a σ t * ((∑ i, K (σ i)) + (a-k) * terminalProbeMean E K t)) t := by
  have hLin (i : Fin k) : HasDerivAt (fun u : ℝ => E (σ i) + u * K (σ i)) (K (σ i)) t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const (K (σ i))).const_add (E (σ i))
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hLin i
  have hU := ((binaryGibbsJets E K hK).1 t).const_mul (a - (k:ℝ))
  exact (hSum.add hU).exp

theorem terminalClockAtom_second {S : Type} [Fintype S] [Nonempty S] {k : ℕ}
    (E K : S → ℝ) (hK : ∀ σ, K σ ^ 2 = 1) (a : ℝ) (σ : Fin k → S) (t : ℝ) :
    HasDerivAt (deriv (terminalClockAtom E K a σ))
      (terminalClockAtom E K a σ t *
        (((∑ i, K (σ i)) + (a-k) * terminalProbeMean E K t)^2 +
          (a-k) * (1 - (terminalProbeMean E K t)^2))) t := by
  let b := fun u : ℝ => (∑ i, K (σ i)) + (a-k) * terminalProbeMean E K u
  have hEq : deriv (terminalClockAtom E K a σ) = fun u => terminalClockAtom E K a σ u * b u :=
    funext fun u => (terminalClockAtom_first E K hK a σ u).deriv
  rw [hEq]
  have hb : HasDerivAt b ((a-k) * (1 - (terminalProbeMean E K t)^2)) t :=
    (((binaryGibbsJets E K hK).2 t).const_mul (a-(k:ℝ))).const_add (∑ i, K (σ i))
  convert (terminalClockAtom_first E K hK a σ t).mul hb using 1
  change _ * (b t ^ 2 + _) = _
  ring

private theorem sum_sq_offDiagonal {k : ℕ} (K : Fin k → ℝ) (hK : ∀ i, K i ^ 2 = 1) :
    (∑ i, K i)^2 = (k : ℝ) + ∑ i, ∑ j, if i = j then 0 else K i * K j := by
  have hc : (∑ i : Fin k, (1:ℝ)) = (k:ℝ) := by simp
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← hc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : Fin k, ((if i = j then K i * K i else 0) + if i = j then 0 else K i * K j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j <;> simp [h]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [← pow_two, hK]

theorem terminalClockAtom_second_pairs {S : Type} [Fintype S] [Nonempty S] {k : ℕ}
    (E K : S → ℝ) (hK : ∀ σ, K σ ^ 2 = 1) (a : ℝ) (σ : Fin k → S) (t : ℝ) :
    HasDerivAt (deriv (terminalClockAtom E K a σ))
      (terminalClockAtom E K a σ t * (a +
        (∑ i, ∑ j, if i = j then 0 else K (σ i) * K (σ j)) +
        2 * (a-k) * (∑ i, K (σ i)) * terminalProbeMean E K t +
        (a-k) * (a-k-1) * (terminalProbeMean E K t)^2)) t := by
  apply (terminalClockAtom_second E K hK a σ t).congr_deriv
  have hDiag := sum_sq_offDiagonal (fun i => K (σ i)) fun i => hK (σ i)
  apply congrArg (fun r => terminalClockAtom E K a σ t * r)
  nlinarith only [hDiag]

theorem probeFeature_sqV5 (D : Trial) (color : Fin 2) (σ : SourceSpin D) :
    sourceProbeFeature D color σ ^ 2 = 1 := by
  unfold sourceProbeFeature
  cases σ (probeSite D color) <;> norm_num [Paper.spinSign]

theorem terminalProbeMean_sq_eq_independent {S : Type} [Fintype S]
    (E K : S → ℝ) (t : ℝ) :
    (terminalProbeMean E K t)^2 = ∑ σ, ∑ τ,
      (Real.exp (E σ + t * K σ) / (∑ ξ, Real.exp (E ξ + t * K ξ))) *
      (Real.exp (E τ + t * K τ) / (∑ ξ, Real.exp (E ξ + t * K ξ))) * K σ * K τ := by
  unfold terminalProbeMean
  rw [Finset.sum_div, pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  simp only [mul_div_assoc']
  ring

end SKUpper.Marked.ClockRetained
