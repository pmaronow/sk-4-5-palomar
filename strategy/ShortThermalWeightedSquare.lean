module
public import ShortThermalMatrixReadout

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper

namespace SKSharp.Thermal
noncomputable section

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]

theorem fourFork_coordinateSquare (P : Measure S) [IsProbabilityMeasure P] (f g : S → ℝ) :
    let m := ∫ s, f s ∂P
    let n := ∫ s, g s ∂P
    let M := ∫ s, f s*g s ∂P
    (∫ z : (S × S) × (S × S),
      (f z.1.1-f z.2.2)*(g z.1.1-g z.2.2)*(f z.2.1*g z.2.1) ∂(P.prod P).prod (P.prod P)) =
      2*(M-m*n)*M := by
  intro m n M
  rw [integral_prod_symm _ Integrable.of_finite]
  have eval (d : S) : (∫ b, (f b-f d)*(g b-g d) ∂P) =
      M-m*g d-n*f d+f d*g d := by
    simp only [sub_mul,mul_sub]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    unfold m n M
    ring
  have inner (w : S×S) : (∫ z : S×S, (f z.1-f w.2)*(g z.1-g w.2)*(f w.1*g w.1) ∂P.prod P) =
      (M-m*g w.2-n*f w.2+f w.2*g w.2)*(f w.1*g w.1) := by
    rw [integral_mul_const, integral_prod _ Integrable.of_finite]
    simp only [integral_const,probReal_univ,one_smul,eval]
  simp_rw [inner, mul_comm (M-m*g _-n*f _+f _*g _) (f _*g _)]
  rw [integral_prod_mul (fun s : S => f s*g s) (fun s : S => M-m*g s-n*f s+f s*g s),
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const_mul,
    integral_const,probReal_univ,one_smul]
  ring

def fourForkTest (D : Trial) (τ : FourSpins D) : ℝ :=
  overlap D.N τ.1.1 τ.2.1 - overlap D.N τ.2.2 τ.2.1

theorem rawTerminalSecond (D : Trial) (p : Level) (i j : Fin D.N) :
    ∀ᵐ z ∂physicalLaw D,
      (∫ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j) ∂terminalKernel D p z) =
        spinCovariance D p z.1 i j + meanComponent D p i z*meanComponent D p j z := by
  have h := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D) p
  filter_upwards [h] with z hz
  change terminalKernel D p z = _ at hz
  rw [hz, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  unfold spinCovariance
  change (∑ σ, restartSpinWeight D p z.1 σ*(Paper.spinSign (σ i)*Paper.spinSign (σ j))) =
    (∑ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j)*restartSpinWeight D p z.1 σ) -
      meanComponent D p i z*meanComponent D p j z + meanComponent D p i z*meanComponent D p j z
  rw [sub_add_cancel]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
theorem fourForkSquare_conditional (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    ∀ᵐ z ∂physicalLaw D,
      (∫ τ, (fourForkTest D τ)^2 ∂((terminalKernel D p ×ₖ terminalKernel D p) ×ₖ
        (terminalKernel D p ×ₖ terminalKernel D p)) z) =
      2*(armTraceRead D p none none z + armLongitudinalRead D p none z) := by
  have ht' : oldTime D < 1 := by unfold oldTime; linarith
  have hfirst := ae_all_iff.mpr fun i : Fin D.N =>
    vectorConditionalTerminalSpinKernel_first_moment D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' ht' p i
  have hsecond := ae_all_iff.mpr fun i : Fin D.N => ae_all_iff.mpr fun j : Fin D.N => rawTerminalSecond D p i j
  filter_upwards [hfirst,hsecond] with z h₁ h₂
  let P := terminalKernel D p z
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
  let _ : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (terminalKernel D p z))
  let E (i : Fin D.N) (τ : FourSpins D) := (Paper.spinSign (τ.1.1 i)-Paper.spinSign (τ.2.2 i))*
    Paper.spinSign (τ.2.1 i)
  let Q := (P.prod P).prod (P.prod P)
  change (∫ τ, (fourForkTest D τ)^2 ∂_) = _
  simp only [Kernel.prod_apply]
  change (∫ τ, (fourForkTest D τ)^2 ∂Q) = _
  have hE (τ : FourSpins D) : fourForkTest D τ = (1/(D.N:ℝ))*∑ i, E i τ := by
    unfold fourForkTest overlap
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
  have hE₂ (τ : FourSpins D) : (fourForkTest D τ)^2 =
      (1/(D.N:ℝ))^2*(∑ i, ∑ j, E i τ*E j τ) := by
    rw [hE,mul_pow, ← Finset.sum_mul_sum,pow_two (∑ i, E i τ)]
  simp_rw [hE₂, integral_const_mul]
  have hTerm (i j : Fin D.N) :
      (∫ τ, E i τ*E j τ ∂Q) = 2*spinCovariance D p z.1 i j*
        (spinCovariance D p z.1 i j+meanComponent D p i z*meanComponent D p j z) := by
    have he : (∫ τ, E i τ*E j τ ∂Q) = _ :=
      (integral_congr_ae (.of_forall fun τ => by unfold E; ring)).trans
        (fourFork_coordinateSquare P (fun σ => Paper.spinSign (σ i)) (fun σ => Paper.spinSign (σ j)))
    have e (k) : (∫ σ, Paper.spinSign (σ k) ∂P) = meanComponent D p k z := h₁ k
    have e₂ : (∫ σ, Paper.spinSign (σ i)*Paper.spinSign (σ j) ∂P) =
        spinCovariance D p z.1 i j+meanComponent D p i z*meanComponent D p j z := h₂ i j
    rw [e i,e j,e₂] at he
    rw [he]
    ring
  rw [integral_finsetSum _ (fun _ _ => (Integrable.of_finite : Integrable _ Q))]
  simp_rw [integral_finsetSum _ (fun _ _ => (Integrable.of_finite : Integrable _ Q)),hTerm]
  unfold armTraceRead armLongitudinalRead entryProductSum armCovariance
  simp only [Matrix.of_apply,sub_zero]
  have eq (i j : Fin D.N) : 2*spinCovariance D p z.1 i j *
      (spinCovariance D p z.1 i j+meanComponent D p i z*meanComponent D p j z) =
      2*(spinCovariance D p z.1 i j*spinCovariance D p z.1 i j +
        meanComponent D p i z*meanComponent D p j z*spinCovariance D p z.1 i j) := by ring
  simp_rw [eq, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

theorem fourForkSquare_weighted (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (H : Sample D → ℝ) (hH : Measurable H) (B : ℝ) (hB : ∀ z, ‖H z‖ ≤ B) :
    (∫ z, H z.1 * (fourForkTest D z.2)^2 ∂fourForkLaw D p) =
      ∫ z, H z* (2*(armTraceRead D p none none z + armLongitudinalRead D p none z)) ∂physicalLaw D := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
  have hi : Integrable (fun z : Sample D × FourSpins D => H z.1 * (fourForkTest D z.2)^2)
      (fourForkLaw D p) := by
    apply Integrable.of_bound (((hH.comp measurable_fst).mul
      (((measurable_of_finite (fourForkTest D)).comp measurable_snd).pow_const 2))).aestronglyMeasurable (B*4)
    filter_upwards with z
    change ‖H z.1 * (fourForkTest D z.2)^2‖ ≤ B*4
    rw [norm_mul, norm_pow]
    have hh : ‖fourForkTest D z.2‖ ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (abs_vectorOverlap_le_one D.positiveSize _ _)
        (abs_vectorOverlap_le_one D.positiveSize _ _)).trans (by norm_num))
    refine mul_le_mul (hB z.1) ?_ (sq_nonneg _) ((norm_nonneg _).trans (hB z.1))
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by norm_num)
  rw [Measure.integral_compProd hi]
  simp_rw [integral_const_mul]
  exact integral_congr_ae ((fourForkSquare_conditional D ht p).mono fun z hz => congrArg (H z * ·) hz)

end
end SKSharp.Thermal
