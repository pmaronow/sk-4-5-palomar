module
public import ShortThermalPath
public import SKUpper.Definitions.Local.II.MomentFork

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 900000

theorem fourSharedVariance {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → Ω → ℝ) (hr : ∀ a b, R a b = R b a) (g : ℝ) :
    let m := fun a => ∫ b, R a b ∂P
    let b := ∫ a, m a ∂P
    (∫ x : (Ω × Ω) × (Ω × Ω),
      (R x.1.1 x.1.2-g)*(R x.1.1 x.2.1-R x.2.2 x.2.1) ∂(P.prod P).prod (P.prod P)) =
      ∫ a, (m a-b)^2 ∂P := by
  intro m b
  rw [integral_prod _ Integrable.of_finite]
  have hCD (a : Ω) :
      (∫ z : Ω × Ω, (R a z.1 - R z.2 z.1) ∂P.prod P) = m a-b := by
    rw [integral_prod _ Integrable.of_finite]
    have hi (c : Ω) : (∫ d, (R a c - R d c) ∂P) = R a c - m c := by
      rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul]
      congr 1
      exact integral_congr_ae (.of_forall fun _ => hr _ _)
    simp_rw [hi]
    exact integral_sub Integrable.of_finite Integrable.of_finite
  simp_rw [integral_const_mul, hCD]
  rw [integral_prod _ Integrable.of_finite]
  have hAB (a : Ω) :
      (∫ c, (R a c-g)*(m a-b) ∂P) = (m a-g)*(m a-b) := by
    rw [integral_mul_const, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul]
  simp_rw [hAB]
  have he (a : Ω) : (m a-g)*(m a-b) = (m a-b)^2 + (b-g)*(m a-b) := by ring
  simp_rw [he]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul, show (∫ a, m a ∂P) = b from rfl, sub_self, mul_zero, add_zero]

abbrev FourSpins (D : Trial) := (Configuration D.N × Configuration D.N) ×
    (Configuration D.N × Configuration D.N)

abbrev fourForkLaw (D : Trial) (p : Level) :=
  physicalLaw D ⊗ₘ ((terminalKernel D p ×ₖ terminalKernel D p) ×ₖ
    (terminalKernel D p ×ₖ terminalKernel D p))

def sharedLeafStatistic (D : Trial) (p : Level) (z : FourSpins D) : ℝ :=
  (overlap D.N z.1.1 z.1.2 - expectedSelfOverlap D p) *
    (overlap D.N z.1.1 z.2.1 - overlap D.N z.2.2 z.2.1)

private theorem overlapSymmetric (n : ℕ) (a b : Configuration n) :
    overlap n a b = overlap n b a := by
  simp only [overlap, mul_comm (Paper.spinSign (a _))]

private def forkRead (D : Trial) (p : Level) (z : Sample D) (σ : Configuration D.N) : ℝ :=
  normalizedSpinScore (spinMean D p z.1) σ - selfOverlap D p z / 2

private theorem forkRead_adapted (D : Trial) (p : Level) (σ : Configuration D.N) :
    Measurable[brownianPast D p] (fun z => forkRead D p z σ) := by
  let h (i : Fin D.N) := adapted_vectorMeasureSpinMean_joint (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D) p i
  let _ : MeasurableSpace (Sample D) := brownianPast D p
  have h1 : Measurable (fun z : Sample D => fieldDot (spinMean D p z.1) σ) :=
    Finset.measurable_sum _ fun i _ => (h i).mul measurable_const
  have h2 : Measurable (fun z : Sample D => ‖spinMean D p z.1‖^2) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.measurable_sum _ fun i _ => (h i).pow_const 2
  change Measurable (fun z : Sample D =>
    (fieldDot (spinMean D p z.1) σ - ‖spinMean D p z.1‖^2/2)/(D.N:ℝ) -
      (‖spinMean D p z.1‖^2/(D.N:ℝ))/2)
  exact ((h1.sub (h2.div_const 2)).div_const _).sub ((h2.div_const _).div_const 2)

private theorem sharedLeafSquare_integrable (D : Trial) (p : Level) :
    Integrable (fun z => centeredScore D p z^2) (physicalLaw D) := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hscore := measurable_vectorMeasureOverlapScore (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) p
  have hself := measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) p
  have hmeas : Measurable
      (fun z : Sample D => centeredScore D p z ^ 2) :=
    (hscore.sub (hself.div_const 2)).pow_const 2
  apply Integrable.of_bound hmeas.aestronglyMeasurable 4
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hR : |centeredScore D p z| ≤ 2 :=
    longitudinalResidual_eq_native D p z ▸ directionBound D p p z
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hR 2).trans_eq (by norm_num)

private theorem forkRead_condExp (D : Trial) (p : Level) :
    (physicalLaw D)[fun z => centeredScore D p z^2 | brownianPast D p] =ᵐ[physicalLaw D]
      fun z => ∫ σ, forkRead D p z σ ^ 2 ∂terminalKernel D p z := by
  let ambient : MeasurableSpace (Sample D) := inferInstance
  let μ := physicalLaw D
  let m := brownianPast D p
  let κ := terminalKernel D p
  let : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hm : m ≤ ambient := vectorSpinPast_le D.N _
  have hF : @Measurable (Sample D × Configuration D.N) ℝ
      (@Prod.instMeasurableSpace (Sample D) (Configuration D.N) m inferInstance) _
      (fun p' => forkRead D p p'.1 p'.2 ^ 2) := by
    let _ : MeasurableSpace (Sample D) := m
    exact measurable_from_prod_countable_left fun σ => (forkRead_adapted D p σ).pow_const 2
  have hfi : Integrable (fun z : Sample D => forkRead D p z z.2 ^ 2) μ :=
    sharedLeafSquare_integrable D p
  have hcond : μ[(fun z => forkRead D p z z.2 ^ 2) | m] =ᵐ[μ]
      fun z => ∫ σ, forkRead D p z σ ^ 2 ∂κ z := by
    have h := @condExp_prod_ae_eq_integral_condDistrib
      (Sample D) (Sample D) (Configuration D.N) ℝ inferInstance inferInstance inferInstance
      inferInstance ambient μ inferInstance id Prod.snd m (fun p' => forkRead D p p'.1 p'.2 ^ 2)
      inferInstance inferInstance (measurable_id'' hm) measurable_snd.aemeasurable
      hF.stronglyMeasurable hfi
    simpa only [κ, μ, m, brownianPast, physicalLaw, terminalKernel, vectorConditionalTerminalSpinKernel,
      MeasurableSpace.comap_id, id_eq, Kernel.comap_apply] using! h
  exact hcond

theorem sharedLeafStatistic_integrable (D : Trial) (p : Level) :
    Integrable (fun z : Sample D × FourSpins D => sharedLeafStatistic D p z.2) (fourForkLaw D p) := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
  have hM : Measurable (fun z : Sample D × FourSpins D => sharedLeafStatistic D p z.2) :=
    (measurable_of_finite (sharedLeafStatistic D p)).comp measurable_snd
  have hB (z : FourSpins D) : |sharedLeafStatistic D p z| ≤
      (1+|expectedSelfOverlap D p|) * 2 := by
    rw [sharedLeafStatistic, abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · exact (abs_sub _ _).trans (add_le_add (abs_vectorOverlap_le_one D.positiveSize _ _) le_rfl)
    · exact (abs_sub _ _).trans ((add_le_add (abs_vectorOverlap_le_one D.positiveSize _ _)
        (abs_vectorOverlap_le_one D.positiveSize _ _)).trans_eq (by norm_num))
  exact Integrable.of_bound hM.aestronglyMeasurable _
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (hB z.2))

theorem sharedLeafStatistic_conditional (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    ∀ᵐ z ∂physicalLaw D,
      (∫ τ, sharedLeafStatistic D p τ ∂((terminalKernel D p ×ₖ terminalKernel D p) ×ₖ
        (terminalKernel D p ×ₖ terminalKernel D p)) z) =
      (physicalLaw D)[fun z => centeredScore D p z^2 | brownianPast D p] z := by
  let κ := terminalKernel D p
  let μ := physicalLaw D
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let : IsMarkovKernel (terminalKernel D p) :=
    vectorConditionalTerminalSpinKernel_markov D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
  have ht' : oldTime D < 1 := by unfold oldTime; linarith
  have hfirst : ∀ᵐ z ∂μ, ∀ i : Fin D.N,
      (∫ σ, Paper.spinSign (σ i) ∂κ z) = spinMean D p z.1 i :=
    ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment
      D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' ht' p i
  filter_upwards [hfirst,forkRead_condExp D p] with z hz hCond
  let P := κ z
  let R := overlap D.N
  let m := fun σ => ∫ τ, R σ τ ∂P
  let b := ∫ σ, m σ ∂P
  have hmP (i : Fin D.N) : (∫ σ, Paper.spinSign (σ i) ∂P) = spinMean D p z.1 i := hz i
  have hb : b = selfOverlap D p z := by
    have hProd : b = ∫ w : Configuration D.N × Configuration D.N, R w.1 w.2 ∂P.prod P :=
      (integral_prod (μ := P) (ν := P)
        (fun w : Configuration D.N × Configuration D.N => R w.1 w.2) Integrable.of_finite).symm
    rw [hProd, integral_overlap_spin_product]
    simp only [hmP, selfOverlap, vectorSelfOverlap, EuclideanSpace.real_norm_sq_eq, spinMean]
    ring
  have hm (σ : Configuration D.N) : m σ =
      fieldDot (spinMean D p z.1) σ / (D.N : ℝ) := by
    change (∫ τ, overlap D.N σ τ ∂P) = _
    unfold overlap
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simp_rw [mul_comm (Paper.spinSign (σ _)) (Paper.spinSign _)]
    simp only [integral_mul_const, hmP, fieldDot]
    ring
  have hread (σ : Configuration D.N) : m σ - b = forkRead D p z σ := by
    rw [hm, hb]
    change fieldDot (spinMean D p z.1) σ / (D.N : ℝ) -
      (‖spinMean D p z.1‖^2 / (D.N : ℝ)) =
      (fieldDot (spinMean D p z.1) σ - ‖spinMean D p z.1‖^2/2)/(D.N:ℝ) -
        (‖spinMean D p z.1‖^2/(D.N:ℝ))/2
    ring
  simp only [Kernel.prod_apply]
  exact (fourSharedVariance P R (overlapSymmetric D.N) (expectedSelfOverlap D p)).trans
    ((integral_congr_ae (.of_forall fun σ => congrArg (·^2) (hread σ))).trans hCond.symm)

theorem sharedLeafStatistic_weighted_integral (D : Trial) (ht : 0 < D.ρ) (p : Level)
    (H : Sample D → ℝ) (hH : StronglyMeasurable[brownianPast D p] H)
    (B : ℝ) (hB : ∀ z, ‖H z‖ ≤ B) :
    (∫ z, H z.1 * sharedLeafStatistic D p z.2 ∂fourForkLaw D p) =
      ∫ z, H z * centeredScore D p z^2 ∂physicalLaw D := by
  let P := physicalLaw D
  let m := brownianPast D p
  let F := fun z => centeredScore D p z^2
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) p
  have hm : m ≤ Prod.instMeasurableSpace := vectorSpinPast_le D.N _
  have hHi : Measurable[Prod.instMeasurableSpace] H := (hH.mono hm).measurable
  have hFi : Integrable F P := sharedLeafSquare_integrable D p
  have hi : Integrable (fun z : Sample D × FourSpins D => H z.1 * sharedLeafStatistic D p z.2)
      (fourForkLaw D p) :=
    (sharedLeafStatistic_integrable D p).bdd_mul (hHi.comp measurable_fst).aestronglyMeasurable
      (.of_forall fun z => hB z.1)
  rw [Measure.integral_compProd hi]
  simp_rw [integral_const_mul]
  calc
    _ = ∫ z, H z * P[F | m] z ∂P := integral_congr_ae <|
      (sharedLeafStatistic_conditional D ht p).mono fun z hz => congrArg (H z * ·) hz
    _ = ∫ z, P[H*F | m] z ∂P := (integral_congr_ae
      (condExp_stronglyMeasurable_mul_of_bound hm hH hFi B (.of_forall hB))).symm
    _ = _ := integral_condExp hm

theorem sharedLeafStatistic_integral (D : Trial) (ht : 0 < D.ρ) (p : Level) :
    (∫ z, sharedLeafStatistic D p z.2 ∂fourForkLaw D p) = longitudinal D p := by
  simpa only [one_mul, Pi.one_apply, longitudinal] using
    sharedLeafStatistic_weighted_integral D ht p (fun _ => 1) stronglyMeasurable_const 1
      (fun _ => by simp)

end
end SKSharp.Thermal
