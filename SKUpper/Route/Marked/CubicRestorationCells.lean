module
public import SKUpper.Route.Marked.CubicRestorationMoment
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
import all SKUpper.Route.Marked.CubicRestorationMoment
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private charge_pos from SKUpper.Route.Marked.CubicRestorationMoment

private theorem restorationCharge_pos (D : Trial) (z : Level) : 0 < restorationCharge D z := charge_pos D z

private theorem time_pos {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (domain : sourceTestDomain D K trial) : 0 < D.ρ := by
  have sectionFive := domain.2.2.2.2
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  cases trial with
  | ordinary => exact sectionFive.2.1
  | hard =>
    have start : 0 < hardStart D.N := pow_pos (Real.rpow_pos_of_pos hN _) _
    exact start.trans_le sectionFive.2.1.1
  | middle =>
    have start : 0 < middleStart D.N K.cutoff :=
      mul_pos K.positive.2.1 (Real.rpow_pos_of_pos hN _)
    exact start.trans_le sectionFive.2.1.1

private theorem charge_integrable (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (restorationCharge D) (freeMeasure D) := by
  let _ : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  exact (integrable_overlapMoment D hρ 4).add (integrable_const _)

private def originalCell (D : Trial) (p q : Level) (j : Fin 2) (c B : ℝ)
    (h : |c| ≤ B) : TaylorFourthNativeCellV2 D p q B where
  rankCount := 0
  occurrence := fun _ => .inl j
  meet := fun _ _ => ![p, q] j
  provenance := Eventually.of_forall fun _ _ => rfl
  payoff := fun _ => c * restorationCharge D (![p, q] j)
  measurablePayoff := measurable_const
  fixedHistoryBound := Eventually.of_forall fun _ => by
    change |c * restorationCharge D (![p, q] j)| ≤ B * ∑ _ : Fin 4, restorationCharge D (![p, q] j)
    rw [abs_mul, abs_of_nonneg (restorationCharge_pos D _).le]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    have hB : 0 ≤ B := (abs_nonneg _).trans h
    exact (mul_le_mul_of_nonneg_right h (restorationCharge_pos D _).le).trans
      (mul_le_mul_of_nonneg_left (by linarith [restorationCharge_pos D (![p, q] j)]) hB)

private theorem originalCell_integral (D : Trial) (p q : Level) (j : Fin 2) (c B : ℝ)
    (h : |c| ≤ B) :
    (∫ r, (originalCell D p q j c B h).payoff r ∂taylorCreationRankLawV2 D 0) =
      c * restorationCharge D (![p, q] j) := by
  change (∫ _ : Fin 0 → ℝ, c * restorationCharge D (![p, q] j) ∂taylorCreationRankLawV2 D 0) = _
  rw [integral_const, measureReal_def, taylorCreationRankLawV2, Measure.pi_empty_univ,
    ENNReal.toReal_one, one_smul]

private theorem rank_charge_integrable (D : Trial) (hρ : 0 < D.ρ) :
    Integrable (fun r : Fin 1 → ℝ => restorationCharge D (freeQuantile D (r 0)))
      (taylorCreationRankLawV2 D 1) :=
  taylorCreationRank_integrableV2 0 (charge_integrable D hρ)

private def freeCell (D : Trial) (p q : Level) (c B : ℝ) (h : |c| ≤ B)
    (hρ : 0 < D.ρ) : TaylorFourthNativeCellV2 D p q B := by
  let f (r : Fin 1 → ℝ) := restorationCharge D (freeQuantile D (r 0))
  have hf : AEStronglyMeasurable f (taylorCreationRankLawV2 D 1) :=
    (rank_charge_integrable D hρ).aestronglyMeasurable
  refine { rankCount := 1
           occurrence := fun _ => .inr 0
           meet := fun r _ => freeQuantile D (r 0)
           provenance := Eventually.of_forall fun _ _ => rfl
           payoff := fun r => c * hf.mk f r
           measurablePayoff := (hf.stronglyMeasurable_mk.measurable).const_mul c
           fixedHistoryBound := ?_ }
  filter_upwards [hf.ae_eq_mk] with r hr
  change |c * hf.mk f r| ≤ B * ∑ _ : Fin 4, f r
  rw [← hr, abs_mul, abs_of_nonneg (restorationCharge_pos D _).le]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_right h (restorationCharge_pos D _).le).trans
    (mul_le_mul_of_nonneg_left (by linarith [show 0 < f r from restorationCharge_pos D _])
      ((abs_nonneg _).trans h))

private theorem freeCell_integral (D : Trial) (p q : Level) (c B : ℝ) (h : |c| ≤ B)
    (hρ : 0 < D.ρ) :
    (∫ r, (freeCell D p q c B h hρ).payoff r ∂taylorCreationRankLawV2 D 1) =
      c * ∫ z, restorationCharge D z ∂freeMeasure D := by
  let μ := taylorCreationRankLawV2 D 1
  let read : (Fin 1 → ℝ) → Level := fun r => freeQuantile D (r 0)
  have readMeas : Measurable read :=
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply 0)
  have mapLaw : μ.map read = freeMeasure D := by
    change (taylorCreationRankLawV2 D 1).map (fun r => freeQuantile D (r 0)) = _
    rw [taylorCreationRankLaw_mapV2]
    simp
  have aeEq := (rank_charge_integrable D hρ).aestronglyMeasurable.ae_eq_mk
  calc
    _ = ∫ r, c * restorationCharge D (read r) ∂μ := by
      apply integral_congr_ae
      exact aeEq.mono fun r hr => congrArg (c * ·) hr.symm
    _ = c * ∫ z, restorationCharge D z ∂freeMeasure D := by
      rw [integral_const_mul, ← mapLaw,
        integral_map readMeas.aemeasurable (mapLaw ▸ (charge_integrable D hρ).aestronglyMeasurable)]

theorem cubicRestorationCells_of_kernel_bound
    (bound : ∀ β : ℝ, 1 < β → ∃ A : ℝ, 0 < A ∧
      ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β → sourceTestDomain D K trial →
        ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
          ∀ t ∈ Icc (0 : ℝ) 1,
            |taylorFourthKernelV2 D tag p q t 3| ≤ (A * taylorProtectedRate D tag) *
              (restorationCharge D p + restorationCharge D q + ∫ z, restorationCharge D z ∂freeMeasure D)) :
    TaylorFourthNativeCellsV2Statement 3 := by
  intro β hβ
  obtain ⟨A, hA, hbound⟩ := bound β hβ
  refine ⟨A, hA, 3, ?_⟩
  intro D K trial hD domain tag p q originals t ht
  let B := A * taylorProtectedRate D tag
  let W := taylorFourthKernelV2 D tag p q t 3
  let S := restorationCharge D p + restorationCharge D q + ∫ z, restorationCharge D z ∂freeMeasure D
  have hS : 0 < S := add_pos_of_pos_of_nonneg (add_pos (restorationCharge_pos D p) (restorationCharge_pos D q))
    (integral_nonneg fun z => (restorationCharge_pos D z).le)
  let c := W / S
  have hc : |c| ≤ B := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    exact hbound D K trial hD domain tag p q originals t ht
  let cell₀ := originalCell D p q 0 c B hc
  let cell₁ := originalCell D p q 1 c B hc
  let cell₂ := freeCell D p q c B hc (time_pos domain)
  refine ⟨![cell₀, cell₁, cell₂], ?_⟩
  rw [Fin.sum_univ_three]
  change W = (∫ r, cell₀.payoff r ∂taylorCreationRankLawV2 D 0) +
    (∫ r, cell₁.payoff r ∂taylorCreationRankLawV2 D 0) +
    (∫ r, cell₂.payoff r ∂taylorCreationRankLawV2 D 1)
  rw [originalCell_integral, originalCell_integral, freeCell_integral]
  change W = c * restorationCharge D p + c * restorationCharge D q + c * ∫ z, restorationCharge D z ∂freeMeasure D
  rw [← mul_add, ← mul_add]
  exact (div_mul_cancel₀ W hS.ne').symm

end SKUpper.Route.MarkedHeat.CubicRestoration
