module
public import SKUpper.Assemblies.III.TaylorFourthOccurrenceV2
public import SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper

def taylorFourthKernelV2 (D : Trial) (tag : MarkedTest) (p q : Level) (t : ℝ) : Fin 4 → ℝ :=
  let I := Icc (0 : ℝ) 1
  ![iteratedDerivWithin 4 (activePureRow D tag p q) I t,
    iteratedDerivWithin 3 (activeMixedRow D tag p q) I t,
    iteratedDerivWithin 2 (activeQuadratic D tag p q) I t,
    derivWithin (fun x => activeCubic D tag p q x false) I t]

structure TaylorFourthNativeCellV2 (D : Trial) (p q : Level) (prefactor : ℝ) where
  rankCount : ℕ
  occurrence : Fin 4 → Fin 2 ⊕ Fin rankCount
  meet : (Fin rankCount → ℝ) → Fin 4 → Level
  provenance : ∀ᵐ r ∂taylorCreationRankLawV2 D rankCount, ∀ i,
    meet r i = Sum.elim (![p,q] : Fin 2 → Level) (fun a => freeQuantile D (r a)) (occurrence i)
  payoff : (Fin rankCount → ℝ) → ℝ
  measurablePayoff : Measurable payoff
  fixedHistoryBound : ∀ᵐ r ∂taylorCreationRankLawV2 D rankCount,
    |payoff r| ≤ prefactor * ∑ i : Fin 4,
      (momentPower D (meet r i) .overlap 4 + (D.N : ℝ)⁻¹ ^ 4)

def TaylorFourthNativeCellsV2Statement (kind : Fin 4) : Prop :=
  ∀ β : ℝ, 1 < β → ∃ A : ℝ, 0 < A ∧ ∃ n : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), D.β = β →
      sourceTestDomain D K trial → ∀ (tag : MarkedTest) (p q : Level),
        activeOriginalDomain D tag p q → ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ cells : Fin n → TaylorFourthNativeCellV2 D p q (A * taylorProtectedRate D tag),
          taylorFourthKernelV2 D tag p q t kind =
            ∑ i, ∫ r, (cells i).payoff r ∂taylorCreationRankLawV2 D (cells i).rankCount

private theorem fourthRate_nonneg (D : Trial) (tag : MarkedTest) :
    0 ≤ taylorProtectedRate D tag := by
  cases tag <;> simp only [taylorProtectedRate]
  · exact zero_le_one
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem fourthMoment_nonneg (D : Trial) (r : Level) :
    0 ≤ momentPower D r .overlap 4 :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem TaylorFourthNativeCellV2.integral_bound {D : Trial} {p q : Level}
    {prefactor : ℝ} (h : 0 ≤ prefactor) (cell : TaylorFourthNativeCellV2 D p q prefactor)
    (hρ : 0 < D.ρ) :
    |∫ r, cell.payoff r ∂taylorCreationRankLawV2 D cell.rankCount| ≤
      (12 * prefactor) * (momentPower D p .overlap 4 + momentPower D q .overlap 4 +
        ((∫ z, momentPower D z .overlap 4 ∂freeMeasure D) + (D.N : ℝ)⁻¹ ^ 4)) := by
  let site := (D.N : ℝ)⁻¹ ^ 4
  let moment := fun z => momentPower D z .overlap 4
  let charge := fun z => moment z + site
  let original := fun i : Fin 2 => charge (![p,q] i)
  let _ : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  have hsite : 0 ≤ site := by dsimp [site]; positivity
  have hI := integrable_overlapMoment D hρ 4
  have hCharge : Integrable charge (freeMeasure D) :=
    hI.add (integrable_const site)
  have hm (z : Level) : 0 ≤ moment z := fourthMoment_nonneg D z
  have hc (z : Level) : 0 ≤ charge z := add_nonneg (hm z) hsite
  have hBound : ∀ᵐ r ∂taylorCreationRankLawV2 D cell.rankCount,
      |cell.payoff r| ≤ prefactor *
        ∑ a, taylorOccurrenceChargeAtV2 (D := D) original charge r (cell.occurrence a) := by
    filter_upwards [cell.provenance, cell.fixedHistoryBound] with r hr hp
    refine hp.trans_eq (congrArg (prefactor * ·) (Finset.sum_congr rfl ?_))
    intro a _
    rw [hr a]
    cases cell.occurrence a <;> rfl
  have mass : (freeMeasure D).real univ ≤ 1 := by
    rw [Measure.real, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith [D.floorRange.1]
  have hint : (∫ z, charge z ∂freeMeasure D) ≤ (∫ z, moment z ∂freeMeasure D) + site := by
    change (∫ z, moment z + site ∂freeMeasure D) ≤ _
    rw [integral_add hI (integrable_const site), integral_const, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left hsite mass)
  have hInt := taylorRankedCell_abs_integral_leV2 cell.occurrence original
    (fun i => hc _) hc hCharge cell.payoff h hBound
  have hTotal : 0 ≤ ∫ z, moment z ∂freeMeasure D := integral_nonneg fun z => hm z
  let budget := moment p + moment q + ((∫ z, moment z ∂freeMeasure D) + site)
  refine hInt.trans ?_
  have hsmall : charge p + charge q + (∫ z, charge z ∂freeMeasure D) ≤ 3 * budget := by
    dsimp only [charge, budget] at ⊢
    dsimp only [charge] at hint
    linarith only [hint, hm p, hm q, hsite, hTotal]
  change (prefactor * 4) * (charge p + charge q + ∫ z, charge z ∂freeMeasure D) ≤
    (12 * prefactor) * budget
  calc
    _ ≤ (prefactor * 4) * (3 * budget) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring

theorem taylorFourthDerivativeOccurrences_of_nativeCellsV2
    (charts : ∀ kind, TaylorFourthNativeCellsV2Statement kind) (slope : PenalizedSlopeStatement) :
    TaylorFourthDerivativeOccurrencesV2Statement := by
  intro β hβ
  choose A hA n expand using fun kind => charts kind β hβ
  let C := ∑ i : Fin 4, (12 * A i * (n i : ℝ) + 1)
  have hcoef (i : Fin 4) : 0 ≤ 12 * A i * (n i : ℝ) := by positivity [(hA i).le]
  have hupper (i : Fin 4) : 12 * A i * (n i : ℝ) + 1 ≤ C :=
    Finset.single_le_sum (f := fun c : Fin 4 => 12 * A c * (n c : ℝ) + 1)
      (fun c _ => by linarith only [hcoef c]) (Finset.mem_univ i)
  refine ⟨C, by linarith only [hcoef 0, hupper 0], ?_⟩
  intro D K trial hβD domain tag p q hpq
  let measure := freeMeasure D
  let budget := momentPower D p .overlap 4 + momentPower D q .overlap 4 +
    ((∫ z, momentPower D z .overlap 4 ∂measure) + (D.N : ℝ)⁻¹ ^ 4)
  have hbudget : 0 ≤ budget := by
    dsimp only [budget]
    exact add_nonneg (add_nonneg (fourthMoment_nonneg D p) (fourthMoment_nonneg D q))
      (add_nonneg (integral_nonneg fun z => fourthMoment_nonneg D z) (by positivity))
  let rate := taylorProtectedRate D tag
  have hrate : 0 ≤ rate := fourthRate_nonneg D tag
  have hρ := (momentTrial_of_sourceDomain slope domain).2.2.1
  have price (kind : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |taylorFourthKernelV2 D tag p q t kind| ≤ C * rate * budget := by
    obtain ⟨cell, eq⟩ := expand kind D K trial hβD domain tag p q hpq t ht
    rw [eq]
    calc
      _ ≤ ∑ i : Fin (n kind), |∫ r, (cell i).payoff r ∂taylorCreationRankLawV2 D (cell i).rankCount| :=
        Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _ : Fin (n kind), (12 * (A kind * rate)) * budget :=
        Finset.sum_le_sum fun i _ => (cell i).integral_bound (mul_nonneg (hA kind).le hrate) hρ
      _ = (12 * A kind * (n kind : ℝ)) * rate * budget := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hupper kind]) hrate) hbudget
  exact ⟨fun t ht => price 0 t ht, fun t ht => price 1 t ht,
    fun t ht => price 2 t ht, fun t ht => price 3 t ht⟩

end SKUpper
