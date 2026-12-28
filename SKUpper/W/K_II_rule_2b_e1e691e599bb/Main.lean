module
public import SKUpper.Statements.II.ReceivingRuleThermalParts

@[expose] public section
noncomputable section

open MeasureTheory
open Filter
open scoped BigOperators ENNReal

namespace SKUpper

public theorem W.K_II_rule_2b_e1e691e599bb.main :
    SKUpper.ReceivingRuleUnusedSideStatement := by
  intro Ω m P hP H hHm n c left right hc hr hleft hb hcond
  let term : Fin n → Ω → ℝ := fun j x => left x j * right x j - (c x j) ^ 2
  let r : Ω → ℝ := fun x => ∑ j, term j x
  let L : Ω → ℝ := fun x => ∑ j, c x j * (right x j - c x j)

  have hcCoord (j : Fin n) : Measurable[H] (fun x => c x j) := by
    exact (measurable_pi_apply j).comp hc
  have hrCoord (j : Fin n) : Measurable[H] (fun x => right x j) := by
    exact (measurable_pi_apply j).comp hr
  have hlCoord (j : Fin n) : Measurable[H] (fun x => left x j) := by
    exact (measurable_pi_apply j).comp hleft
  have hcFull (j : Fin n) : Measurable[m] (fun x => c x j) :=
    (hcCoord j).mono hHm le_rfl
  have hrFull (j : Fin n) : Measurable[m] (fun x => right x j) :=
    (hrCoord j).mono hHm le_rfl
  have hlFull (j : Fin n) : Measurable[m] (fun x => left x j) :=
    (hlCoord j).mono hHm le_rfl
  have hcSqMeasH (j : Fin n) : Measurable[H] (fun x => (c x j) ^ 2) :=
    (hcCoord j).pow_const 2
  have hcSqMeas (j : Fin n) : Measurable[m] (fun x => (c x j) ^ 2) :=
    (hcFull j).pow_const 2
  have hlrMeas (j : Fin n) : Measurable[m] (fun x => left x j * right x j) :=
    (hlFull j).mul (hrFull j)

  have hlInt (j : Fin n) : Integrable (fun x => left x j) P := by
    refine Integrable.of_bound (hlFull j).aestronglyMeasurable 1 ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs] using (hb x j).2.1

  have hcSqInt (j : Fin n) : Integrable (fun x => (c x j) ^ 2) P := by
    refine Integrable.of_bound (hcSqMeas j).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_pow, pow_two]
    exact mul_le_one₀ (hb x j).1 (abs_nonneg _) (hb x j).1
  have hlrInt (j : Fin n) : Integrable (fun x => left x j * right x j) P := by
    refine Integrable.of_bound (hlrMeas j).aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hb x j).2.1 (abs_nonneg _) (hb x j).2.2
  have htermInt (j : Fin n) : Integrable (term j) P := by
    dsimp [term]
    exact (hlrInt j).sub (hcSqInt j)

  have hprodCE (j : Fin n) :
      P[(fun x => left x j * right x j) | H] =ᵐ[P]
        (fun x => c x j * right x j) := by
    calc
      P[(fun x => left x j * right x j) | H] =ᵐ[P]
          P[(fun x => left x j) | H] * (fun x => right x j) :=
        condExp_mul_of_aestronglyMeasurable_right (hrCoord j).aestronglyMeasurable
          (hlrInt j) (hlInt j)
      _ =ᵐ[P] fun x => c x j * right x j := (hcond j).mul EventuallyEq.rfl
  have hcSqCE (j : Fin n) :
      P[(fun x => (c x j) ^ 2) | H] =ᵐ[P] (fun x => (c x j) ^ 2) := by
    exact EventuallyEq.of_eq <| condExp_of_stronglyMeasurable hHm
      (hcSqMeasH j).stronglyMeasurable (hcSqInt j)
  have htermCE (j : Fin n) :
      P[term j | H] =ᵐ[P] (fun x => c x j * right x j - (c x j) ^ 2) := by
    calc
      P[term j | H] =ᵐ[P]
          P[(fun x => left x j * right x j) | H] - P[(fun x => (c x j) ^ 2) | H] :=
        condExp_sub (hlrInt j) (hcSqInt j) H
      _ =ᵐ[P] fun x => c x j * right x j - (c x j) ^ 2 := (hprodCE j).sub (hcSqCE j)

  have hall : ∀ᵐ x ∂P, ∀ j : Fin n,
      P[term j | H] x = c x j * right x j - (c x j) ^ 2 :=
    ae_all_iff.2 htermCE
  have hsumCE : P[r | H] =ᵐ[P]
      (fun x => ∑ j, (c x j * right x j - (c x j) ^ 2)) := by
    have hsum := condExp_finsetSum (s := Finset.univ) (f := term)
      (fun j hj => htermInt j) H
    have hr_eq : r = ∑ j : Fin n, term j := by
      funext x
      simp [r, Finset.sum_apply]
    have hrCE : P[r | H] =ᵐ[P] (fun x => ∑ j, P[term j | H] x) := by
      rw [hr_eq]
      filter_upwards [hsum] with x hx
      rw [hx, Finset.sum_apply]
    calc
      P[r | H] =ᵐ[P] (fun x => ∑ j, P[term j | H] x) := hrCE
      _ =ᵐ[P] (fun x => ∑ j, (c x j * right x j - (c x j) ^ 2)) := by
        filter_upwards [hall] with x hx
        change (∑ j : Fin n, P[term j | H] x) =
          ∑ j : Fin n, (c x j * right x j - (c x j) ^ 2)
        exact Finset.sum_congr rfl (fun j hj => hx j)
  have hmain : P[r | H] =ᵐ[P] L := by
    calc
      P[r | H] =ᵐ[P]
          (fun x => ∑ j, (c x j * right x j - (c x j) ^ 2)) := hsumCE
      _ =ᵐ[P] L := by
        filter_upwards with x
        change (∑ j : Fin n, (c x j * right x j - (c x j) ^ 2)) =
          ∑ j : Fin n, c x j * (right x j - c x j)
        apply Finset.sum_congr rfl
        intro j hj
        ring

  have htermBound (j : Fin n) (x : Ω) : |term j x| ≤ 2 := by
    dsimp [term]
    calc
      |left x j * right x j - (c x j) ^ 2| ≤
          |left x j * right x j| + |(c x j) ^ 2| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        (by
          rw [abs_mul]
          exact mul_le_one₀ (hb x j).2.1 (abs_nonneg _) (hb x j).2.2)
        (by
          rw [abs_pow, pow_two]
          exact mul_le_one₀ (hb x j).1 (abs_nonneg _) (hb x j).1)
      _ = 2 := by norm_num
  have htermMeas (j : Fin n) : Measurable[m] (term j) := by
    dsimp [term]
    exact (hlrMeas j).sub (hcSqMeas j)
  have hrMeas : Measurable[m] r := by
    change Measurable[m] (fun x => ∑ j : Fin n, term j x)
    exact Finset.measurable_sum Finset.univ (fun j hj => htermMeas j)
  have hrMemLp : MemLp r 2 P := by
    apply MemLp.of_bound hrMeas.aestronglyMeasurable (∑ _ : Fin n, (2 : ℝ))
    filter_upwards with x
    rw [Real.norm_eq_abs]
    calc
      |r x| = |∑ j, term j x| := rfl
      _ ≤ ∑ j, |term j x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun j hj => htermBound j x

  constructor
  · exact hmain
  · calc
      lpNorm L 2 P = lpNorm (P[r | H]) 2 P := by
        simp only [lpNorm, eLpNorm_congr_ae hmain.symm]
      _ ≤ lpNorm r 2 P := hrMemLp.lpNorm_condExp_le_lpNorm (by norm_num)

end SKUpper
