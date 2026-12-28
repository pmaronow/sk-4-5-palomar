module
public import SX.Short.Statements.Mask

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank
open scoped Classical

private theorem integratedVariance_nonneg_aux (D : Trial) (ν : Measure Level) :
    0 ≤ integratedVariance D ν := by
  unfold integratedVariance
  exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

private theorem grow_right (C K Y y : ℝ) (hK : 0 ≤ K) (hY : 0 ≤ Y) (h : y ≤ C*Y) :
    y ≤ (C+K)*Y := by
  have h2 : 0 ≤ K*Y := mul_nonneg hK hY
  have h3 : (C+K)*Y = C*Y + K*Y := by ring
  linarith

private theorem grow_left (C K Y y : ℝ) (hC : 0 ≤ C) (hY : 0 ≤ Y) (h : y ≤ K*Y) :
    y ≤ (C+K)*Y := by
  have h2 : 0 ≤ C*Y := mul_nonneg hC hY
  have h3 : (C+K)*Y = C*Y + K*Y := by ring
  linarith

private theorem grow_mid (C K L X y : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hX : 0 ≤ X)
    (h : y ≤ C*L*X) : y ≤ (C+K)*L*X := by
  have h2 : 0 ≤ K*L*X := mul_nonneg (mul_nonneg hK hL) hX
  have h3 : (C+K)*L*X = C*L*X + K*L*X := by ring
  linarith

private theorem earlyMeanLog_short_nonneg (D : Trial) (j : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    0 ≤ earlyMeanLog D true j k := by
  have h1 : (1:ℝ) ≤ 1 + (j:ℝ) := by
    have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
    linarith
  have h2 : (1:ℝ) ≤ (1 + (j:ℝ))^k := Real.one_le_rpow h1 hk
  show 0 ≤ (1 + (j:ℝ))^k
  exact le_trans zero_le_one h2

private theorem earlyMeanScale_short_nonneg (D : Trial) (hA : 0 ≤ D.ρ/hardStart D.N) (j : ℕ) :
    0 ≤ earlyMeanScale D true j := by
  have h3 : 0 ≤ radius D.N ^ 3 := pow_nonneg (radius_pos D.positiveSize).le 3
  have hp1 : 0 ≤ (D.ρ/hardStart D.N) ^ (-(7/1000:ℝ)) := Real.rpow_nonneg hA _
  have hp2 : 0 ≤ (D.ρ/hardStart D.N) ^ (-(10:ℝ)) := Real.rpow_nonneg hA _
  show 0 ≤ radius D.N ^ 3 * (D.ρ/hardStart D.N) ^ (-(7/1000:ℝ)) +
    radius D.N ^ 3 * (D.ρ/hardStart D.N) ^ (-(10:ℝ)) * ((2:ℝ)^j) ^ 2
  exact add_nonneg (mul_nonneg h3 hp1) (mul_nonneg (mul_nonneg h3 hp2) (sq_nonneg _))

private theorem baseLoss_nonneg_aux {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 ≤ x.baseLoss := by
  have hQ : 0 ≤ pressureBudget x.D.N := by
    unfold pressureBudget
    positivity
  have hA1 : 0 ≤ x.A := le_trans zero_le_one x.one
  unfold ShortCase.baseLoss
  exact mul_nonneg hQ (Real.rpow_nonneg hA1 _)

private theorem loss_nonneg_aux {s : ShortScope} {n : ℕ} (x : ShortCase s n) (T : ℝ)
    (hT : 0 ≤ T) (j : ℕ) : 0 ≤ x.loss T j := by
  have hρ : 0 ≤ x.D.ρ := x.D.timeRange.1
  have hpv : ∀ ν : Measure Level, 0 ≤ x.pv ν := fun ν =>
    mul_nonneg hρ (integratedVariance_nonneg_aux x.D _)
  have hrank : 0 ≤ x.rankLoss T j :=
    div_nonneg (mul_nonneg hT (baseLoss_nonneg_aux x)) (sq_nonneg _)
  unfold ShortCase.loss
  dsimp only
  refine add_nonneg (add_nonneg hrank (hpv _)) ?_
  split_ifs
  · exact hpv _
  · exact le_rfl

public theorem ShortMaskPackage : SKSharp.ShortMaskPackageStatement := by
  unfold SKSharp.ShortMaskPackageStatement
  intro s n x T J P C k hT hJ hC hk hSrc hPart hSum hOm
  have hK : 0 ≤ 14*T+3*J := by linarith
  have hA1 : 0 ≤ x.A := le_trans zero_le_one x.one
  have hM : 0 ≤ clockMass x.D.N x.D.β x.D.ρ := by
    unfold clockMass fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) x.D.timeRange.1)
  have hQ : 0 ≤ pressureBudget x.D.N := by
    unfold pressureBudget
    positivity
  refine ⟨x.geometry.2.2.2.2.2.1, hSrc.primitive.meas, hSrc.primitive.bdd,
    hSrc.primitive.bv, ?_, ?_, ?_⟩
  · exact grow_right C (14*T+3*J) (x.M^(-(2/3:ℝ))) _ hK (Real.rpow_nonneg hM _)
      hSrc.primitive.price
  · intro I
    have h := grow_left C (14*T+3*J) (pressureBudget x.D.N * x.A^(-(1/2000:ℝ))) _
      (zero_le_one.trans hC) (mul_nonneg hQ (Real.rpow_nonneg hA1 _)) (hSum I)
    exact h.trans_eq (mul_assoc _ _ _).symm
  · intro j E b hTest hMeas hb0 hb1 hae
    by_cases hne : E.Nonempty
    · have hT' : x.Tests j E b := by
        unfold ShortCase.Tests
        exact ⟨hTest, hMeas, hne, hb0, hb1, hae⟩
      obtain ⟨hInt, hBound⟩ := hSrc.total (x.take E j) j b ((hPart.cover j E b hT').1)
      refine ⟨x.θ (x.take E j) j, ?_, ?_, hInt, ?_⟩
      · exact (shortMeanSelected_dom (x.take E j) x.r x.A x.d j).trans
          (Measure.restrict_le_self : (x.η₀.restrict E).restrict (x.good j) ≤ x.η₀.restrict E)
      · exact hOm j E b hT'
      · exact grow_mid C (14*T+3*J) (earlyMeanLog x.D true j k)
          (earlyMeanScale x.D true j + b*integratedVariance x.D (x.θ (x.take E j) j)) _
          hK (earlyMeanLog_short_nonneg x.D j k hk)
          (add_nonneg (earlyMeanScale_short_nonneg x.D hA1 j)
            (mul_nonneg hb0 (integratedVariance_nonneg_aux _ _)))
          hBound
    · have hE : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hE
      refine ⟨0, bot_le, ?_, integrable_zero_measure, ?_⟩
      · rw [Measure.restrict_empty, Measure.sub_zero]
        simpa only [integratedVariance, integral_zero_measure, mul_zero] using
          loss_nonneg_aux x T hT j
      · rw [integral_zero_measure]
        have hCK : 0 ≤ C + (14*T+3*J) := by linarith
        exact mul_nonneg (mul_nonneg hCK (earlyMeanLog_short_nonneg x.D j k hk))
          (add_nonneg (earlyMeanScale_short_nonneg x.D hA1 j)
            (mul_nonneg hb0 (integratedVariance_nonneg_aux _ _)))

end SKSharp.Short.Proofs
