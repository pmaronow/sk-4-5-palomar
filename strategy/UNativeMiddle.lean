module
public import UActualWidth
public import SKPortable.W.K_S_StandingSizeStatement_6eb867ff26b8.Main
public import SKUpper.Joint.Scales

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section

theorem centerRadius_rankDistanceSq (O : Trial) (C : ℝ → ℝ) {b : ℝ}
    (hC : IsCenter O.s C) (hb : CenterRadius O C b) :
    rankDistanceSq O.s (canonicalFreeRank O) C ≤ b^2 := by
  have hq : Measurable (canonicalFreeRank O) := (leftRankMono O).measurable
  have hf : AEStronglyMeasurable (fun x => (canonicalFreeRank O x - C x)^2) (freeRanks O.s) :=
    ((hq.sub hC.1).pow_const 2).aestronglyMeasurable
  have hBound : ∀ᵐ x ∂freeRanks O.s, (canonicalFreeRank O x - C x)^2 ≤ b^2 := by
    filter_upwards [hb.2] with x hx
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  let : IsFiniteMeasure (freeRanks O.s) := by unfold freeRanks; infer_instance
  unfold rankDistanceSq
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const _) hBound).trans ?_
  rw [integral_const,freeRanks,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,
    sub_zero,ENNReal.toReal_ofReal (by linarith [O.floorRange.2]),smul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [O.floorRange.1])

theorem nativeMiddleAttainment {β : ℝ} (hβ : 1 < β) (K : Constants β) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ ∈ Icc (middleStart n K.cutoff) (stableStart n),
      ∃ O : Trial, ∃ hNode : AtTimeSumNode n β ρ O, Ordinary O ∧
      ∃ μ : Profile O.s,
        let D := atProfile O μ
        Penalized D (middleCenter O) ∧
        SectionFive D (hNode.2.1.symm ▸ K : Constants D.β) .middle ∧
        rankDistanceSq O.s (canonicalFreeRank O) (middleCenter O) ≤ rampWeight n ^ 2 := by
  obtain ⟨N,hSize⟩ := standingSize_of_portable
    SKPortable.W.K_S_StandingSizeStatement_6eb867ff26b8.main β K hβ
  filter_upwards [eventually_ge_atTop N] with n hn
  let hS := hSize n hn
  intro ρ hρ
  have ht₀ : 0 < ρ := ((hS.2.1.trans hS.2.2.1).trans hS.2.2.2.1).trans_le hρ.1
  have ht₁ : ρ ≤ 1/2 := hρ.2.trans hS.2.2.2.2.2.1
  have hs : scheduledFloor n β ∈ Ioc (0:ℝ) (1/2) :=
    ⟨hS.2.2.2.2.2.2.2.1,hS.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨O,hN,hB,hT,hF,hOrd⟩ := native.attainment n β ρ (scheduledFloor n β)
    hS.1 hβ ⟨ht₀.le,ht₁.trans (by norm_num)⟩ hs
  let K' : Constants O.β := hB.symm ▸ K
  have hK₀ : K'.cutoff = K.cutoff := by unfold K'; cases hB; rfl
  have hStanding : Standing K' O.N := by rw [hN]; unfold K'; cases hB; exact hS
  have hWindow : MiddleWindow O K' := by
    refine ⟨hStanding, by rwa [hN,hB],?_⟩
    rwa [hN,hT,hK₀]
  obtain ⟨hC,hRadius,_⟩ := SKUpper.W.K_4_4_1_07da86cd398d.main O K'
    (hB.symm ▸ hβ) hWindow hOrd
  obtain ⟨μ,hPen⟩ := native.contact.1 O (middleCenter O) (hT.symm ▸ ht₀) hC
  let D := atProfile O μ
  refine ⟨O,⟨hN,hB,hT,hF⟩,hOrd,μ,hPen,?_,?_⟩
  · have hOrd' : atProfile D O.profile = O := by cases O; rfl
    exact ⟨hB.symm ▸ hβ,hN.symm ▸ hS.1,hWindow.1,hWindow.2.2,hWindow.2.1,
      ⟨O.profile, hOrd'.symm ▸ hOrd, hOrd'.symm ▸ hPen⟩⟩
  · exact (centerRadius_rankDistanceSq O _ hC hRadius).trans_eq (by rw [hN])

theorem nativeMiddleCenterPaid {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : hardStart n ≤ ρ)
    (hρ₁ : ρ ≤ 1) :
    ρ * rampWeight n ^ 2 ≤ pressureBudget n * (ρ / hardStart n)^(-(1/10000:ℝ)) := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < hardStart n := pow_pos (radius_pos hn) 2
  have ha := div_pos (hs.trans_le hρ) hs
  have han : ρ / hardStart n ≤ (n:ℝ) := by
    refine (div_le_div_of_nonneg_right hρ₁ hs.le).trans ?_
    unfold hardStart endpointWidth
    rw [one_div, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_neg hn0.le]
    conv_rhs => rw [← Real.rpow_one (n:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hPow := Real.rpow_le_rpow_of_nonpos ha han (by norm_num : -(1/10000:ℝ) ≤ 0)
  calc
    _ ≤ rampWeight n^2 := mul_le_of_le_one_left (sq_nonneg _) hρ₁
    _ = (n:ℝ)^(-(6:ℝ)) := by unfold rampWeight; rw [← Real.rpow_mul_natCast hn0.le]; norm_num
    _ ≤ (n:ℝ)^(-(4/5:ℝ)+ -(1/10000:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add hn0, ← radius_four]
      exact mul_le_mul_of_nonneg_left hPow (by positivity)

end
end SKSharp
