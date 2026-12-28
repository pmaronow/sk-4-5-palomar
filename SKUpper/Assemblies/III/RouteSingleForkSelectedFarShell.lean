module
public import SKUpper.Assemblies.III.SinglePrimitiveSelectedPrice
public import SKUpper.Assemblies.III.SingleForkFarShellV2
import all SKUpper.Assemblies.III.SingleForkFarShellV2
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SKUpper

open private nonordinary_clock farShell_subset_bandInterior measurableSet_farShell
  integrable_farDisplacement remainder_on_farShell farShell_displacement_le farShell_mass_le
  singleForkPrefixVariance_nonneg farShell_radius_le farShell_logSize_ge_one
  farShell_comparisonWidth_nonneg farShell_comparisonWidth_le farShell_rawQuadratic_le
  farShell_site_le from SKUpper.Assemblies.III.SingleForkFarShellV2

local instance (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite _ _

theorem selectedBothFreshQuadratic_on_farShell (primitive : SingleForkSelectedCorrectorPriceStatement)
    (transport : VarianceMapTransportStatement) (β : ℝ) (hβ : 1 < β) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
        ∀ (j m : ℕ) (far : ℝ),
          let I := farShell D j m far
          MeasurableSet I →
          Integrable (oneOriginalBothFreshQuadratic D) ((freeMeasure D).restrict I) ∧
          (∫ q in I, |oneOriginalBothFreshQuadratic D q| ∂freeMeasure D) ≤
            C * logSize D.N ^ k * (bandValue D.s j * paddedDefect D) := by
  obtain ⟨C, k, hC, hk, N₀, hPrimitive⟩ := primitive β hβ
  refine ⟨2 * C, k, by positivity, hk, N₀, ?_⟩
  intro D K tag hBeta hN hTag hTrial j m far I hI
  obtain ⟨binding, P, hMeas, hRead, hBound⟩ := hPrimitive D K tag hBeta hN hTag hTrial
  have hEq (q : Level) (hq : q ∈ physicalInterior) :
      P (varianceMap D q) = -oneOriginalBothFreshQuadratic D q := by
    rw [hRead q hq, binding.fresh hq]
  obtain ⟨clock, _⟩ := nonordinary_clock transport D K tag hTag hTrial
  obtain ⟨e, he⟩ := clock.2.2.2.1
  have hClock : Continuous (varianceMap D) := (funext he : (e : Level → Level) = varianceMap D) ▸ e.continuous
  have : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let η := (freeMeasure D).restrict I
  let B := C * logSize D.N ^ k * paddedDefect D
  have hDefect : 0 ≤ defect D := QuantitativePaper.vectorInterpolationDefect_nonneg
    D.positiveSize D.profile.val D.s D.β (oldTime D) (oldTimeBound D)
  have hLog : 0 < logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1 : ℝ) ≤ 2 + D.N)]
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hLog.le _))
    (add_nonneg hDefect (sq_nonneg _))
  have hSup (w : Level) : |P w| ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB).mp ((le_self_add).trans (hBound w))
  have hComp : Integrable (fun q => P (varianceMap D q)) η := by
    refine (integrable_const B).mono' (hMeas.comp hClock.measurable).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg hB] using Filter.Eventually.of_forall (fun q => hSup (varianceMap D q))
  have hInt : Integrable (oneOriginalBothFreshQuadratic D) η := by
    apply hComp.neg.congr
    filter_upwards [ae_restrict_mem hI] with q hq
    change -(P (varianceMap D q)) = oneOriginalBothFreshQuadratic D q
    rw [hEq q (farShell_subset_bandInterior D j m far hq).2, neg_neg]
  refine ⟨hInt, ?_⟩
  calc
    (∫ q, |oneOriginalBothFreshQuadratic D q| ∂η) ≤ ∫ _q, B ∂η := by
      apply integral_mono_ae hInt.abs (integrable_const B)
      filter_upwards [ae_restrict_mem hI] with q hq
      have h := hSup (varianceMap D q)
      rwa [hEq q (farShell_subset_bandInterior D j m far hq).2, abs_neg] at h
    _ = η.real univ * B := by rw [integral_const, smul_eq_mul]
    _ ≤ 2 * bandValue D.s j * B := mul_le_mul_of_nonneg_right (farShell_mass_le D j m far hI) hB
    _ = (2 * C) * logSize D.N ^ k * (bandValue D.s j * paddedDefect D) := by unfold B; ring

theorem singleForkStationarityFarShellParityV2_of_selectedCorrector
    (primitive : SingleForkSelectedCorrectorPriceStatement)
    (response : SingleForkResponseStatement) (remainder : SingleForkRemainderStatement)
    (transport : VarianceMapTransportStatement) (width : CommonRootWidthStatement)
    (slope : PenalizedSlopeSupportSlopeStatement) (thermal : BandThermalTraceStatement)
    (raw : SingleForkFarShellRawParityStatement) (mixed : SingleForkFarShellMixedPriceStatement) :
    SingleForkStationarityFarShellParityStatement := by
  intro β hβ
  obtain ⟨fa, Ca, hfa, hCa, Na, hRaw⟩ := raw β hβ
  obtain ⟨fq, Cq, kq, hfq, hCq, hkq, Nq, hMix⟩ := mixed β hβ
  obtain ⟨W, Ccmp, _, _, _, hW, hCcmp, _, _, _, _, widthOn⟩ := width β hβ
  obtain ⟨Ch, hCh, hThermal⟩ := thermal.2 β (zero_lt_one.trans hβ)
  obtain ⟨Cs, hCs, hResponse⟩ := response β hβ
  refine ⟨max fa fq, zero_lt_one.trans_le (hfa.trans (le_max_left _ _)), ?_⟩
  intro CΔ hCΔ
  obtain ⟨Cp, kp, hCp, _, Np, hPrimitive⟩ := selectedBothFreshQuadratic_on_farShell primitive transport β hβ
  obtain ⟨Cr, hCr, Nr, hRem⟩ := remainder_on_farShell remainder β CΔ hβ hCΔ
  let Ct := 4 * Ca * Ch * Ccmp * W
  let C := Cq + Ca + Ct + Cp + Cr + Cs * β ^ 2 + 2
  let k := max kq (max kp (max Cr (Ch + W)))
  refine ⟨C, k, by dsimp [C, Ct]; positivity, hkq.trans (le_max_left _ _),
    max Na (max Nq (max Np Nr)), ?_⟩
  intro D K tag hβD hN hFar htag hD j m hm
  dsimp only
  let I := farShell D j m K.far
  let η := (freeMeasure D).restrict I
  let v := bandValue D.s j
  let b := ((2 : ℝ) ^ m)⁻¹
  let M := clockMass D.N D.β D.ρ
  let Δ := comparisonWidth D tag CΔ CΔ
  let T := (1 + Δ / v) / M
  let P := v * paddedDefect D
  let V := b * integratedVariance D η
  let E := D.ρ * (∫ q, |expectedSelfOverlap D q - (q : ℝ)| ∂η)
  let L := logSize D.N ^ k
  obtain ⟨clock, mass⟩ := nonordinary_clock transport D K tag htag hD
  obtain ⟨e, he⟩ := clock.2.2.2.1
  have hClock : Continuous (varianceMap D) := (funext he : (e : Level → Level) = varianceMap D) ▸ e.continuous
  have hI : MeasurableSet I := measurableSet_farShell D j m K.far mass.2.2.2.1.measurable hClock.measurable
  refine ⟨hI, integrable_farDisplacement D clock.2.2.1 hClock I, ?_⟩
  change (∫ q, |singleForkFarDisplacement D q| ∂η) ≤ C * L * (P + T + V + E)
  have hTa : TaylorScalePrice D tag .oneOriginal j CΔ = T := by
    simp [TaylorScalePrice, T, Δ, M, v]
  have hβ0 := D.positiveBeta
  have hρ := clock.1.1
  have hv : 0 < v := by
    unfold v bandValue
    exact mul_pos (by positivity) D.floorRange.1
  have hM : 0 < M := by
    have hN0 : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
    dsimp [M, clockMass, fieldSpeed]
    positivity
  have hΔ : 0 ≤ Δ := farShell_comparisonWidth_nonneg D tag hCΔ
  have hT : 0 ≤ T := div_nonneg (add_nonneg zero_le_one (div_nonneg hΔ hv.le)) hM.le
  have hP : 0 ≤ P := mul_nonneg hv.le (add_nonneg
    (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s
      D.β (oldTime D) (oldTimeBound D)) (sq_nonneg _))
  have hV : 0 ≤ V := mul_nonneg (by dsimp [b]; positivity)
    (integral_nonneg (singleForkPrefixVariance_nonneg D))
  have hE : 0 ≤ E := mul_nonneg hρ.le (integral_nonneg fun _ => abs_nonneg _)
  have hlog := farShell_logSize_ge_one D.N
  have hL : 1 ≤ L := Real.one_le_rpow hlog (hkq.trans (le_max_left _ _))
  have hA : 0 ≤ P + T + V + E := by positivity
  by_cases hOcc : I.Nonempty
  · obtain ⟨q, hq⟩ := hOcc
    have hRadius := farShell_radius_le D j m K.far (comparisonWidth D tag W W) Ccmp
      mass (widthOn D K hβD.symm tag hD).2.1 (zero_le_one.trans hCcmp) hq
    have hWScale : 1 ≤ W * logSize D.N ^ W :=
      hW.trans (le_mul_of_one_le_right (zero_le_one.trans hW)
        (Real.one_le_rpow hlog (zero_le_one.trans hW)))
    have hBT : b / (M * v) ≤ 2 * Ccmp * (W * logSize D.N ^ W) * T := by
      have hUpper : b ≤ 2 * Ccmp * (W * logSize D.N ^ W) * (v + Δ) := calc
        _ ≤ Ccmp * (2 * v + comparisonWidth D tag W W) := hRadius
        _ ≤ Ccmp * (2 * v + (W * logSize D.N ^ W) * Δ) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (farShell_comparisonWidth_le D tag hW hCΔ))
            (zero_le_one.trans hCcmp)
        _ ≤ Ccmp * (2 * (W * logSize D.N ^ W) * (v + Δ)) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hCcmp)
          nlinarith [mul_le_mul_of_nonneg_right hWScale hv.le,
            mul_nonneg (zero_le_one.trans hWScale) hΔ]
        _ = _ := by ring
      calc
        _ ≤ (2 * Ccmp * (W * logSize D.N ^ W) * (v + Δ)) / (M * v) :=
          div_le_div_of_nonneg_right hUpper (mul_pos hM hv).le
        _ = _ := by dsimp only [T]; field_simp [ne_of_gt hM, ne_of_gt hv]
    have hNa := (le_max_left Na _).trans hN
    have hN' := (le_max_right Na _).trans hN
    have hNq := (le_max_left Nq _).trans hN'
    have hN'' := (le_max_right Nq _).trans hN'
    have hNp := (le_max_left Np Nr).trans hN''
    have hNr := (le_max_right Np Nr).trans hN''
    obtain ⟨hRawMeas, hRawPoint⟩ := hRaw D K tag hβD hNa ((le_max_left _ _).trans hFar) htag hD j m hm
    obtain ⟨hMixInt, hMixPrice⟩ := hMix D K tag hβD hNq ((le_max_right _ _).trans hFar) htag hD j m hm
    obtain ⟨hBoth, hBothPrice⟩ := hPrimitive D K tag hβD hNp htag hD j m K.far hI
    obtain ⟨hHigher, hHigherPrice⟩ := hRem D K tag hβD.symm hNr htag hD j m K.far hI
    have hH : 0 ≤ Ch * logSize D.N ^ Ch := by positivity
    obtain ⟨hRawInt, hRawPrice⟩ := farShell_rawQuadratic_le hCa.le hH hI hM
      (hThermal D hβD.symm (singleForkMomentTrial_of_penalizedSlope slope D K tag htag hD)).1
      hRawMeas hRawPoint
    have hQeq : singleForkNearQuadratic D = fun t =>
        singleForkFarMixedQuadratic D t + singleForkFarBothOriginalQuadratic D t := by
      funext t
      exact (sub_add_cancel _ _).symm
    have hQuad : Integrable (singleForkNearQuadratic D) η := by
      rw [hQeq]
      exact hMixInt.add hRawInt
    have hQsplit : (∫ t, |singleForkNearQuadratic D t| ∂η) ≤
        (∫ t, |singleForkFarMixedQuadratic D t| ∂η) +
          (∫ t, |singleForkFarBothOriginalQuadratic D t| ∂η) := by
      rw [← integral_add hMixInt.abs hRawInt.abs]
      apply integral_mono_ae hQuad.abs (hMixInt.abs.add hRawInt.abs)
      exact .of_forall fun t => by rw [hQeq]; exact abs_add_le _ _
    have hExpansion (p : Level) (hp : prescribedOriginal D p) :=
      (hResponse D K tag hβD.symm ⟨hD.1, hD.2.1, hD⟩ p hp).2
    have hDispPrice := farShell_displacement_le D K tag hD clock j m K.far Cs hCs.le
      hExpansion hI hQuad hBoth hHigher
    have hLq : logSize D.N ^ kq ≤ L := Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    have hLp : logSize D.N ^ kp ≤ L := Real.rpow_le_rpow_of_exponent_le hlog
      ((le_max_left _ _).trans (le_max_right _ _))
    have hLr : logSize D.N ^ Cr ≤ L := Real.rpow_le_rpow_of_exponent_le hlog
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hLt : logSize D.N ^ (Ch + W) ≤ L := Real.rpow_le_rpow_of_exponent_le hlog
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hInv : M⁻¹ ≤ T := by
      unfold T
      rw [← one_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hΔ hv.le)) hM.le
    have hMixB : (∫ t, |singleForkFarMixedQuadratic D t| ∂η) ≤ Cq * L * T := calc
      _ ≤ Cq * logSize D.N ^ kq / M := hMixPrice
      _ ≤ Cq * logSize D.N ^ kq * T := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hInv (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLq hCq.le) hT
    have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
    have hRawB : (∫ t, |singleForkFarBothOriginalQuadratic D t| ∂η) ≤ Ca * V + Ct * L * T := calc
      _ ≤ Ca * V + 2 * Ca * (Ch * logSize D.N ^ Ch) * (b / (M * v)) := hRawPrice
      _ ≤ Ca * V + 2 * Ca * (Ch * logSize D.N ^ Ch) *
          (2 * Ccmp * (W * logSize D.N ^ W) * T) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hBT (by positivity))
      _ = Ca * V + Ct * logSize D.N ^ (Ch + W) * T := by
        rw [Real.rpow_add (zero_lt_one.trans_le hlog)]
        dsimp only [Ct]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLt hCt) hT)
    have hBothB : (∫ t, |oneOriginalBothFreshQuadratic D t| ∂η) ≤ Cp * L * P :=
      hBothPrice.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLp hCp.le) hP)
    have hRemB : (∫ t, |signedHigherRemainder D .oneOriginal t t| ∂η) ≤ Cr * L * T := by
      rw [hTa] at hHigherPrice
      exact hHigherPrice.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLr hCr.le) hT)
    have hSite : Cs / (D.N : ℝ) ≤ Cs * β ^ 2 * T := by
      rw [hβD]
      exact farShell_site_le D hCs.le hv.le hΔ hM
    let A := P + T + V + E
    have hPA : P ≤ A := by dsimp [A]; linarith only [hT, hV, hE]
    have hTA : T ≤ A := by dsimp [A]; linarith only [hP, hV, hE]
    have hVA : V ≤ L * A := by
      exact (show V ≤ A from by dsimp [A]; linarith only [hP, hT, hE]).trans (le_mul_of_one_le_left hA hL)
    have hEA : E ≤ L * A := by
      exact (show E ≤ A from by dsimp [A]; linarith only [hP, hT, hV]).trans (le_mul_of_one_le_left hA hL)
    have hSiteA : Cs * β ^ 2 * T ≤ (Cs * β ^ 2) * L * A := by
      rw [mul_assoc (Cs * β ^ 2) L A]
      exact mul_le_mul_of_nonneg_left (hTA.trans (le_mul_of_one_le_left hA hL))
        (mul_nonneg hCs.le (sq_nonneg _))
    calc
      _ ≤ (∫ t, |singleForkNearQuadratic D t| ∂η) +
          (∫ t, |oneOriginalBothFreshQuadratic D t| ∂η) +
          (∫ t, |signedHigherRemainder D .oneOriginal t t| ∂η) + Cs / (D.N : ℝ) + 2 * E := by
        simpa only [E, I, η, singleForkNearQuadratic, mul_assoc] using hDispPrice
      _ ≤ Cq * L * T + (Ca * V + Ct * L * T) + Cp * L * P + Cr * L * T + Cs * β ^ 2 * T + 2 * E :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (hQsplit.trans (add_le_add hMixB hRawB)) hBothB) hRemB) hSite) le_rfl
      _ ≤ Cq * L * A + (Ca * (L * A) + Ct * L * A) + Cp * L * A + Cr * L * A +
          (Cs * β ^ 2) * L * A + 2 * (L * A) := by
        gcongr
      _ = _ := by change _ = C * L * A; dsimp only [C]; ring
  · have hEmpty : I = ∅ := Set.not_nonempty_iff_eq_empty.mp hOcc
    have hZero : (∫ q, |singleForkFarDisplacement D q| ∂η) = 0 := by simp [η, hEmpty]
    rw [hZero]
    exact mul_nonneg (mul_nonneg (by dsimp [C, Ct]; positivity) (zero_le_one.trans hL)) hA

end SKUpper
