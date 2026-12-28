module
public import SKUpper.Statements.VI.StableMultiplierV2
import HexagonPaper.CurrentScalarStability
import QuantitativeFollowup.SmallIntervalLocalizedDefect
import QuantitativeFollowup.SmallIntervalNormalization

@[expose] public section
noncomputable section

open Set Filter QuantitativeFollowup QuantitativePaper
open scoped Topology

namespace SKUpper

private theorem stableSpeed_eq (D : Trial) :
    stableScalarSpeed D = followupScalarCoefficient D.N D.β D.ρ := by
  have hcast : ((D.N - 1 : ℕ) : ℝ) + 1 = (D.N : ℝ) := by
    have hN := D.positiveSize
    exact_mod_cast (show D.N - 1 + 1 = D.N by omega)
  change followupCavityD (D.N - 1) D.β D.ρ = _
  rw [followupCavityD_identity, hcast, followupScalarCoefficient]

private theorem stableResponse_le_of_multiplier (D : Trial) (h : StableOrdinary D)
    {δ : ℝ} (hδ : 0 ≤ δ) (hM : ∀ p : Level, stableMultiplier D p ≤ 1 + δ)
    (v : stableTransportSpace D) :
    inner ℝ v (stableResponse D (stableTimeRange D h) v) ≤ (1 + δ) * ‖v‖ ^ 2 := by
  let d := stableScalarSpeed D
  have hwindow : d ∈ Icc (D.β ^ 2 / 2) (D.β ^ 2) := by
    rw [show d = _ from stableSpeed_eq D]
    exact (followupScalarCoefficient_window D.N h.2.1 D.β D.ρ (stableTimeRange D h)).1
  have hd : 0 < d := (half_pos (sq_pos_of_pos D.positiveBeta)).trans_le hwindow.1
  have hsup : sSup (FRSB.GammaPrime (Real.sqrt d) D.profile.val '' Icc (0 : ℝ) 1) ≤ 1 + δ := by
    apply csSup_le (Set.image_nonempty.mpr (nonempty_Icc.mpr zero_le_one))
    rintro x ⟨q, hq, rfl⟩
    rw [← HexagonPaper.scalarVarianceK_eq_GammaPrime d hd]
    exact hM ⟨q, hq⟩
  have herr : HexagonPaper.currentScalarStabilityError d D.profile.val ≤ δ :=
    max_le hδ (sub_le_iff_le_add.mpr (by simpa [add_comm] using hsup))
  exact (HexagonPaper.currentScalarResponse_le_exact_error D.β D.positiveBeta
    D.profile.val d hwindow D.s (stableFloorRange D) D.profile.property v).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) (sq_nonneg _))

private theorem coarseStableDefect_le_invSqrt (β : ℝ) (hβ : 1 < β) :
    ∃ B : ℝ, 0 < B ∧ ∀ D : Trial, D.β = β → StableOrdinary D →
      defect D ≤ B * (D.N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  let K := smallIntervalClockConstant 1
  let L := smallIntervalLogConstant β
  have hK : 0 < K := smallIntervalClockConstant_pos 1 zero_le_one
  have hL : 0 < L := smallIntervalLogConstant_pos β hβ
  refine ⟨K * ((24 * L) ^ 2 + 2), by positivity, ?_⟩
  intro D hDβ h
  let n := (D.N : ℝ)
  let x := n * D.ρ
  let a := scheduledTilt D.N
  let M := x * β ^ 2
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hn2 : 2 ≤ n := by
    change (2 : ℝ) ≤ (D.N : ℝ)
    exact_mod_cast h.2.1
  have hn : 0 < n := Nat.cast_pos.mpr D.positiveSize
  have hn1 : 1 ≤ n := by linarith
  have hx : 0 < x := mul_pos hn (stableTimeRange D h).1
  have ha : 0 < a := Real.rpow_pos_of_pos hn _
  have hM : 0 < M := mul_pos hx (sq_pos_of_pos hβpos)
  have hs : a / β = D.s := by rw [h.2.2.1, scheduledFloor, hDβ]
  have hs' : D.s ∈ Ioo (0 : ℝ) 1 := ⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩
  have ht : oldTime D < 1 := sub_lt_self 1 (stableTimeRange D h).1
  have hopt (ν : Paper.ParisiMeasure) (hν : ν ∈ scalarFloor D.s) :
      vectorMeasureFunctional D.N D.profile.val D.β (oldTime D) D.s ≤
        vectorMeasureFunctional D.N ν D.β (oldTime D) D.s := h.2.2.2.2 ⟨ν, hν⟩
  have hnative := smallInterval_localized_defect D.positiveSize D.profile.val D.s D.β
    (oldTime D) D.positiveBeta.ne' ht hs' D.profile.property hopt 1 1 zero_le_one zero_le_one
    (fun v hv => by
      have hq := (parisiFreeQuantile D.profile.val D.s v).property.2
      linarith [D.floorRange.1, hv.1])
  dsimp only at hnative
  have hclock : (D.N : ℝ) * ((1 - oldTime D) * D.β ^ 2) = M := by
    dsimp only [oldTime, M, x, n]
    rw [hDβ]
    ring
  conv at hnative =>
    rhs
    rw [hclock, ← hs, Real.one_rpow, mul_one]
  have hMb : M ≤ β ^ 2 * n := by
    calc
      M ≤ n * 1 * β ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left D.timeRange.2 hn.le) (sq_nonneg _)
      _ = β ^ 2 * n := by ring
  have hlog : Real.log (2 + n) ≤ 24 * n ^ (1 / 12 : ℝ) := by
    have hsmall : (2 : ℝ) ^ (1 / 12 : ℝ) ≤ 2 := by
      convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 12 : ℝ) ≤ 1) using 1
      rw [Real.rpow_one]
    calc
      _ ≤ (2 + n) ^ (1 / 12 : ℝ) / (1 / 12 : ℝ) :=
        Real.log_le_rpow_div (by positivity) (by norm_num)
      _ ≤ (2 * n) ^ (1 / 12 : ℝ) / (1 / 12 : ℝ) := by
        gcongr
        linarith
      _ = (2 : ℝ) ^ (1 / 12 : ℝ) * n ^ (1 / 12 : ℝ) * 12 := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn.le]
        ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hn.le (1 / 12))]
  have hlogM : (1 + logPlus M) ^ 2 ≤ (24 * L) ^ 2 * n ^ (1 / 6 : ℝ) := by
    have hb := (smallInterval_log_bound n β M hn2 hβ hM hMb).trans
      (mul_le_mul_of_nonneg_left hlog hL.le)
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + logPlus M by linarith [logPlus_nonneg M]) hb 2
    calc
      _ ≤ (L * (24 * n ^ (1 / 12 : ℝ))) ^ 2 := h
      _ = (24 * L) ^ 2 * n ^ (1 / 6 : ℝ) := by
        rw [show L * (24 * n ^ (1 / 12 : ℝ)) = (24 * L) * n ^ (1 / 12 : ℝ) by ring,
          mul_pow, ← Real.rpow_two (n ^ (1 / 12 : ℝ)), ← Real.rpow_mul hn.le]
        norm_num
  have hxlow : n ^ (5 / 6 : ℝ) ≤ x := by
    calc
      _ = n * n ^ (-(1 / 6 : ℝ)) := by
        calc
          _ = n ^ (1 : ℝ) * n ^ (-(1 / 6 : ℝ)) := by rw [← Real.rpow_add hn]; norm_num
          _ = _ := by rw [Real.rpow_one]
      _ ≤ x := mul_le_mul_of_nonneg_left h.2.2.2.1.1 hn.le
  have hxa : n ^ (2 / 3 : ℝ) ≤ x * a := by
    calc
      _ ≤ n ^ (101 / 150 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = n ^ (5 / 6 : ℝ) * a := by
        change _ = n ^ (5 / 6 : ℝ) * n ^ (-(4 / 25 : ℝ))
        rw [← Real.rpow_add hn]
        norm_num
      _ ≤ x * a := mul_le_mul_of_nonneg_right hxlow ha.le
  have hthermal : (1 + logPlus M) ^ 2 / (x * a) ≤ (24 * L) ^ 2 * n ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ (24 * L) ^ 2 * n ^ (1 / 6 : ℝ) / (n ^ (2 / 3 : ℝ)) :=
        (div_le_div_of_nonneg_right hlogM (mul_nonneg hx.le ha.le)).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn _) hxa)
      _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hn]; norm_num
  have hvariance : x ^ (-(2 / 3 : ℝ)) * (1 + a ^ (-(1 / 3 : ℝ))) ≤
      2 * n ^ (-(1 / 2 : ℝ)) := by
    have haPow : a ^ (-(1 / 3 : ℝ)) = n ^ (4 / 75 : ℝ) := by
      change (n ^ (-(4 / 25 : ℝ))) ^ (-(1 / 3 : ℝ)) = _
      rw [← Real.rpow_mul hn.le]
      norm_num
    have hpow : x ^ (-(2 / 3 : ℝ)) ≤ n ^ (-(5 / 9 : ℝ)) := by
      simpa only [← Real.rpow_mul hn.le, show (5 / 6 : ℝ) * -(2 / 3) = -(5 / 9) by norm_num]
        using Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn _) hxlow
          (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    rw [haPow]
    calc
      _ ≤ n ^ (-(5 / 9 : ℝ)) * (2 * n ^ (4 / 75 : ℝ)) := by
        apply mul_le_mul hpow _ (by positivity) (Real.rpow_nonneg hn.le _)
        linarith [Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 4 / 75)]
      _ = 2 * n ^ (-(113 / 225 : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hn]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) (by norm_num)
  have hnormalize : β / (M * (a / β)) = 1 / (x * a) :=
    smallInterval_floor_normalization x β a hx hβpos ha
  have hterm : β * ((1 + logPlus M) ^ 2 / (M * (a / β))) ≤
      (24 * L) ^ 2 * n ^ (-(1 / 2 : ℝ)) := by
    rwa [← mul_div_assoc, mul_comm β, mul_div_assoc, hnormalize, mul_one_div]
  have hterm' : β * (M ^ (-(2 / 3 : ℝ)) * (1 + (a / β) ^ (-(1 / 3 : ℝ)))) ≤
      2 * n ^ (-(1 / 2 : ℝ)) := by
    calc
      _ = β * M ^ (-(2 / 3 : ℝ)) + β * M ^ (-(2 / 3 : ℝ)) * (a / β) ^ (-(1 / 3 : ℝ)) := by ring
      _ ≤ x ^ (-(2 / 3 : ℝ)) + x ^ (-(2 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ)) := by
        rw [smallInterval_third_normalization x β a hx hβpos ha]
        exact add_le_add (smallInterval_twoThird_le x β hx hβ.le) le_rfl
      _ ≤ _ := by simpa only [mul_add, mul_one] using hvariance
  have hD : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
    D.s D.β (oldTime D) (oldTimeBound D)
  calc
    defect D ≤ β * defect D := le_mul_of_one_le_left hD hβ.le
    _ ≤ K * (β * ((1 + logPlus M) ^ 2 / (M * (a / β))) +
        β * (M ^ (-(2 / 3 : ℝ)) * (1 + (a / β) ^ (-(1 / 3 : ℝ))))) := by
      have hp := mul_le_mul_of_nonneg_left hnative hβpos.le
      change β * defect D ≤ _ at hp
      rw [mul_left_comm, mul_add β] at hp
      exact hp
    _ ≤ K * (((24 * L) ^ 2 * n ^ (-(1 / 2 : ℝ))) + 2 * n ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hterm hterm') hK.le
    _ = _ := by ring

private theorem stableExcess_le_invSqrt
    (hExcess : OrdinaryScalarExcessStatement) (β : ℝ) (hβ : 1 < β) :
    ∃ A : ℝ, 0 < A ∧ ∃ N₀ : ℕ,
      ∀ D : Trial, N₀ ≤ D.N → D.β = β → StableOrdinary D →
        scalarExcess β D.profile.val ≤ A * (D.N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨A, hA, N₀, _, hExcess⟩ := hExcess β hβ
  obtain ⟨B, hB, hDefect⟩ := coarseStableDefect_le_invSqrt β hβ
  refine ⟨A * (B + 2), by positivity, N₀, ?_⟩
  intro D hN hDβ h
  let n : ℝ := D.N
  let a := scheduledTilt D.N
  have hn : 0 < n := Nat.cast_pos.mpr D.positiveSize
  have hn1 : 1 ≤ n := by
    change (1 : ℝ) ≤ (D.N : ℝ)
    exact_mod_cast (show 1 ≤ D.N from D.positiveSize)
  have hs : D.s = scheduledFloor D.N β := by simpa only [hDβ] using h.2.2.1
  have hn2 : n⁻¹ ^ 2 ≤ n ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one n, ← Real.rpow_mul_natCast hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have ha : 0 ≤ a := Real.rpow_nonneg hn.le _
  have hsa : D.s ≤ a := by
    rw [hs]
    exact div_le_self ha hβ.le
  have hs5 : D.s ^ 5 ≤ n ^ (-(1 / 2 : ℝ)) := by
    apply (pow_le_pow_left₀ D.floorRange.1.le hsa 5).trans
    change (n ^ (-(4 / 25 : ℝ))) ^ 5 ≤ _
    rw [← Real.rpow_mul_natCast hn.le]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hE := (hExcess D hDβ hN hs (stableTimeRange D h).1 h.2.2.2.2).1
  unfold paddedDefect at hE
  change scalarExcess β D.profile.val ≤ A * (defect D + n⁻¹ ^ 2 + D.s ^ 5) at hE
  calc
    _ ≤ A * (defect D + n⁻¹ ^ 2 + D.s ^ 5) := hE
    _ ≤ A * (B * n ^ (-(1 / 2 : ℝ)) + n ^ (-(1 / 2 : ℝ)) + n ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hDefect D hDβ h) hn2) hs5) hA.le
    _ = _ := by ring

theorem stableMultiplierUpperResponseFormV2_of_deps :
    OrdinaryScalarExcessStatement → PositiveMultiplierExcessStatement →
      StableMultiplierUpperResponseFormStatement := by
  intro hExcess hMultiplier β hβ
  have hb : 0 < β := zero_lt_one.trans hβ
  obtain ⟨A, hA, N₀, hE⟩ := stableExcess_le_invSqrt hExcess β hβ
  obtain ⟨C₀, hC₀, hMultiplier⟩ := hMultiplier β hβ
  let C := C₀ * (1 + β ^ 2)
  have hC : 0 < C := by dsimp [C]; positivity
  let B := C * (A ^ (2 / 5 : ℝ) + 1)
  have hsmall : Tendsto (fun n : ℕ => B * (n : ℝ) ^ (-(1 / 30 : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 30 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 30)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using h.const_mul B
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨C, hC, max N₀ N₁, ?_⟩
  intro D hN hDβ h
  dsimp only
  let e := scalarExcess β D.profile.val
  let n := (D.N : ℝ)
  let d := stableScalarSpeed D
  have hn : 0 < n := Nat.cast_pos.mpr D.positiveSize
  have hn1 : 1 ≤ n := by
    change (1 : ℝ) ≤ (D.N : ℝ)
    exact_mod_cast (show 1 ≤ D.N from D.positiveSize)
  have he : 0 ≤ e := sub_nonneg.mpr (by
    rw [Paper.parisiPDEValue_eq_finiteStep β hb.ne' 0]
    exact Paper.parisiValue_le_parisiPDEFunctional β hb.ne' 0 D.profile.val)
  have hepow : e ^ (2 / 5 : ℝ) ≤ A ^ (2 / 5 : ℝ) * n ^ (-(1 / 5 : ℝ)) := by
    have hpow := Real.rpow_le_rpow he (hE D ((le_max_left _ _).trans hN) hDβ h)
      (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hn.le _), ← Real.rpow_mul hn.le] at hpow
    simpa only [show -(1 / 2 : ℝ) * (2 / 5) = -(1 / 5) by norm_num] using hpow
  have hinvn : n⁻¹ ≤ n ^ (-(1 / 5 : ℝ)) := by
    rw [← Real.rpow_neg_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hbudget : C * (e ^ (2 / 5 : ℝ) + n⁻¹) ≤ D.ρ / 4 := by
    have hbnd := hN₁ D.N ((le_max_right _ _).trans hN)
    change B * n ^ (-(1 / 30 : ℝ)) ≤ 1 / 4 at hbnd
    calc
      _ ≤ C * (A ^ (2 / 5 : ℝ) * n ^ (-(1 / 5 : ℝ)) + n ^ (-(1 / 5 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hepow hinvn) hC.le
      _ = B * n ^ (-(1 / 30 : ℝ)) * stableStart D.N := by
        change _ = B * n ^ (-(1 / 30 : ℝ)) * n ^ (-(1 / 6 : ℝ))
        rw [mul_assoc B, ← Real.rpow_add hn]
        norm_num
        dsimp only [B]
        ring
      _ ≤ (1 / 4 : ℝ) * stableStart D.N :=
        mul_le_mul_of_nonneg_right hbnd (Real.rpow_nonneg hn.le _)
      _ ≤ D.ρ / 4 := by linarith [h.2.2.2.1.1]
  have hwindow := followupScalarCoefficient_window D.N h.2.1 D.β D.ρ (stableTimeRange D h)
  rw [← stableSpeed_eq, hDβ] at hwindow
  have hmult (q : Level) :
      max 0 (stableMultiplier D q - 1) ≤ C * (e ^ (2 / 5 : ℝ) + n⁻¹) := by
    change max 0 (HexagonPaper.scalarVarianceK d D.profile.val q - 1) ≤ _
    refine (hMultiplier d D.profile.val hwindow.1 q).trans ?_
    calc
      _ ≤ C₀ * (e ^ (2 / 5 : ℝ) + β ^ 2 * n⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (by
          simpa only [d, n, div_eq_mul_inv] using hwindow.2)) hC₀.le
      _ ≤ _ := by
        dsimp only [C]
        rw [mul_assoc C₀]
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        nlinarith only [mul_nonneg (sq_nonneg β) (Real.rpow_nonneg he (2 / 5 : ℝ)), inv_nonneg.mpr hn.le]
  refine ⟨hmult, hbudget, ?_⟩
  apply stableResponse_le_of_multiplier D h (div_nonneg (stableTimeRange D h).1.le (by norm_num))
  intro q
  have hq := (le_max_right 0 (stableMultiplier D q - 1)).trans ((hmult q).trans hbudget)
  linarith only [hq]

end SKUpper
