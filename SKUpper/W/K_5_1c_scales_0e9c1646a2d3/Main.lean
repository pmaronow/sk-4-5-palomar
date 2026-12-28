module
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.II.ImageProfileExcess
public import SKUpper.Statements.I.HardTrialBudget
public import SKUpper.Statements.I.MiddleTrialConstruction
public import SKUpper.Statements.I.OrdinaryShell
public import SKUpper.Statements.II.CommonRootWidthParts

namespace SKUpper.W.K_5_1c_scales_0e9c1646a2d3

private theorem excess_nonneg {β : ℝ} (hβ : 0 < β) (μ : Paper.ParisiMeasure) :
    0 ≤ scalarExcess β μ := by
  unfold scalarExcess Paper.parisiPDEValue
  exact sub_nonneg.mpr (csInf_le (Paper.bddBelow_parisiPDESet β hβ.ne' 0) ⟨μ, rfl⟩)

private theorem trial_defect_nonneg (D : Trial) : 0 ≤ defect D :=
  QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize
    D.profile.val D.s D.β (oldTime D) (oldTimeBound D)

private theorem fifth_pow {s : ℝ} (hs : 0 ≤ s) : (s ^ 5) ^ (1 / 5 : ℝ) = s := by
  rw [← Real.rpow_natCast_mul hs]
  norm_num

private theorem fifth_mul_le {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hC : 1 ≤ C) (h : x ≤ C * y) : x ^ (1 / 5 : ℝ) ≤ C * y ^ (1 / 5 : ℝ) := by
  calc
    _ ≤ (C * y) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow hx h (by norm_num)
    _ = C ^ (1 / 5 : ℝ) * y ^ (1 / 5 : ℝ) := Real.mul_rpow (zero_le_one.trans hC) hy
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hC (show (1 / 5 : ℝ) ≤ 1 by norm_num))
      (Real.rpow_nonneg hy _)

private theorem root_le_mul {β y C : ℝ} {μ : Paper.ParisiMeasure}
    (he : 0 ≤ scalarExcess β μ) (hy : 0 ≤ y) (hC : 1 ≤ C)
    (h : scalarExcess β μ ≤ C * y) : rootWidthTerm β μ ≤ C * y ^ (1 / 5 : ℝ) :=
  (min_le_right _ _).trans (fifth_mul_le he hy hC h)

private theorem logSize_ge_one (N : ℕ) : 1 ≤ logSize N := by
  unfold logSize
  exact le_add_of_nonneg_right (Real.log_nonneg
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_add_of_nonneg_right (Nat.cast_nonneg N))))

private theorem hard_start_power (N : ℕ) :
    hardStart N = (N : ℝ) ^ (-(2 / 5 : ℝ)) := by
  unfold hardStart endpointWidth
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  congr 1
  norm_num

private theorem base_fifth_le {N : ℕ} {β ρ : ℝ} (hN : 1 ≤ (N : ℝ)) (hβ : 1 < β)
    (hρ : hardStart N / 2 ≤ ρ) :
    baseDefect N β ρ ^ (1 / 5 : ℝ) ≤ 2 * (N : ℝ) ^ (-(2 / 25 : ℝ)) := by
  have hn : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  have hρ₀ : 0 ≤ ρ := (show 0 ≤ hardStart N / 2 by
    rw [hard_start_power]
    positivity).trans hρ
  have hβ₂ : 1 ≤ β ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hβ.le 2
  have hpower : (N : ℝ) * (N : ℝ) ^ (-(2 / 5 : ℝ)) = (N : ℝ) ^ (3 / 5 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hn]
    congr 1
    norm_num
  have hclock : (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) ≤ clockMass N β ρ := by
    calc
      _ = (N : ℝ) * (hardStart N / 2) := by rw [hard_start_power, ← hpower]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hρ.trans (le_mul_of_one_le_left hρ₀ hβ₂)) hn.le
  have hmin : 0 < (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) := by positivity
  have hmass := hmin.trans_le hclock
  have hhalf : (1 / 2 : ℝ) ^ (-(2 / 15 : ℝ)) = (2 : ℝ) ^ (2 / 15 : ℝ) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    norm_num
  have htwo : (2 : ℝ) ^ (2 / 15 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ 2 by norm_num) (show (2 / 15 : ℝ) ≤ 1 by norm_num)
  calc
    _ = clockMass N β ρ ^ (-(2 / 15 : ℝ)) := by
      unfold baseDefect
      rw [← Real.rpow_mul hmass.le]
      congr 1
      norm_num
    _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ)) ^ (-(2 / 15 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hmin hclock (by norm_num)
    _ = (2 : ℝ) ^ (2 / 15 : ℝ) * (N : ℝ) ^ (-(2 / 25 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hn.le _),
        hhalf, ← Real.rpow_mul hn.le]
      congr 2
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hn.le _)

private theorem base_nonneg (D : Trial) (β : ℝ) : 0 ≤ baseDefect D.N β D.ρ := by
  unfold baseDefect clockMass fieldSpeed
  exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)) _

private theorem scheduled_width_sq {D : Trial} {β : ℝ} (hβ : 1 < β)
    (hρ : hardStart D.N / 2 ≤ D.ρ) (hs : D.s = scheduledFloor D.N β) :
    (D.s + baseDefect D.N β D.ρ ^ (1 / 5 : ℝ) + (D.N : ℝ)⁻¹) ^ 2 / D.s ≤ 16 * β := by
  have hN : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hn : 0 < (D.N : ℝ) := zero_lt_one.trans_le hN
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  let v := (D.N : ℝ) ^ (-(2 / 25 : ℝ))
  have htilt : scheduledTilt D.N = v ^ 2 := by
    dsimp [scheduledTilt, v]
    rw [← Real.rpow_mul_natCast hn.le]
    congr 1
    norm_num
  have hfloor : D.s ≤ v := by
    rw [hs, scheduledFloor, scheduledTilt]
    exact (div_le_self (Real.rpow_nonneg hn.le _) hβ.le).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hinv : (D.N : ℝ)⁻¹ ≤ v := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hbase : baseDefect D.N β D.ρ ^ (1 / 5 : ℝ) ≤ 2 * v := base_fifth_le hN hβ hρ
  have hroot := Real.rpow_nonneg (base_nonneg D β) (1 / 5 : ℝ)
  have hs₀ := D.floorRange.1
  apply (div_le_iff₀ hs₀).mpr
  calc
    _ ≤ (4 * v) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hfloor, hinv, hbase]) 2
    _ = 16 * β * D.s := by
      rw [hs, scheduledFloor, htilt]
      field_simp
      ring

private theorem middle_image_root {D : Trial} {β C : ℝ} (hD : D.β = β)
    (hC : 1 ≤ C) (hTwo : 2 ≤ C) (hβC : β ^ 2 / 2 ≤ C)
    (hRamp : ((rampWeight D.N) ^ 2) ^ (1 / 5 : ℝ) ≤ D.s)
    (hE : 0 ≤ scalarExcess β D.profile.val) (hI : 0 ≤ scalarExcess β (imageProfile D))
    (himage : scalarExcess β (imageProfile D) ≤ scalarExcess β D.profile.val +
      β * Real.sqrt (scalarExcess β D.profile.val) * rampWeight D.N + β ^ 2 / 4 * rampWeight D.N ^ 2) :
    rootWidthTerm β (imageProfile D) ≤ C * uninflatedWidth D := by
  let E := scalarExcess β D.profile.val
  let r := rampWeight D.N
  have hr : 0 ≤ r ^ 2 := sq_nonneg _
  have hs : 0 ≤ D.s := D.floorRange.1.le
  have hi : 0 ≤ (D.N : ℝ)⁻¹ := by positivity
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  by_cases hcap : E ^ (1 / 5 : ℝ) ≤ 1
  · have hR : rootWidthTerm β D.profile.val = E ^ (1 / 5 : ℝ) := min_eq_right hcap
    have hYoung : β * Real.sqrt E * r ≤ E + β ^ 2 / 4 * r ^ 2 := by
      have hsq : (Real.sqrt E) ^ 2 = E := Real.sq_sqrt hE
      nlinarith only [sq_nonneg (Real.sqrt E - β * r / 2), hsq]
    have hbound : scalarExcess β (imageProfile D) ≤ C * (E + r ^ 2) := by
      change scalarExcess β (imageProfile D) ≤ E + β * Real.sqrt E * r + β ^ 2 / 4 * r ^ 2 at himage
      calc
        _ ≤ 2 * E + β ^ 2 / 2 * r ^ 2 := by linarith only [himage, hYoung]
        _ ≤ C * E + C * r ^ 2 := add_le_add (mul_le_mul_of_nonneg_right hTwo hE)
          (mul_le_mul_of_nonneg_right hβC hr)
        _ = _ := (mul_add _ _ _).symm
    calc
      _ ≤ C * (E + r ^ 2) ^ (1 / 5 : ℝ) := root_le_mul hI (add_nonneg hE hr) hC hbound
      _ ≤ C * (E ^ (1 / 5 : ℝ) + (r ^ 2) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow hE hr (by norm_num) (by norm_num)) hC₀
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC₀
        rw [uninflatedWidth, hD, hR]
        change (r ^ 2) ^ (1 / 5 : ℝ) ≤ D.s at hRamp
        linarith only [hRamp, hi]
  · have hU : 1 ≤ uninflatedWidth D := by
      rw [uninflatedWidth, hD, show rootWidthTerm β D.profile.val = 1 from
        min_eq_left (le_of_not_ge hcap)]
      linarith only [hs, hi]
    exact (min_le_left _ _).trans (hU.trans
      (le_mul_of_one_le_left (zero_le_one.trans hU) hC))

public theorem main :
    SKUpper.VarianceMapTransportStatement →
    SKUpper.ImageProfileExcessStatement →
    SKUpper.HardTrialBudgetStatement →
    SKUpper.MiddleTrialConstructionStatement →
    SKUpper.OrdinaryShellStatement →
    SKUpper.CommonRootWidthScalesStatement := by
  intro variance image hard middle ordinary β hβ
  obtain ⟨Cimage, _, imageBudget⟩ := image.2.2 β hβ
  obtain ⟨Chard, _, hardBudget⟩ := hard β hβ
  obtain ⟨Cmiddle, hCmiddle, middleBudget⟩ := middle.2.1 β hβ
  obtain ⟨Cordinary, _, N₀, _, ordinaryBudget⟩ := ordinary β hβ
  let CΔ := max (2 : ℝ) (max (β ^ 2 / 2) (max Chard (max Cimage Cordinary)))
  have hTwo : 2 ≤ CΔ := le_max_left _ _
  have hCΔ : 1 ≤ CΔ := (by norm_num : (1 : ℝ) ≤ 2).trans hTwo
  have hCΔ₀ := zero_le_one.trans hCΔ
  have hBetaC : β ^ 2 / 2 ≤ CΔ := by simp [CΔ, le_max_iff]
  have hHardC : Chard ≤ CΔ := by simp [CΔ, le_max_iff]
  have hImageC : Cimage ≤ CΔ := by simp [CΔ, le_max_iff]
  have hOrdinaryC : Cordinary ≤ CΔ := by simp [CΔ, le_max_iff]
  let A := CΔ * (CΔ + 1)
  let Cscale := max (3 : ℝ) (max A (16 * β * A ^ 2))
  have hScaleThree : 3 ≤ Cscale := le_max_left _ _
  have hScaleA : A ≤ Cscale := (le_max_left _ _).trans (le_max_right _ _)
  have hScaleSq : 16 * β * A ^ 2 ≤ Cscale := (le_max_right _ _).trans (le_max_right _ _)
  have hScale : 0 < Cscale := (by norm_num : (0 : ℝ) < 3).trans_le hScaleThree
  refine ⟨CΔ, Cscale, 2 * CΔ, Cmiddle, hCΔ, hScale,
    mul_nonneg (by norm_num) hCΔ₀, hCmiddle, N₀, ?_⟩
  intro D K hD tag hSection
  dsimp only
  let L := logSize D.N
  let F := CΔ * L ^ CΔ
  let b := baseDefect D.N β D.ρ ^ (1 / 5 : ℝ)
  let W := D.s + b + (D.N : ℝ)⁻¹
  let U := uninflatedWidth D
  let E := scalarExcess β D.profile.val
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hE : 0 ≤ E := excess_nonneg hβ₀ _
  have hI : 0 ≤ scalarExcess β (imageProfile D) := excess_nonneg hβ₀ _
  have hDefect := trial_defect_nonneg D
  have hPadded : 0 ≤ paddedDefect D := add_nonneg hDefect (sq_nonneg _)
  have hs := D.floorRange.1
  have hi : 0 ≤ (D.N : ℝ)⁻¹ := by positivity
  have hBase := base_nonneg D β
  have hb : 0 ≤ b := Real.rpow_nonneg hBase _
  have hW : 0 ≤ W := add_nonneg (add_nonneg hs.le hb) hi
  have hR : 0 ≤ rootWidthTerm β D.profile.val := le_min zero_le_one (Real.rpow_nonneg hE _)
  have hU : U = D.s + rootWidthTerm β D.profile.val + (D.N : ℝ)⁻¹ := by
    simp only [U, uninflatedWidth, hD]
  have hU₀ : 0 ≤ U := by rw [hU]; positivity
  have hL : 1 ≤ L := logSize_ge_one D.N
  have hL₀ := zero_le_one.trans hL
  have hF : CΔ ≤ F := le_mul_of_one_le_right hCΔ₀ (Real.one_le_rpow hL hCΔ₀)
  have hF₁ := hCΔ.trans hF
  have hF₀ := zero_le_one.trans hF₁
  have hUF : U ≤ F * U := le_mul_of_one_le_left hU₀ hF₁
  have hInvU : (D.N : ℝ)⁻¹ ≤ F * U :=
    (show (D.N : ℝ)⁻¹ ≤ U by rw [hU]; linarith only [hs, hR]).trans hUF
  have hRootU : rootWidthTerm β D.profile.val ≤ F * U :=
    (show rootWidthTerm β D.profile.val ≤ U by rw [hU]; linarith only [hs, hi]).trans hUF
  have inflate {V : ℝ} (hV : V ≤ (CΔ + 1) * W) : F * V ≤ A * L ^ CΔ * W := by
    calc
      _ ≤ F * ((CΔ + 1) * W) := mul_le_mul_of_nonneg_left hV hF₀
      _ = _ := by dsimp only [F, A]; ring
  have inflateUninflated (hroot : rootWidthTerm β D.profile.val ≤ CΔ * (D.s + b)) :
      F * U ≤ A * L ^ CΔ * W := by
    apply inflate
    have hRootW := hroot.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hi) hCΔ₀)
    have hFloorInv : D.s + (D.N : ℝ)⁻¹ ≤ W := by dsimp only [W]; linarith only [hb]
    calc
      U = (D.s + (D.N : ℝ)⁻¹) + rootWidthTerm β D.profile.val := by rw [hU]; ring
      _ ≤ W + CΔ * W := add_le_add hFloorInv hRootW
      _ = _ := by ring
  have squareBound {V : ℝ} (hV₀ : 0 ≤ V) (hV : V ≤ A * L ^ CΔ * W)
      (hSchedule : D.s = scheduledFloor D.N β) (hTime : hardStart D.N / 2 ≤ D.ρ) :
      V ^ 2 / D.s ≤ Cscale * L ^ (2 * CΔ) := by
    have hSquare : W ^ 2 / D.s ≤ 16 * β := scheduled_width_sq hβ hTime hSchedule
    have hLogSq : (L ^ CΔ) ^ 2 = L ^ (2 * CΔ) := by
      simpa only [Nat.cast_ofNat, mul_comm CΔ] using (Real.rpow_mul_natCast hL₀ CΔ 2).symm
    calc
      _ ≤ (A * L ^ CΔ * W) ^ 2 / D.s :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hV₀ hV 2) hs.le
      _ = (A ^ 2 * (L ^ CΔ) ^ 2) * (W ^ 2 / D.s) := by ring
      _ ≤ (A ^ 2 * (L ^ CΔ) ^ 2) * (16 * β) :=
        mul_le_mul_of_nonneg_left hSquare (by positivity)
      _ = (16 * β * A ^ 2) * L ^ (2 * CΔ) := by rw [hLogSq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScaleSq (Real.rpow_nonneg hL₀ _)
  have halfStart (hTime : hardStart D.N ≤ D.ρ) : hardStart D.N / 2 ≤ D.ρ :=
    (div_le_self (sq_nonneg (endpointWidth D.N)) (by norm_num)).trans hTime
  cases tag with
  | ordinary =>
    have hid : varianceMap D = id := variance D K .ordinary hSection
    have hProfile : imageProfile D = D.profile.val := by
      rw [imageProfile, hid]
      apply Subtype.ext
      exact MeasureTheory.Measure.map_id
    have eligibleUpper (hN₀ : N₀ ≤ D.N) (hSchedule : D.s = scheduledFloor D.N β)
        (hTime : hardStart D.N / 2 ≤ D.ρ) : F * U ≤ A * L ^ CΔ * W := by
      have hOrd : Ordinary D := hSection.2.2.1
      have hBudget := ((ordinaryBudget D hD hN₀ hSchedule).2.2 hTime hOrd).1
      have hsPow := pow_nonneg hs.le 5
      have hSum := add_nonneg hBase hsPow
      have hBound : E ≤ CΔ * (baseDefect D.N β D.ρ + D.s ^ 5) :=
        (le_add_of_nonneg_left hPadded).trans (hBudget.trans (mul_le_mul_of_nonneg_right hOrdinaryC hSum))
      have hFifth : (baseDefect D.N β D.ρ + D.s ^ 5) ^ (1 / 5 : ℝ) ≤ D.s + b := by
        have h := Real.rpow_add_le_add_rpow hBase hsPow (by norm_num : (0 : ℝ) ≤ 1 / 5)
          (by norm_num : (1 / 5 : ℝ) ≤ 1)
        simpa only [fifth_pow hs.le, add_comm D.s, b] using h
      exact inflateUninflated ((root_le_mul hE hSum hCΔ hBound).trans
        (mul_le_mul_of_nonneg_left hFifth hCΔ₀))
    refine ⟨hInvU, hRootU, hProfile.symm ▸ hRootU, ?_, (fun h => nomatch h), ?_⟩
    · rintro ⟨_, hN₀, hSchedule, hTime⟩
      have hLog : L ^ CΔ ≤ L ^ (2 * CΔ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hCΔ₀])
      exact (eligibleUpper hN₀ hSchedule hTime).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hScaleA hLog (Real.rpow_nonneg hL₀ _) hScale.le) hW)
    · rintro (hne | ⟨_, hN₀, hSchedule, hTime⟩)
      · exact (hne rfl).elim
      · exact squareBound (mul_nonneg hF₀ hU₀) (eligibleUpper hN₀ hSchedule hTime) hSchedule hTime
  | hard =>
    obtain ⟨hStanding, hWindow, μ, hTrial⟩ := hSection.2.2
    have hBudget := (hardBudget D K μ hD ⟨hStanding, hTrial.1, hWindow⟩ hTrial).2.2
    obtain ⟨_, _, hImage, hCombined, _⟩ := imageBudget D K hD .hard hSection (by intro h; cases h)
    have hPhys : rootWidthTerm β D.profile.val ≤ CΔ * b := root_le_mul hE hBase hCΔ
      ((le_add_of_nonneg_right hDefect).trans
        (hBudget.trans (mul_le_mul_of_nonneg_right hHardC hBase)))
    have hImageRoot : rootWidthTerm β (imageProfile D) ≤ CΔ * b := root_le_mul hI hBase hCΔ
      ((hImage.trans hCombined).trans (mul_le_mul_of_nonneg_right hImageC hBase))
    have hRootFW : CΔ * b ≤ F * W := mul_le_mul hF
      (by dsimp only [W]; linarith only [hs, hi]) hb hF₀
    have hInvFW : (D.N : ℝ)⁻¹ ≤ F * W :=
      (show (D.N : ℝ)⁻¹ ≤ W by dsimp only [W]; linarith only [hs, hb]).trans
        (le_mul_of_one_le_left hW hF₁)
    have hEq : comparisonWidth D .hard CΔ CΔ = F * W := by simp only [comparisonWidth, hD, F, L, W, b]
    rw [hEq]
    refine ⟨hInvFW, hPhys.trans hRootFW, hImageRoot.trans hRootFW,
      (fun h => nomatch h.1), (fun h => nomatch h), fun _ => ?_⟩
    have hUpper := inflate (le_mul_of_one_le_left hW (by linarith only [hCΔ₀]))
    exact squareBound (mul_nonneg hF₀ hW) hUpper (by simpa only [hD] using hTrial.1)
      (halfStart hWindow.1)
  | middle =>
    obtain ⟨hStanding, hWindow, hTrial⟩ := hSection.2.2
    have hMiddleWindow : MiddleWindow D K := ⟨hStanding, hTrial.1, hWindow⟩
    obtain ⟨_, _, _, hStart, _, _, _, _, _, _, hSmall, hInv⟩ := hStanding
    have hInvS : (D.N : ℝ)⁻¹ ≤ D.s := by simpa only [hTrial.1] using hInv
    have hSmallS := hSmall.trans hInvS
    have hRamp : (rampWeight D.N ^ 2) ^ (1 / 5 : ℝ) ≤ D.s := by
      unfold rampWeight
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg D.N), ← Real.rpow_mul (Nat.cast_nonneg D.N)]
      convert hSmallS using 2
      norm_num
    obtain ⟨_, _, hImage, hCombined, _⟩ := imageBudget D K hD .middle hSection (by intro h; cases h)
    have hImageRoot : rootWidthTerm β (imageProfile D) ≤ F * U :=
      (middle_image_root hD hCΔ hTwo hBetaC hRamp hE hI hImage).trans
        (mul_le_mul_of_nonneg_right hF hU₀)
    refine ⟨hInvU, hRootU, hImageRoot, (fun h => nomatch h.1), fun _ => ⟨hSmallS, ?_⟩, fun _ => ?_⟩
    · intro hK
      have hSum := (middleBudget D K hD hK hMiddleWindow hTrial).2.2
      have hsPow := pow_nonneg hs.le 5
      have hRampSq := sq_nonneg (rampWeight D.N)
      have hBound : E ≤ middleDefectBudget D K := by linarith only [hSum, hPadded, hsPow, hRampSq]
      have hFloorBound : D.s ^ 5 ≤ middleDefectBudget D K := by
        linarith only [hSum, hE, hPadded, hRampSq]
      have hFifth := Real.rpow_le_rpow hsPow hFloorBound (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [fifth_pow hs.le] at hFifth
      have hRoot := (min_le_right 1 (E ^ (1 / 5 : ℝ))).trans
        (Real.rpow_le_rpow hE hBound (by norm_num : (0 : ℝ) ≤ 1 / 5))
      change U ≤ _
      rw [hU]
      calc
        _ ≤ 3 * middleDefectBudget D K ^ (1 / 5 : ℝ) := by
          change rootWidthTerm β D.profile.val ≤ _ at hRoot
          linarith only [hFifth, hInvS, hRoot]
        _ ≤ _ := mul_le_mul_of_nonneg_right hScaleThree (Real.rpow_nonneg (hE.trans hBound) _)
    · have hRamp₀ : 0 ≤ rampWeight D.N := Real.rpow_nonneg (Nat.cast_nonneg D.N) _
      have hMixed : 0 ≤ β * Real.sqrt E * rampWeight D.N := by positivity
      have hQuad : 0 ≤ β ^ 2 / 4 * rampWeight D.N ^ 2 := by positivity
      have hBound : E ≤ Cimage * baseDefect D.N β D.ρ := by
        change E + β * Real.sqrt E * rampWeight D.N + β ^ 2 / 4 * rampWeight D.N ^ 2 ≤ _ at hCombined
        linarith only [hCombined, hMixed, hQuad]
      have hPhys : rootWidthTerm β D.profile.val ≤ CΔ * b := root_le_mul hE hBase hCΔ
        (hBound.trans (mul_le_mul_of_nonneg_right hImageC hBase))
      have hUpper := inflateUninflated (hPhys.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs.le) hCΔ₀))
      exact squareBound (mul_nonneg hF₀ hU₀) hUpper (by simpa only [hD] using hTrial.1)
        (halfStart (hStart.le.trans hWindow.1))

end SKUpper.W.K_5_1c_scales_0e9c1646a2d3
