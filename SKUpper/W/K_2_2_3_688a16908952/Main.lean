module
public import SKUpper.Statements.I.OrdinaryShell
public import SKUpper.Statements.I.OrdinaryScalarExcess

@[expose] public section
noncomputable section
open Real
namespace SKUpper.W.K_2_2_3_688a16908952

private theorem young_absorb (x A b : ℝ) (hx : 0 ≤ x) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (h : x ≤ A + b * x ^ (2 / 15 : ℝ)) :
    x ≤ 2 * A + (2 * b) ^ (15 / 13 : ℝ) := by
  by_cases hcase : x ≤ 2 * A
  · exact hcase.trans (le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg (by norm_num) hb) _))
  · have hxpos : 0 < x := lt_of_le_of_lt (by positivity : 0 ≤ 2 * A) (lt_of_not_ge hcase)
    have halpha : 0 < x ^ (2 / 15 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hsmall : x / 2 < b * x ^ (2 / 15 : ℝ) := by
      have hA' : A < x / 2 := by linarith
      nlinarith
    have hratio : x ^ (13 / 15 : ℝ) < 2 * b := by
      have hdiv : (x / 2) / (x ^ (2 / 15 : ℝ)) < b :=
        (div_lt_iff₀ halpha).2 hsmall
      have hquot : (x / 2) / (x ^ (2 / 15 : ℝ)) =
          (x / (x ^ (2 / 15 : ℝ))) / 2 := by field_simp
      have hp : x / (x ^ (2 / 15 : ℝ)) = x ^ (13 / 15 : ℝ) := by
        have heq : x = x ^ (13 / 15 : ℝ) * x ^ (2 / 15 : ℝ) := by
          rw [← Real.rpow_add hxpos]
          norm_num
        rw [div_eq_iff halpha.ne']
        exact heq
      rw [hquot, hp] at hdiv
      nlinarith
    have hpow : (x ^ (13 / 15 : ℝ)) ^ (15 / 13 : ℝ) = x := by
      rw [← Real.rpow_mul hxpos.le]
      rw [show (13 / 15 : ℝ) * (15 / 13 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hx _) hratio.le (by norm_num : 0 ≤ (15 / 13 : ℝ))
    rw [hpow] at hfinal
    nlinarith [hfinal, hA]

private theorem scheduled_log_bound (β : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (ρ : ℝ) (hρ : ρ ≤ 1) (M : ℝ) (hM : 1 ≤ M)
    (hMass : M = clockMass N β ρ) :
    (1 + Real.log M) ^ 2 ≤ (1 + Real.log (max 1 (β ^ 2))) ^ 2 * logSize N ^ 2 := by
  let B : ℝ := max 1 (β ^ 2)
  have hB : 1 ≤ B := le_max_left _ _
  have hBβ : β ^ 2 ≤ B := le_max_right _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hmassbound : M ≤ (N : ℝ) * B := by
    rw [hMass, clockMass, fieldSpeed]
    calc
      (N : ℝ) * (β ^ 2 * ρ) ≤ (N : ℝ) * β ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hNpos.le
        nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hρ)]
      _ ≤ (N : ℝ) * B := by gcongr
  have hlog := Real.log_le_log hMpos hmassbound
  rw [Real.log_mul (ne_of_gt hNpos) (ne_of_gt hBpos)] at hlog
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hlogN : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hL : 1 ≤ logSize N := by
    unfold logSize
    have hArg : (1 : ℝ) ≤ 2 + (N : ℝ) := by linarith [hNpos]
    have : 0 ≤ Real.log (2 + (N : ℝ)) := Real.log_nonneg hArg
    linarith
  have hlogNle : Real.log (N : ℝ) ≤ logSize N - 1 := by
    unfold logSize
    have hNle : (N : ℝ) ≤ 2 + (N : ℝ) := by linarith
    have hmono : Real.log (N : ℝ) ≤ Real.log (2 + (N : ℝ)) :=
      Real.log_le_log hNpos hNle
    linarith
  have hlin : 0 ≤ 1 + Real.log M := by linarith [Real.log_nonneg hM]
  have hu : 1 + Real.log M ≤ (1 + Real.log B) * logSize N := by
    nlinarith [mul_nonneg hlogB (sub_nonneg.mpr hL), hlog, hlogNle]
  have hv : 0 ≤ (1 + Real.log B) * logSize N := by positivity
  have hsquares : (1 + Real.log M) ^ 2 ≤ ((1 + Real.log B) * logSize N) ^ 2 := by
    have hdiff : 0 ≤ (1 + Real.log B) * logSize N - (1 + Real.log M) := sub_nonneg.mpr hu
    have hsum : 0 ≤ (1 + Real.log B) * logSize N + (1 + Real.log M) := add_nonneg hv hlin
    nlinarith [mul_nonneg hdiff hsum]
  simpa [B, mul_pow] using hsquares

set_option maxHeartbeats 800000 in
public theorem main : OrdinaryShellRankSumStatement → OrdinaryScalarExcessStatement → OrdinaryShellYoungStatement := by
  intro hShell hScalar β hβ
  obtain ⟨Cshell, hCshell, hShellBound⟩ := hShell β hβ
  obtain ⟨Cscalar, hCscalar, Nscalar, hNscalar, hScalarBound⟩ := hScalar β hβ
  let N₀ := max 2 Nscalar
  let Lβ := 1 + Real.log (max 1 (β ^ 2))
  let kw := Cscalar ^ (2 / 15 : ℝ)
  let knoise := Cshell * Lβ ^ 2
  let kbase := Cshell * (1 + kw)
  let kyoung := (2 * Cshell * kw) ^ (15 / 13 : ℝ)
  let C := 2 + 2 * knoise + 2 * kbase + kyoung
  have hLβ : 0 ≤ Lβ := by
    dsimp [Lβ]
    exact add_nonneg zero_le_one (Real.log_nonneg (le_max_left 1 (β ^ 2)))
  have hkw : 0 ≤ kw := Real.rpow_nonneg hCscalar.le _
  have hkn : 0 ≤ knoise := by positivity
  have hkb : 0 ≤ kbase := by positivity
  have hky : 0 ≤ kyoung := by dsimp [kyoung]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, N₀, le_max_left _ _, ?_⟩
  intro D hDβ hND hs hρ hOrd M hM
  have hN2 : 2 ≤ D.N := (le_max_left 2 Nscalar).trans hND
  have hNsc : Nscalar ≤ D.N := (le_max_right 2 Nscalar).trans hND
  have hβD : 1 < D.β := hDβ ▸ hβ
  have hShell := hShellBound D hDβ hN2 hρ hOrd hM
  have hScalar := hScalarBound D hDβ hNsc hs hρ hOrd
  have hScalarEx : scalarExcess β D.profile.val ≤ Cscalar * (paddedDefect D + D.s ^ 5) := hScalar.1
  have hMpos : 0 < M := zero_lt_one.trans_le hM
  have hSpos : 0 < D.s := D.floorRange.1
  have hSle : D.s ≤ 1 := le_trans D.floorRange.2 (by norm_num)
  have hPnonneg : 0 ≤ paddedDefect D := by
    unfold paddedDefect
    exact add_nonneg
      (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
        (oldTime D) (oldTimeBound D))
      (sq_nonneg _)
  have hE : 0 ≤ scalarExcess β D.profile.val := by
    rw [scalarExcess, ← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 D.profile.val)
  have hWidth0 : 0 ≤ rootWidthTerm β D.profile.val := by
    unfold rootWidthTerm
    exact le_min zero_le_one (Real.rpow_nonneg hE _)
  have hWidthPow : rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ) ≤
      (scalarExcess β D.profile.val) ^ (2 / 15 : ℝ) := by
    have hmin : rootWidthTerm β D.profile.val ≤ scalarExcess β D.profile.val ^ (1 / 5 : ℝ) := by
      unfold rootWidthTerm
      exact min_le_right _ _
    calc
      _ ≤ (scalarExcess β D.profile.val ^ (1 / 5 : ℝ)) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hWidth0 hmin (by norm_num)
      _ = _ := by
        rw [← Real.rpow_mul hE]
        norm_num
  have hsumNonneg : 0 ≤ paddedDefect D + D.s ^ 5 := by positivity
  have hExPow : (scalarExcess β D.profile.val) ^ (2 / 15 : ℝ) ≤
      (Cscalar * (paddedDefect D + D.s ^ 5)) ^ (2 / 15 : ℝ) :=
    Real.rpow_le_rpow hE hScalarEx (by norm_num)
  have hsplit := Real.rpow_add_le_add_rpow hPnonneg (pow_nonneg hSpos.le 5)
    (by norm_num : 0 ≤ (2 / 15 : ℝ)) (by norm_num : (2 / 15 : ℝ) ≤ 1)
  have hscale : (Cscalar * (paddedDefect D + D.s ^ 5)) ^ (2 / 15 : ℝ) =
      Cscalar ^ (2 / 15 : ℝ) * (paddedDefect D + D.s ^ 5) ^ (2 / 15 : ℝ) :=
    Real.mul_rpow hCscalar.le hsumNonneg
  have hs5pow : (D.s ^ 5) ^ (2 / 15 : ℝ) = D.s ^ (2 / 3 : ℝ) := by
    have hr := (Real.rpow_mul hSpos.le (5 : ℝ) (2 / 15 : ℝ)).symm
    norm_num at hr ⊢
    exact hr
  have hrootBound : rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ) ≤
      kw * (paddedDefect D ^ (2 / 15 : ℝ) + D.s ^ (2 / 3 : ℝ)) := by
    calc
      _ ≤ (scalarExcess β D.profile.val) ^ (2 / 15 : ℝ) := hWidthPow
      _ ≤ (Cscalar * (paddedDefect D + D.s ^ 5)) ^ (2 / 15 : ℝ) := hExPow
      _ = kw * (paddedDefect D + D.s ^ 5) ^ (2 / 15 : ℝ) := by
        rw [hscale]
      _ ≤ kw * (paddedDefect D ^ (2 / 15 : ℝ) + (D.s ^ 5) ^ (2 / 15 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsplit hkw
      _ = _ := by
        rw [hs5pow]
  have hLog := scheduled_log_bound β D.N hN2 D.ρ D.timeRange.2 M hM rfl
  have hnoise : (1 + Real.log M) ^ 2 / (M * D.s) ≤
      Lβ ^ 2 * (logSize D.N ^ 2 / (M * D.s)) := by
    have hden : 0 ≤ M * D.s := mul_nonneg hMpos.le hSpos.le
    have hdiv := div_le_div_of_nonneg_right hLog hden
    calc
      _ ≤ (1 + Real.log (max 1 (β ^ 2))) ^ 2 * logSize D.N ^ 2 / (M * D.s) := hdiv
      _ = _ := by ring
  have hbase0 : 0 ≤ M ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hMpos.le _
  have hDnonneg : 0 ≤ defect D :=
    QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s D.β
      (oldTime D) (oldTimeBound D)
  have hpadEq : paddedDefect D = defect D + (D.N : ℝ)⁻¹ ^ 2 := rfl
  have hcore : paddedDefect D ≤
      (D.N : ℝ)⁻¹ ^ 2 + Cshell * (1 + Real.log M) ^ 2 / (M * D.s) +
        Cshell * M ^ (-(2 / 3 : ℝ)) *
          (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ)) := by
    have hShellM : defect D ≤ Cshell *
        ((1 + Real.log M) ^ 2 / (M * D.s) +
          M ^ (-(2 / 3 : ℝ)) *
            (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ))) := by
      simpa only [M] using hShell
    rw [hpadEq]
    calc
      defect D + (D.N : ℝ)⁻¹ ^ 2 ≤
          Cshell * ((1 + Real.log M) ^ 2 / (M * D.s) +
            M ^ (-(2 / 3 : ℝ)) *
              (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ))) +
            (D.N : ℝ)⁻¹ ^ 2 := add_le_add hShellM le_rfl
      _ = (D.N : ℝ)⁻¹ ^ 2 + Cshell * (1 + Real.log M) ^ 2 / (M * D.s) +
          Cshell * M ^ (-(2 / 3 : ℝ)) *
            (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ)) := by ring
  have hsmallS : D.s ^ (1 / 3 : ℝ) ≤ 1 := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge hSpos hSle (by norm_num : (0 : ℝ) ≤ 1 / 3)
    simpa using hpow
  have hpowS : D.s ^ (-(1 / 3 : ℝ)) * D.s ^ (2 / 3 : ℝ) = D.s ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hSpos]
    norm_num
  let A := (D.N : ℝ)⁻¹ ^ 2 + knoise * (logSize D.N ^ 2 / (M * D.s)) +
    kbase * M ^ (-(2 / 3 : ℝ))
  let b := Cshell * kw * M ^ (-(2 / 3 : ℝ)) * D.s ^ (-(1 / 3 : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hlinear : paddedDefect D ≤ A + b * paddedDefect D ^ (2 / 15 : ℝ) := by
    have hMterm : 0 ≤ M ^ (-(2 / 3 : ℝ)) := hbase0
    have hsNeg : 0 ≤ D.s ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hSpos.le _
    have hweighted : D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ) ≤
        kw * D.s ^ (1 / 3 : ℝ) +
          kw * D.s ^ (-(1 / 3 : ℝ)) * paddedDefect D ^ (2 / 15 : ℝ) := by
      calc
        _ ≤ D.s ^ (-(1 / 3 : ℝ)) *
            (kw * (paddedDefect D ^ (2 / 15 : ℝ) + D.s ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrootBound hsNeg
        _ = kw * D.s ^ (-(1 / 3 : ℝ)) * paddedDefect D ^ (2 / 15 : ℝ) +
            kw * (D.s ^ (-(1 / 3 : ℝ)) * D.s ^ (2 / 3 : ℝ)) := by ring
        _ = kw * D.s ^ (-(1 / 3 : ℝ)) * paddedDefect D ^ (2 / 15 : ℝ) +
            kw * D.s ^ (1 / 3 : ℝ) := by rw [hpowS]
        _ = kw * D.s ^ (1 / 3 : ℝ) +
            kw * D.s ^ (-(1 / 3 : ℝ)) * paddedDefect D ^ (2 / 15 : ℝ) := by ring
    have hbaseS : kw * D.s ^ (1 / 3 : ℝ) ≤ kw := by
      nlinarith [mul_nonneg hkw (sub_nonneg.mpr hsmallS)]
    have hnoise' := mul_le_mul_of_nonneg_left hnoise hCshell.le
    have hweighted' := mul_le_mul_of_nonneg_left hweighted (mul_nonneg hCshell.le hMterm)
    have hcross : Cshell * M ^ (-(2 / 3 : ℝ)) *
        (kw * D.s ^ (-(1 / 3 : ℝ)) * paddedDefect D ^ (2 / 15 : ℝ)) =
        b * paddedDefect D ^ (2 / 15 : ℝ) := by dsimp [b]; ring
    rw [mul_add] at hweighted'
    rw [hcross] at hweighted'
    have hbaseWeighted : Cshell * M ^ (-(2 / 3 : ℝ)) +
          Cshell * M ^ (-(2 / 3 : ℝ)) * (kw * D.s ^ (1 / 3 : ℝ)) ≤
        Cshell * (1 + kw) * M ^ (-(2 / 3 : ℝ)) := by
      have hcoef : 0 ≤ Cshell * M ^ (-(2 / 3 : ℝ)) := mul_nonneg hCshell.le hMterm
      calc
        _ ≤ Cshell * M ^ (-(2 / 3 : ℝ)) +
            (Cshell * M ^ (-(2 / 3 : ℝ)) * kw) := by
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hbaseS hcoef)
        _ = Cshell * (1 + kw) * M ^ (-(2 / 3 : ℝ)) := by ring
    have hShellTerm : Cshell * M ^ (-(2 / 3 : ℝ)) *
          (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ)) ≤
        Cshell * (1 + kw) * M ^ (-(2 / 3 : ℝ)) +
          b * paddedDefect D ^ (2 / 15 : ℝ) := by
      calc
        _ = Cshell * M ^ (-(2 / 3 : ℝ)) +
            Cshell * M ^ (-(2 / 3 : ℝ)) *
              (D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ)) := by ring
        _ ≤ Cshell * M ^ (-(2 / 3 : ℝ)) +
            (Cshell * M ^ (-(2 / 3 : ℝ)) * (kw * D.s ^ (1 / 3 : ℝ)) +
              b * paddedDefect D ^ (2 / 15 : ℝ)) :=
          add_le_add le_rfl hweighted'
        _ = Cshell * M ^ (-(2 / 3 : ℝ)) +
            Cshell * M ^ (-(2 / 3 : ℝ)) * (kw * D.s ^ (1 / 3 : ℝ)) +
              b * paddedDefect D ^ (2 / 15 : ℝ) := by ring
        _ ≤ Cshell * (1 + kw) * M ^ (-(2 / 3 : ℝ)) +
              b * paddedDefect D ^ (2 / 15 : ℝ) := by
          exact add_le_add hbaseWeighted le_rfl
    have hnoiseGoal : Cshell * ((1 + Real.log M) ^ 2 / (M * D.s)) ≤
        Cshell * Lβ ^ 2 * (logSize D.N ^ 2 / (M * D.s)) := by
      calc
        _ ≤ Cshell * (Lβ ^ 2 * (logSize D.N ^ 2 / (M * D.s))) := hnoise'
        _ = _ := by ring
    dsimp [A, b, knoise, kbase]
    calc
      paddedDefect D ≤ _ := hcore
      _ ≤ _ := by
        calc
          _ = (D.N : ℝ)⁻¹ ^ 2 + Cshell * ((1 + Real.log M) ^ 2 / (M * D.s)) +
              Cshell * M ^ (-(2 / 3 : ℝ)) *
                (1 + D.s ^ (-(1 / 3 : ℝ)) * rootWidthTerm β D.profile.val ^ (2 / 3 : ℝ)) := by ring_nf
          _ ≤ (D.N : ℝ)⁻¹ ^ 2 +
              Cshell * Lβ ^ 2 * (logSize D.N ^ 2 / (M * D.s)) +
              (Cshell * (1 + kw) * M ^ (-(2 / 3 : ℝ)) +
                b * paddedDefect D ^ (2 / 15 : ℝ)) := by
            exact add_le_add (add_le_add le_rfl hnoiseGoal) hShellTerm
          _ = (D.N : ℝ)⁻¹ ^ 2 + knoise * (logSize D.N ^ 2 / (M * D.s)) +
              kbase * M ^ (-(2 / 3 : ℝ)) + b * paddedDefect D ^ (2 / 15 : ℝ) := by
            dsimp [knoise, kbase]
            ring
  have hyoung := young_absorb (paddedDefect D) A b hPnonneg hA hb hlinear
  have hresid : (2 * b) ^ (15 / 13 : ℝ) ≤ kyoung *
      (M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ))) := by
    dsimp [b, kyoung]
    have hm : (M ^ (-(2 / 3 : ℝ))) ^ (15 / 13 : ℝ) = M ^ (-(10 / 13 : ℝ)) := by
      rw [← Real.rpow_mul hMpos.le]
      norm_num
    have hs : (D.s ^ (-(1 / 3 : ℝ))) ^ (15 / 13 : ℝ) = D.s ^ (-(5 / 13 : ℝ)) := by
      rw [← Real.rpow_mul hSpos.le]
      norm_num
    rw [show 2 * (Cshell * kw * M ^ (-(2 / 3 : ℝ)) * D.s ^ (-(1 / 3 : ℝ))) =
        (2 * Cshell * kw) * M ^ (-(2 / 3 : ℝ)) * D.s ^ (-(1 / 3 : ℝ)) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    rw [hm, hs]
    exact le_of_eq (by ring_nf)
  have hlogNonneg : 0 ≤ logSize D.N ^ 2 / (M * D.s) := by positivity
  have hbaseNonneg : 0 ≤ M ^ (-(2 / 3 : ℝ)) := hbase0
  have hresNonneg : 0 ≤ M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ)) := by positivity
  have hfinal : paddedDefect D ≤ C * ((D.N : ℝ)⁻¹ ^ 2 + logSize D.N ^ 2 / (M * D.s) +
      baseDefect D.N β D.ρ + M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ))) := by
    have hmassEq : baseDefect D.N β D.ρ = M ^ (-(2 / 3 : ℝ)) := by
      dsimp [baseDefect]
    rw [hmassEq] at *
    dsimp [C, knoise, kbase, kyoung] at hyoung ⊢
    calc
      paddedDefect D ≤ 2 * A + (2 * b) ^ (15 / 13 : ℝ) := hyoung
      _ ≤ 2 * ((D.N : ℝ)⁻¹ ^ 2 + Cshell * Lβ ^ 2 *
          (logSize D.N ^ 2 / (M * D.s)) + Cshell * (1 + kw) * M ^ (-(2 / 3 : ℝ))) +
          (2 * Cshell * kw) ^ (15 / 13 : ℝ) *
            (M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ))) := by
        dsimp [A, b]
        nlinarith [hresid]
      _ ≤ (2 + 2 * (Cshell * Lβ ^ 2) + 2 * (Cshell * (1 + kw)) +
          (2 * Cshell * kw) ^ (15 / 13 : ℝ)) *
          ((D.N : ℝ)⁻¹ ^ 2 + logSize D.N ^ 2 / (M * D.s) +
            M ^ (-(2 / 3 : ℝ)) + M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ))) := by
        let K := 2 + 2 * (Cshell * Lβ ^ 2) + 2 * (Cshell * (1 + kw)) +
          (2 * Cshell * kw) ^ (15 / 13 : ℝ)
        have hK2 : 2 ≤ K := by dsimp [K]; linarith [hkn, hkb, hky]
        have hKnoise : 2 * (Cshell * Lβ ^ 2) ≤ K := by dsimp [K]; linarith [hkb, hky]
        have hKbase : 2 * (Cshell * (1 + kw)) ≤ K := by dsimp [K]; linarith [hkn, hky]
        have hKyoung : (2 * Cshell * kw) ^ (15 / 13 : ℝ) ≤ K := by dsimp [K]; linarith [hkn, hkb]
        have hNterm : 0 ≤ (D.N : ℝ)⁻¹ ^ 2 := sq_nonneg _
        have htermN := mul_le_mul_of_nonneg_right hK2 hNterm
        have htermNoise := mul_le_mul_of_nonneg_right hKnoise hlogNonneg
        have htermBase := mul_le_mul_of_nonneg_right hKbase hbaseNonneg
        have htermYoung := mul_le_mul_of_nonneg_right hKyoung hresNonneg
        calc
          _ = 2 * ((D.N : ℝ)⁻¹ ^ 2) + 2 * (Cshell * Lβ ^ 2) *
                (logSize D.N ^ 2 / (M * D.s)) +
                2 * (Cshell * (1 + kw)) * M ^ (-(2 / 3 : ℝ)) +
                (2 * Cshell * kw) ^ (15 / 13 : ℝ) *
                  (M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ))) := by ring
          _ ≤ K * (D.N : ℝ)⁻¹ ^ 2 + K * (logSize D.N ^ 2 / (M * D.s)) +
                K * M ^ (-(2 / 3 : ℝ)) +
                K * (M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ))) := by
              nlinarith [htermN, htermNoise, htermBase, htermYoung]
          _ = K * ((D.N : ℝ)⁻¹ ^ 2 + logSize D.N ^ 2 / (M * D.s) +
                M ^ (-(2 / 3 : ℝ)) + M ^ (-(10 / 13 : ℝ)) * D.s ^ (-(5 / 13 : ℝ))) := by ring
  exact hfinal

end SKUpper.W.K_2_2_3_688a16908952
end
