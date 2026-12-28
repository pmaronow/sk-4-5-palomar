module
public import SKUpper.Statements.VI.IndividualAllowanceSumParts
public import SKUpper.Statements.VI.PortablePremises
public import SKUpper.Statements.I.FixedTrialDerivative
public import SKUpper.Statements.I.FixedTrialSecant
public import SKUpper.Statements.I.OrdinaryAttainment
public import SKUpper.Statements.I.OrdinaryShell
import QuantitativePaper.VectorInterpolationLipschitz
import QuantitativePaper.VectorInterpolationMinimumContact
import QuantitativePaper.VectorMeasureMinimizer

@[expose] public section
noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace SKUpper

private theorem shellMinimum_le_fixed (D : Trial) {r : ℝ} (hr : r ∈ Icc 0 1) :
    fieldMinimum D.N D.β r D.s ≤ fieldFunctional D.N D.β r D.s D.profile.val := by
  have hs : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have hr' : 1-r ≤ 1 := by linarith [hr.1]
  obtain ⟨μ, hμ, hmin⟩ := QuantitativePaper.exists_vectorMeasure_minimizer D.N
    D.positiveSize D.β (1-r) D.s hr' hs
  exact (QuantitativePaper.vectorInterpolationMinimum_eq_of_minimizer D.positiveSize
    μ D.β D.s (1-r) hs hr' hμ hmin).symm.trans_le (hmin D.profile.val D.profile.property)

private theorem shellMinimum_eq_ordinary (D : Trial) (hOrd : Ordinary D) :
    fieldMinimum D.N D.β D.ρ D.s = fieldFunctional D.N D.β D.ρ D.s D.profile.val :=
  (QuantitativePaper.vectorInterpolationMinimum_eq_of_minimizer D.positiveSize
    D.profile.val D.β D.s (oldTime D) (D.floorRange.2.trans (by norm_num)) (oldTimeBound D)
    D.profile.property (fun ν hν => hOrd ⟨ν, hν⟩)).symm

private theorem shellInitialGain (D : Trial) (hOrd : Ordinary D) (hzero : D.ρ = 0)
    (hr : firstTime D.N D.β ∈ Icc 0 1) :
    fieldMinimum D.N D.β (firstTime D.N D.β) D.s -
      fieldMinimum D.N D.β 0 D.s ≤ (D.N : ℝ)⁻¹ := by
  let a := firstTime D.N D.β
  have hs : D.s ∈ Ioo (0:ℝ) 1 := ⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩
  have hlip := QuantitativePaper.vectorMeasureFunctional_interpolation_lipschitz
    D.positiveSize D.profile.val D.β D.s hs D.profile.property D.positiveBeta.ne'
  have ha' : 1-a ∈ Icc (0:ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hdist := hlip.dist_le_mul (1-a) ha' 1 h1
  rw [Real.dist_eq, Real.dist_eq, show 1-a-1 = -a by ring,
    abs_neg, abs_of_nonneg hr.1] at hdist
  have hConstant : ((QuantitativePaper.vectorInterpolationLipschitzConstant
      D.β D.s hs.2.le : NNReal) : ℝ) = D.β^2*(1-D.s) := by
    unfold QuantitativePaper.vectorInterpolationLipschitzConstant
    exact NNReal.coe_mk _ _
  rw [hConstant] at hdist
  have hAbs : |fieldFunctional D.N D.β a D.s D.profile.val -
      fieldFunctional D.N D.β 0 D.s D.profile.val| ≤ D.β^2*(1-D.s)*a := by
    simpa only [fieldFunctional, sub_zero, a] using hdist
  have hbase := shellMinimum_eq_ordinary D hOrd
  rw [hzero] at hbase
  calc
    _ ≤ fieldFunctional D.N D.β a D.s D.profile.val -
        fieldFunctional D.N D.β 0 D.s D.profile.val :=
      sub_le_sub (shellMinimum_le_fixed D hr) hbase.ge
    _ ≤ D.β^2*(1-D.s)*a := (le_abs_self _).trans hAbs
    _ ≤ D.β^2*a := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ D.floorRange.1.le)) hr.1
    _ = (D.N : ℝ)⁻¹ := by
      dsimp [a, firstTime]
      field_simp [D.positiveBeta.ne']

private theorem shellMesh_eq_portable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    doublingNodes a b = SKPortable.doublingNodes a b := by
  ext j
  have hratio : 0 < b/a := div_pos (ha.trans_le hab) ha
  have hEq : j < SKPortable.doublingCount a b ↔ (2:ℝ)^j*a < b := by
    rw [SKPortable.doublingCount, Nat.lt_ceil,
      Real.lt_logb_iff_rpow_lt (by norm_num : (1:ℝ) < 2) hratio,
      Real.rpow_natCast, lt_div_iff₀ ha]
  simp only [doublingNodes, SKPortable.doublingNodes, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => hEq.mpr h.2, fun h => ⟨Nat.lt_succ_of_lt h, hEq.mp h⟩⟩

private theorem shellCount_le_log
    (steps : IndividualAllowanceSumExactDoublingStepsStatement)
    {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 1 < β)
    (h : timeSumJoins N β) :
    (SKPortable.doublingCount (firstTime N β) (hardStart N) : ℝ) ≤
      (1 + (1 + Real.log (β^2))/Real.log 2) * logSize N := by
  let a := firstTime N β
  let b := hardStart N
  let L := logSize N
  let x : ℝ := N
  have ha := h.1
  have hab := h.2.1
  have hb : b ≤ 1 := (h.2.2.1.trans (h.2.2.2.1.trans h.2.2.2.2)).le
  have hx : 0 < x := Nat.cast_pos.mpr hN
  have hβ₂ : 0 < β^2 := by positivity
  have hβlog : 0 ≤ Real.log (β^2) := Real.log_nonneg (by nlinarith)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hlogx : Real.log x ≤ L := by
    have he := Real.log_le_log hx (show x ≤ 2+x by linarith)
    change Real.log x ≤ 1 + Real.log (2+x)
    linarith
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := (steps a b ha hab.le).2.1
  rw [shellMesh_eq_portable ha hab.le, SKPortable.doublingNodes, Finset.card_range] at hc
  have hRatio : b/a ≤ x*β^2 := by
    have he := div_le_div_of_nonneg_right hb ha.le
    simpa only [a, firstTime, one_div, inv_inv] using he
  have hlogb := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (div_pos (ha.trans hab) ha) hRatio
  have hlogBound : Real.log x + Real.log (β^2) ≤ (1 + Real.log (β^2))*L := by
    calc
      _ ≤ L + Real.log (β^2)*L :=
        add_le_add hlogx (le_mul_of_one_le_right hβlog hL)
      _ = _ := by ring
  calc
    _ ≤ 1 + Real.logb 2 (b/a) := hc
    _ ≤ 1 + Real.logb 2 (x*β^2) := add_le_add (le_refl _) hlogb
    _ = 1 + (Real.log x + Real.log (β^2))/Real.log 2 := by
      rw [← Real.log_div_log, Real.log_mul hx.ne' hβ₂.ne']
    _ ≤ L + ((1 + Real.log (β^2))*L)/Real.log 2 :=
      add_le_add hL (div_le_div_of_nonneg_right hlogBound hlog₂.le)
    _ = _ := by ring

private theorem shellCost_normalize {x β t s L : ℝ} (hx : 0 < x) (hβ : 1 < β)
    (ht : 0 < t) (hs : 0 < s) :
    x⁻¹^2 + L^2/(x*(β^2*t)*s) + (x*(β^2*t))^(-(2/3:ℝ)) +
      (x*(β^2*t))^(-(10/13:ℝ))*s^(-(5/13:ℝ)) ≤
      (L^2/(x*s))/t + x^(-(2:ℝ)) + x^(-(2/3:ℝ))*t^(-(2/3:ℝ)) +
        (x^(-(10/13:ℝ))*s^(-(5/13:ℝ)))*t^(-(10/13:ℝ)) := by
  have hM : x*t ≤ x*(β^2*t) := by
    apply mul_le_mul_of_nonneg_left _ hx.le
    exact le_mul_of_one_le_left ht.le (by nlinarith)
  have hxT : 0 < x*t := mul_pos hx ht
  have hpad : x⁻¹^2 = x^(-(2:ℝ)) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_mul_natCast hx.le]
    norm_num
  have hTherm : L^2/(x*(β^2*t)*s) ≤ (L^2/(x*s))/t := by
    calc
      _ ≤ L^2/((x*t)*s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hxT hs)
          (mul_le_mul_of_nonneg_right hM hs.le)
      _ = _ := by field_simp [hx.ne', ht.ne', hs.ne']
  have hCubic : (x*(β^2*t))^(-(2/3:ℝ)) ≤ x^(-(2/3:ℝ))*t^(-(2/3:ℝ)) := by
    rw [← Real.mul_rpow hx.le ht.le]
    exact Real.rpow_le_rpow_of_nonpos hxT hM (by norm_num)
  have hYoung : (x*(β^2*t))^(-(10/13:ℝ))*s^(-(5/13:ℝ)) ≤
      (x^(-(10/13:ℝ))*s^(-(5/13:ℝ)))*t^(-(10/13:ℝ)) := by
    rw [mul_right_comm, ← Real.mul_rpow hx.le ht.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hxT hM (by norm_num))
      (Real.rpow_nonneg hs.le _)
  rw [hpad]
  linarith only [hTherm, hCubic, hYoung]

theorem individualAllowanceSumShellReceipts_of_deps :
    FixedTrialDerivativeStatement → FixedTrialSecantStatement → OrdinaryAttainmentStatement →
    OrdinaryShellStatement → IndividualAllowanceSumExactDoublingStepsStatement →
    IndividualAllowanceSumFourWindowPowerLedgerStatement → SKUpper.VI.Portable.ShellAllowanceSumStatement →
    IndividualAllowanceSumShellReceiptsStatement := by
  intro _ secant attain shell steps powers sumShell β hβ
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  obtain ⟨A₀, hA₀, Nshell, hN₂, shell⟩ := shell β hβ
  obtain ⟨P₀, hP₀, Npower, power⟩ := powers β hβ 2 (by norm_num)
  have hvanishes : Tendsto scheduledTilt atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < (4/25:ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Nfloor, floor⟩ := eventually_atTop.mp (hvanishes.eventually (gt_mem_nhds (half_pos hβ₀)))
  let B := 1 + (1 + Real.log (β^2))/Real.log 2
  let d₁ := 1 - (2:ℝ)^(-(1/3:ℝ))
  let d₂ := 1 - (2:ℝ)^(-(3/13:ℝ))
  let K := B + 2 + d₁⁻¹ + d₂⁻¹
  let S := β^2/4 * A₀
  let C := P₀ + S*K
  have hB : 0 < B := by
    have hlog : 0 ≤ Real.log (β^2) := Real.log_nonneg (by nlinarith)
    have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [B]
    positivity
  have hd₁ : 0 < d₁ := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hd₂ : 0 < d₂ := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hK : 0 < K := by dsimp only [K]; positivity
  have hS : 0 < S := by dsimp only [S]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hSK : S*K ≤ C := by dsimp only [C]; linarith
  have hPC : P₀ ≤ C := by dsimp only [C]; exact le_add_of_nonneg_right (mul_nonneg hS.le hK.le)
  refine ⟨C, 2, hC, by norm_num, max Nshell (max Npower Nfloor), ?_⟩
  intro N hN
  let a := firstTime N β
  let b := hardStart N
  let x : ℝ := N
  let s := scheduledFloor N β
  let L := logSize N
  let thermal := L^2/(x*s)
  let padding := x^(-(2:ℝ))
  let cubic := x^(-(2/3:ℝ))
  let young := x^(-(10/13:ℝ))*s^(-(5/13:ℝ))
  let cost := fun t : ℝ => thermal/t + padding + cubic*t^(-(2/3:ℝ)) + young*t^(-(10/13:ℝ))
  have hNs : Nshell ≤ N := by omega
  have hN2 : 2 ≤ N := hN₂.trans hNs
  have hNpos : 0 < N := by omega
  have hx : 0 < x := Nat.cast_pos.mpr hNpos
  have hs : 0 < s := div_pos (Real.rpow_pos_of_pos hx _) hβ₀
  have hs₂ : s ≤ 1/2 :=
    (div_le_iff₀ hβ₀).mpr (by
      have hf := (floor N (by omega)).le
      dsimp only [s, scheduledFloor] at *
      linarith only [hf])
  have hsAdm : s ∈ Ioc (0:ℝ) (1/2) := ⟨hs, hs₂⟩
  have hPow := power N (by omega)
  have ha : 0 < a := hPow.1.1
  have hab : a < b := hPow.1.2.1
  have hb : b ≤ 1 := (hPow.1.2.2.1.trans (hPow.1.2.2.2.1.trans hPow.1.2.2.2.2)).le
  have haAdm : a ∈ Icc (0:ℝ) 1 := ⟨ha.le, hab.le.trans hb⟩
  obtain ⟨D₀, hD₀N, hD₀β, hD₀t, hD₀s, hD₀⟩ := attain N β 0 s hN2 hβ
    ⟨le_rfl, zero_le_one⟩ hsAdm
  have hInit := shellInitialGain D₀ hD₀ hD₀t (by simpa only [hD₀N, hD₀β] using haAdm)
  rw [hD₀N, hD₀β, hD₀s] at hInit
  have hMesh := steps a b ha hab.le
  have hStep (j : ℕ) (hj : j ∈ doublingNodes a b) :
      let step := doublingStep a b j
      ∃ D : Trial, AtTimeSumNode N β step.1 D ∧ Ordinary D ∧
        timeSumStepGain N β a b j ≤ (β^2/4)*(step.2-step.1)*defect D ∧
        timeSumStepGain N β a b j ≤ S*((step.2-step.1)*cost step.1) := by
    let step := doublingStep a b j
    obtain ⟨hLeft, hOrder, hRight, _⟩ := hMesh.1 j hj
    have ht : 0 < step.1 := ha.trans_le hLeft
    obtain ⟨D, hDN, hDβ, hDt, hDs, hOrd⟩ := attain N β step.1 s hN2 hβ
      ⟨ht.le, hOrder.le.trans (hRight.trans hb)⟩ hsAdm
    have hLft : D.ρ ≤ step.2 := hDt ▸ hOrder.le
    have hRight₁ : step.2 ≤ 1 := hRight.trans hb
    have hR := shellMinimum_le_fixed D (show step.2 ∈ Icc (0:ℝ) 1 from
      ⟨ht.le.trans hOrder.le, hRight₁⟩)
    have hBase := shellMinimum_eq_ordinary D hOrd
    have hForward := (secant D).2 (hDt ▸ ht) step.2 ⟨hLft, hRight₁⟩
    have hGain := (sub_le_sub hR hBase.ge).trans hForward
    rw [hDN, hDβ, hDt, hDs] at hGain
    have hGain' : timeSumStepGain N β a b j ≤ (β^2/4)*(step.2-step.1)*defect D := by
      change fieldMinimum N β step.2 s - fieldMinimum N β step.1 s ≤ _
      exact hGain.trans_eq (by ring)
    have hOne : 1 ≤ clockMass D.N β D.ρ := by
      rw [hDN, hDt]
      change 1 ≤ x*(β^2*step.1)
      have he : x*(β^2*a) = 1 := by dsimp [x, a, firstTime]; field_simp [hx.ne', hβ₀.ne']
      rw [← he]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLeft (sq_nonneg _)) hx.le
    have hpad := (shell D hDβ (hDN ▸ hNs) (by rw [hDs, hDN]) ).1
      (hDt ▸ ht) hOrd hOne
    have hpad' : paddedDefect D ≤ A₀ *
        (x⁻¹^2+L^2/(x*(β^2*step.1)*s)+(x*(β^2*step.1))^(-(2/3:ℝ))+
          (x*(β^2*step.1))^(-(10/13:ℝ))*s^(-(5/13:ℝ))) := by
      simpa only [hDN,hDβ,hDt,hDs,baseDefect,clockMass,fieldSpeed,x,L] using hpad
    have hdef : defect D ≤ A₀ * cost step.1 :=
      (le_add_of_nonneg_right (sq_nonneg ((D.N:ℝ)⁻¹))).trans
        (hpad'.trans (mul_le_mul_of_nonneg_left (shellCost_normalize hx hβ ht hs) hA₀.le))
    refine ⟨D, ⟨hDN, hDβ, hDt, hDs⟩, hOrd, hGain', ?_⟩
    have hδ : 0 ≤ (β^2/4)*(step.2-step.1) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sub_nonneg.mpr hOrder.le)
    have hd := mul_le_mul_of_nonneg_left hdef hδ
    exact hGain'.trans (hd.trans_eq (by dsimp only [S]; ring))
  have hSum := sumShell a b thermal padding cubic young ha hab.le
    (div_nonneg (sq_nonneg _) (mul_nonneg hx.le hs.le)) (Real.rpow_nonneg hx.le _)
    (Real.rpow_nonneg hx.le _) (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hs.le _))
  have hSum' : (∑ j ∈ doublingNodes a b,
      ((doublingStep a b j).2-(doublingStep a b j).1)*cost (doublingStep a b j).1) ≤
      (SKPortable.doublingCount a b : ℝ)*thermal + 2*padding*b +
        cubic*b^(1/3:ℝ)/d₁ + young*b^(3/13:ℝ)/d₂ := by
    rw [shellMesh_eq_portable ha hab.le]
    exact hSum
  let thermalTotal := L^((2:ℝ)+1)/(x*s)
  let paddingTotal := padding*b
  let cubicTotal := cubic*b^(1/3:ℝ)
  let youngTotal := young*b^(3/13:ℝ)
  let shellPrice := timeSumShellPrice N β 2
  have hI : shellPrice = thermalTotal + paddingTotal + cubicTotal + youngTotal := rfl
  have hLpos : 0 < L := by
    have h : 0 ≤ Real.log (2+x) := Real.log_nonneg (by linarith)
    change 0 < 1+Real.log (2+x)
    linarith
  have ht_eq : L*thermal = thermalTotal := by
    dsimp only [thermal, thermalTotal]
    rw [Real.rpow_add hLpos, Real.rpow_one, Real.rpow_two]
    ring
  have hb₀ : 0 ≤ b := (ha.trans hab).le
  have hThermal₀ : 0 ≤ thermalTotal :=
    div_nonneg (Real.rpow_nonneg hLpos.le _) (mul_nonneg hx.le hs.le)
  have hPadding₀ : 0 ≤ paddingTotal := mul_nonneg (Real.rpow_nonneg hx.le _) hb₀
  have hCubic₀ : 0 ≤ cubicTotal :=
    mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hb₀ _)
  have hYoung₀ : 0 ≤ youngTotal :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hs.le _))
      (Real.rpow_nonneg hb₀ _)
  have hI₁ : thermalTotal ≤ shellPrice := by rw [hI]; linarith
  have hI₂ : paddingTotal ≤ shellPrice := by rw [hI]; linarith
  have hI₃ : cubicTotal ≤ shellPrice := by rw [hI]; linarith
  have hI₄ : youngTotal ≤ shellPrice := by rw [hI]; linarith
  have hI0 : 0 ≤ shellPrice := hThermal₀.trans hI₁
  have hScaled : (SKPortable.doublingCount a b : ℝ)*thermal + 2*padding*b +
      cubic*b^(1/3:ℝ)/d₁ + young*b^(3/13:ℝ)/d₂ ≤ K*shellPrice := by
    have htherm : (SKPortable.doublingCount a b : ℝ)*thermal ≤ B*thermalTotal := by
      have ht' := mul_le_mul_of_nonneg_right (shellCount_le_log steps hNpos hβ hPow.1)
        (div_nonneg (sq_nonneg L) (mul_nonneg hx.le hs.le))
      change (SKPortable.doublingCount a b : ℝ)*thermal ≤ (B*L)*thermal at ht'
      simpa only [mul_assoc, ht_eq] using ht'
    change _ + 2*padding*b + cubicTotal/d₁ + youngTotal/d₂ ≤ _
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ ≤ B*shellPrice + 2*shellPrice + shellPrice*d₁⁻¹ + shellPrice*d₂⁻¹ := by
        have h₂ : 2*padding*b ≤ 2*shellPrice := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hI₂ (by norm_num)
        exact add_le_add (add_le_add (add_le_add
          (htherm.trans (mul_le_mul_of_nonneg_left hI₁ hB.le)) h₂)
          (mul_le_mul_of_nonneg_right hI₃ (inv_nonneg.mpr hd₁.le)))
          (mul_le_mul_of_nonneg_right hI₄ (inv_nonneg.mpr hd₂.le))
      _ = _ := by dsimp only [K]; ring
  have hTotal : timeSumMinimum N β b - timeSumMinimum N β a ≤ C*shellPrice := by
    rw [← hMesh.2.2.1 (timeSumMinimum N β)]
    calc
      _ ≤ ∑ j ∈ doublingNodes a b,
        S * (((doublingStep a b j).2-(doublingStep a b j).1)*cost (doublingStep a b j).1) :=
        Finset.sum_le_sum (fun j hj => by
          obtain ⟨_, _, _, _, hjCost⟩ := hStep j hj
          exact hjCost)
      _ ≤ S*(K*shellPrice) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hSum'.trans hScaled) hS.le
      _ = (S*K)*shellPrice := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSK hI0
  refine ⟨hInit, ?_, hTotal, ?_⟩
  · intro j hj
    obtain ⟨D, hAt, hOrd, hgain, _⟩ := hStep j hj
    exact ⟨D, hAt, hOrd, hgain⟩
  · exact mul_le_mul_of_nonneg_left (hPow.2.2.1.trans
      (mul_le_mul_of_nonneg_right hPC (by unfold pressureBudget; positivity))) hC.le |>.trans_eq (by ring)

end SKUpper
