module

public import SKUpper.Statements.VI.StableDefectV2
public import QuantitativePaper.VectorInterpolationDefect

@[expose] public section
noncomputable section

open Set

namespace SKUpper

theorem stableDefectV2_of_deps :
    OrdinaryScalarExcessStatement → StableTraceStatement →
    SKPortable.StableCostPowersStatement → SKPortable.SublinearAbsorptionStatement →
    StableDefectStatement := by
  intro hexcess htrace hpowers habsorb β hβ
  obtain ⟨A, hA, NA, _, hAall⟩ := hexcess β hβ
  obtain ⟨B, hB, NB, hBall⟩ := htrace.2.2.2.2.2 β hβ
  let r : ℝ := 1 / 5
  let R : ℝ := 1 + β * (3 * A) ^ r
  let S : ℝ := 1 + B * (1 + β + R)
  let C : ℝ := 1 + R + S + B + B / (1-r) + (2*S) ^ (1/(1-r))
  have hr : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hβpos : 0 < β := zero_lt_one.trans hβ
  have hR : 1 ≤ R := by
    dsimp [R]
    exact le_add_of_nonneg_right (by positivity)
  have hS : 1 ≤ S := by
    dsimp [S]
    linarith [mul_nonneg hB.le (show 0 ≤ 1+β+R by linarith)]
  have hC : 0<C := by dsimp only [C]; positivity
  have hRC : R ≤ C := by dsimp only [C]; linarith [div_nonneg hB.le (sub_nonneg.mpr hr1.le), Real.rpow_nonneg (show 0 ≤ 2*S by linarith) (1/(1-r))]
  have hSC : S ≤ C := by dsimp only [C]; linarith [div_nonneg hB.le (sub_nonneg.mpr hr1.le), Real.rpow_nonneg (show 0 ≤ 2*S by linarith) (1/(1-r))]
  have hBC : B ≤ C := by dsimp only [C]; linarith [div_nonneg hB.le (sub_nonneg.mpr hr1.le), Real.rpow_nonneg (show 0 ≤ 2*S by linarith) (1/(1-r))]
  have hdC : B/(1-r) ≤ C := by dsimp only [C]; linarith [Real.rpow_nonneg (show 0 ≤ 2*S by linarith) (1/(1-r))]
  have hSCpow : (2*S) ^ (1/(1-r)) ≤ C := by
    dsimp only [C]
    linarith [div_nonneg hB.le (sub_nonneg.mpr hr1.le)]
  refine ⟨C, hC, max NA NB, ?_⟩
  intro D hN hβD hstable
  let x : ℝ := D.N
  let t := D.ρ
  let L := logSize D.N
  let P := pressureBudget D.N
  let Z := defectRatio D
  let E := scalarExcess β D.profile.val
  let O := rootWidthTerm β D.profile.val
  have hx1 : 1 ≤ x := by
    have hn := hstable.2.1
    change 1 ≤ (D.N : ℝ)
    exact_mod_cast (show 1 ≤ D.N by omega)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have ht : 0 < t := (stableTimeRange D hstable).1
  have ht1 : t ≤ 1 := (stableTimeRange D hstable).2
  have hs : 0 < D.s := D.floorRange.1
  have hsEq : D.s = scheduledFloor D.N β := by rw [← hβD]; exact hstable.2.2.1
  have hL : 1 ≤ L := by
    apply le_add_of_nonneg_right
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N])
  have hPL : P = x^(-(4/5:ℝ)) := by
    change (x^(-(1/5:ℝ))) ^ (4:ℕ) = _
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hP : 0 < P := hPL.symm ▸ Real.rpow_pos_of_pos hx _
  have hn2 : x⁻¹^2 ≤ P := by
    rw [hPL, ← Real.rpow_neg_one x, ← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hsite : x⁻¹ ≤ P := by
    rw [hPL, ← Real.rpow_neg_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hfloorRoot : P^r = β * D.s := by
    rw [hPL, ← Real.rpow_mul hx.le, hsEq]
    change x ^ (-(4/5:ℝ) * r) = β * (x ^ (-(4/25:ℝ)) / β)
    have he : -(4/5:ℝ) * r = -(4/25:ℝ) := by norm_num [r]
    rw [he]
    field_simp
  have hfloor : D.s ^ 5 ≤ P := by
    have h : (β * D.s)^5 = P := by
      rw [← hfloorRoot, ← Real.rpow_mul_natCast hP.le]
      norm_num [r]
    rw [← h]
    exact pow_le_pow_left₀ hs.le (by nlinarith) _
  have hthermal : (x * D.s)⁻¹ ≤ β * P := by
    rw [hsEq, hPL]
    change (x * (x^(-(4/25:ℝ))/β))⁻¹ ≤ β * x^(-(4/5:ℝ))
    have hm : x * x^(-(4/25:ℝ)) = x^(21/25:ℝ) := by
      calc
        _ = x^(1:ℝ) * x^(-(4/25:ℝ)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx]; norm_num
    rw [← mul_div_assoc, hm, inv_div, div_eq_mul_inv, ← Real.rpow_neg hx.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) hβpos.le
  have hD0 : 0 ≤ defect D :=
    QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
      D.s D.β (oldTime D) (oldTimeBound D)
  have hE0 : 0 ≤ E := by
    unfold E scalarExcess
    apply sub_nonneg.mpr
    rw [Paper.parisiPDEValue_eq_finiteStep β hβpos.ne' 0]
    exact Paper.parisiValue_le_parisiPDEFunctional β hβpos.ne' 0 _
  have hZ : 1 ≤ Z := le_add_of_nonneg_right (div_nonneg (mul_nonneg ht.le hD0) hP.le)
  have hZ0 : 0 ≤ Z := by linarith
  have hscaled : P * Z = P + t * defect D := by
    change P * (1 + t * defect D / P) = _
    field_simp
  have hPZ : P ≤ P*Z := by nlinarith only [hscaled, mul_nonneg ht.le hD0]
  have hspeed : 1 ≤ t^(-r) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1 (neg_nonpos.mpr hr.le)
  have hZpow : 1 ≤ Z^r := Real.one_le_rpow hZ hr.le
  have hE : E ≤ (3*A)*P*Z/t := by
    have hEA := (hAall D hβD ((le_max_left _ _).trans hN) hsEq ht hstable.2.2.2.2).1
    apply (le_div_iff₀ ht).mpr
    have hpad : t * (paddedDefect D + D.s^5) ≤ 3*(P*Z) := by
      unfold paddedDefect
      change t * (defect D + x⁻¹^2 + D.s^5) ≤ _
      have h1 := (mul_le_of_le_one_left (show 0 ≤ x⁻¹^2 by positivity) ht1).trans hn2
      have h2 := (mul_le_of_le_one_left (show 0 ≤ D.s^5 by positivity) ht1).trans hfloor
      nlinarith only [hscaled, hPZ, h1, h2, hP.le]
    calc
      E*t ≤ A*(paddedDefect D + D.s^5)*t := mul_le_mul_of_nonneg_right hEA ht.le
      _ = A*(t*(paddedDefect D + D.s^5)) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hpad hA.le using 1
        ring
  have hroot : 1 + O/D.s ≤ R * t^(-r) * (1+Z^r) := by
    have h := (min_le_right 1 (E^r)).trans (Real.rpow_le_rpow hE0 hE hr.le)
    rw [Real.div_rpow (by positivity) ht.le, Real.mul_rpow (by positivity) hZ0,
      Real.mul_rpow (by positivity) hP.le, hfloorRoot, div_eq_mul_inv, ← Real.rpow_neg ht.le] at h
    have hO : O / D.s ≤ (β * (3*A)^r) * (t^(-r)*Z^r) := by
      apply (div_le_iff₀ hs).mpr
      change min 1 (E ^ r) ≤ _
      exact h.trans_eq (by ring)
    have hT : 1 ≤ t^(-r) * (1 + Z^r) :=
      (by linarith : 1 ≤ t^(-r)).trans (le_mul_of_one_le_right (by positivity) (by linarith))
    have hT' : t^(-r)*Z^r ≤ t^(-r)*(1+Z^r) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg ht.le _)
    calc
      _ ≤ 1 + (β*(3*A)^r)*(t^(-r)*Z^r) := add_le_add (le_refl _) hO
      _ ≤ t^(-r)*(1+Z^r) + (β*(3*A)^r)*(t^(-r)*(1+Z^r)) :=
        add_le_add hT (mul_le_mul_of_nonneg_left hT' (by positivity))
      _ = _ := by dsimp only [R]; ring
  have hcost := (hpowers D.N t hstable.2.1 hstable.2.2.2.1.1).2.1
  change x⁻¹ * t ^ (-(6/5:ℝ)) ≤ P at hcost
  have hratio : (1+O/D.s)/(x*t) ≤ R*P*(1+Z^r) := by
    calc
      _ ≤ (R*t^(-r)*(1+Z^r))/(x*t) := div_le_div_of_nonneg_right hroot (mul_nonneg hx.le ht.le)
      _ = R*(x⁻¹*t ^ (-(6/5:ℝ)))*(1+Z^r) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg_one t,
          show (-(6/5:ℝ)) = -r + (-1) by norm_num [r], Real.rpow_add ht]
        ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost (by linarith)) (by linarith)
  have htraceD := hBall D ((le_max_right _ _).trans hN) hβD hstable
  change t*defect D ≤ B*x⁻¹ + B*L^B*((x*D.s)⁻¹ + (1+O/D.s)/(x*t)) at htraceD
  have hLB : 1 ≤ L^B := Real.one_le_rpow hL hB.le
  have hwhole : P*Z ≤ (S*L^B*(1+Z^r))*P := by
    rw [hscaled]
    calc
      _ ≤ P + (B*x⁻¹ + B*L^B*((x*D.s)⁻¹ + (1+O/D.s)/(x*t))) :=
        add_le_add (le_refl _) htraceD
      _ ≤ P + (B*P + B*L^B*(β*P + R*P*(1+Z^r))) :=
        add_le_add (le_refl _) (add_le_add (mul_le_mul_of_nonneg_left hsite hB.le)
          (mul_le_mul_of_nonneg_left (add_le_add hthermal hratio)
            (show 0 ≤ B * L^B by positivity)))
      _ ≤ _ := by
        dsimp only [S]
        have hy : 1 ≤ L^B*(1+Z^r) :=
          hLB.trans (le_mul_of_one_le_right (by linarith) (by linarith))
        nlinarith only [mul_nonneg hP.le (sub_nonneg.mpr hy),
          mul_nonneg (mul_nonneg hB.le hP.le) (sub_nonneg.mpr hy),
          mul_nonneg (mul_nonneg (mul_nonneg hB.le (by linarith : 0 ≤ L^B))
            (mul_nonneg hβpos.le hP.le)) (show 0 ≤ Z^r by linarith)]
  have hzBound : Z ≤ S*L^B*(1+Z^r) :=
    le_of_mul_le_mul_left (by simpa only [mul_comm _ P] using hwhole) hP
  have hclosed := habsorb.2 Z S L B r hZ (by linarith) hL hB.le hr hr1 hzBound
  have hCL : 1 ≤ L^C := Real.one_le_rpow hL hC.le
  have hCR : R ≤ C*L^C := hRC.trans (le_mul_of_one_le_right hC.le hCL)
  have hCS : S*L^B ≤ C*L^C :=
    mul_le_mul hSC (Real.rpow_le_rpow_of_exponent_le hL hBC) (by linarith) hC.le
  have hclosed' : Z ≤ C*L^C := hclosed.trans
    (mul_le_mul hSCpow (Real.rpow_le_rpow_of_exponent_le hL hdC) (by positivity) hC.le)
  change _ ≤ _ ∧ _ ≤ _ ∧ _
  refine ⟨hroot.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCR (Real.rpow_nonneg ht.le _)) (by linarith)),
    hzBound.trans (mul_le_mul_of_nonneg_right hCS (by linarith)), ?_⟩
  have h := mul_le_mul_of_nonneg_left hclosed' hP.le
  rw [hscaled] at h
  nlinarith only [h, hP.le]

end SKUpper
