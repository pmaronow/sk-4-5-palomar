module
public import SKUpper.Route.Marked.ThirdNativeRankPrice
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import all SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2
import all SKUpper.Assemblies.III.TaylorThirdOccurrenceV2
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped BigOperators ENNReal Classical

namespace SKUpper.Route.MarkedHeat.ThirdNative

open private cube_nonneg cube_continuous integral_rpow_mean creationRoot_integral_le
  from SKUpper.Route.Marked.ThirdNativeRankPrice
open private taylor_rankLawMass_le_one taylor_creationQuantile_measurable
  from SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

theorem fractional_creation_moments (D : Trial) (hρ : 0 < D.ρ) {Δ B a : ℝ}
    (hΔ : (D.N : ℝ)⁻¹ ≤ Δ) (hB : 0 ≤ B) (ha : 0 < a)
    (hSize : Δ ^ 2 / D.s ≤ a * logSize D.N ^ a)
    (hBand : ∀ j, (∫ r in cdfBand D j, cube D r ∂freeMeasure D) ≤
      B * (1 + Δ / bandValue D.s j)) :
    let C := ((a+a+2) / Real.log 2 + 2) * (6*(1+a)) * logSize D.N ^ (a+1)
    let P := B * C ^ (3/2 : ℝ)
    (∫ r, cube D r ^ (1/3 : ℝ) ∂freeMeasure D) ≤ P ^ (1/3 : ℝ) ∧
      (∫ r, cube D r ^ (2/3 : ℝ) ∂freeMeasure D) ≤ P ^ (2/3 : ℝ) := by
  intro C P
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let f (r : Level) := cube D r ^ (2/3 : ℝ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2), SKUpper.logSize_ge_one D.N]
  have hP : 0 ≤ P := mul_nonneg hB (Real.rpow_nonneg hC _)
  have hShape (y : ℝ) (hy : D.s ≤ y) :
      y * (1 + Δ / y)^2 ≤ y + 2*Δ + a*logSize D.N^a := by
    have hy₀ : y ≠ 0 := (D.floorRange.1.trans_le hy).ne'
    calc
      _ = y + 2*Δ + Δ^2/y := by field_simp; ring
      _ ≤ _ := by linarith only [hSize, div_le_div_of_nonneg_left (sq_nonneg Δ) D.floorRange.1 hy]
  have h₂ : (∫ r, f r ∂ν) ≤ P ^ (2/3 : ℝ) := by
    refine (creationRoot_integral_le D hρ hB ha ha.le hΔ hSize hShape hBand).trans_eq ?_
    have hL := zero_lt_one.trans_le (SKUpper.logSize_ge_one D.N)
    dsimp only [P, C]
    rw [Real.mul_rpow hB (by positivity : 0 ≤
      (((a+a+2)/Real.log 2+2)*(6*(1+a))*logSize D.N^(a+1))^(3/2 : ℝ)),
      ← Real.rpow_mul hC]
    norm_num
    dsimp only [C]
    rw [Real.rpow_add hL, Real.rpow_one]
    ring
  refine ⟨?_, h₂⟩
  have hconj : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hi₂ : Integrable f ν :=
    ((cube_continuous D hρ).rpow_const fun _ => Or.inr (by norm_num : 0 ≤ (2/3 : ℝ))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₀ (r : Level) : 0 ≤ f r := Real.rpow_nonneg (cube_nonneg D r) _
  have hp (r : Level) : f r ^ (1/2 : ℝ) = cube D r ^ (1/3 : ℝ) := by
    dsimp only [f]
    rw [← Real.rpow_mul (cube_nonneg D r)]
    norm_num
  have hmass : ν.real univ ≤ 1 := by
    rw [show ν = freeMeasure D from rfl, Measure.real, freeMeasure, parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
    linarith [D.floorRange.1]
  calc
    _ ≤ (∫ r, f r ∂ν) ^ (1/2 : ℝ) * (ν.real univ) ^ (1/2 : ℝ) := by
      simpa only [hp] using integral_rpow_mean hi₂ h₀ hconj
    _ ≤ (∫ r, f r ∂ν) ^ (1/2 : ℝ) :=
      mul_le_of_le_one_right (Real.rpow_nonneg (integral_nonneg h₀) _)
        (Real.rpow_le_one measureReal_nonneg hmass (by norm_num))
    _ ≤ (P ^ (2/3 : ℝ)) ^ (1/2 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg h₀) h₂ (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hP]; norm_num

def cubicOccurrenceRoot (D : Trial) (p q : Level) {n : ℕ}
    (r : Fin n → ℝ) (a : Fin 2 ⊕ Fin n) : ℝ :=
  (taylorOccurrenceChargeAtV2 (D := D) (![cube D p,cube D q]) (cube D) r a) ^ (1/3 : ℝ)

def budgetCube (D : Trial) (p q : Level) (P : ℝ) {n : ℕ}
    (a : Fin 2 ⊕ Fin n) : ℝ :=
  Sum.elim (![cube D p,cube D q]) (fun _ => P) a

private theorem budgetCube_nonneg (D : Trial) (p q : Level) {P : ℝ} (hP : 0 ≤ P)
    {n : ℕ} (a : Fin 2 ⊕ Fin n) : 0 ≤ budgetCube D p q P a := by
  cases a with
  | inl a =>
    fin_cases a
    · exact cube_nonneg D p
    · exact cube_nonneg D q
  | inr _ => exact hP

private theorem occurrenceRoot_nonneg (D : Trial) (p q : Level)
    {n : ℕ} (r : Fin n → ℝ) (a : Fin 2 ⊕ Fin n) : 0 ≤ cubicOccurrenceRoot D p q r a := by
  apply Real.rpow_nonneg
  cases a with
  | inl a =>
    fin_cases a
    · exact cube_nonneg D p
    · exact cube_nonneg D q
  | inr a => exact cube_nonneg D _

private theorem cube_root_sq (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1/3 : ℝ))^2 = x ^ (2/3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private theorem rank_law_real_mass_le_one (D : Trial) (n : ℕ) :
    (taylorCreationRankLawV2 D n).real univ ≤ 1 := by
  simpa only [Measure.real, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (taylor_rankLawMass_le_one D n)

private theorem twoSlot_cube_bound (D : Trial) (hρ : 0 < D.ρ) (p q : Level)
    {P : ℝ} (hP : 0 ≤ P)
    (h₁ : (∫ z, cube D z ^ (1/3 : ℝ) ∂freeMeasure D) ≤ P ^ (1/3 : ℝ))
    (h₂ : (∫ z, cube D z ^ (2/3 : ℝ) ∂freeMeasure D) ≤ P ^ (2/3 : ℝ))
    {n : ℕ} (a b : Fin 2 ⊕ Fin n) :
    let μ := taylorCreationRankLawV2 D n
    let f := fun r => cubicOccurrenceRoot D p q r a * cubicOccurrenceRoot D p q r b
    Integrable f μ ∧
      (∫ r, f r ∂μ) ≤ (budgetCube D p q P a) ^ (1/3 : ℝ) *
        (budgetCube D p q P b) ^ (1/3 : ℝ) := by
  intro μ f
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let F (r : Fin n → ℝ) (i : Fin n) := cube D (freeQuantile D (r i)) ^ (1/3 : ℝ)
  let G (r : Fin n → ℝ) (i : Fin n) := cube D (freeQuantile D (r i)) ^ (2/3 : ℝ)
  let U (i : Fin 2) := (![cube D p, cube D q] : Fin 2 → ℝ) i ^ (1/3 : ℝ)
  have hU (i : Fin 2) : 0 ≤ U i := Real.rpow_nonneg
    (budgetCube_nonneg D p q hP (Sum.inl i : Fin 2 ⊕ Fin n)) _
  have hFI (i : Fin n) : Integrable (fun r => F r i) μ :=
    taylorCreationRank_integrableV2 i
      (((cube_continuous D hρ).rpow_const fun _ => Or.inr (by norm_num : 0 ≤ (1/3 : ℝ))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hGI (i : Fin n) : Integrable (fun r => G r i) μ :=
    taylorCreationRank_integrableV2 i
      (((cube_continuous D hρ).rpow_const fun _ => Or.inr (by norm_num : 0 ≤ (2/3 : ℝ))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hF₁ (i : Fin n) : (∫ r, F r i ∂μ) ≤ P ^ (1/3 : ℝ) := by
    refine (taylorCreationRankIntegral_leV2 i ?_ (fun z => Real.rpow_nonneg (cube_nonneg D z) _)).trans h₁
    exact ((cube_continuous D hρ).rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG₂ (i : Fin n) : (∫ r, G r i ∂μ) ≤ P ^ (2/3 : ℝ) := by
    refine (taylorCreationRankIntegral_leV2 i ?_ (fun z => Real.rpow_nonneg (cube_nonneg D z) _)).trans h₂
    exact ((cube_continuous D hρ).rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change Integrable (fun _ => U a * U b) μ ∧ (∫ _, U a * U b ∂μ) ≤ U a * U b
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left (mul_nonneg (hU a) (hU b)) (rank_law_real_mass_le_one D n)
    | inr b =>
      change Integrable (fun r => U a * F r b) μ ∧
        (∫ r, U a * F r b ∂μ) ≤ U a * P ^ (1/3 : ℝ)
      refine ⟨(hFI b).const_mul _, ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hF₁ b) (hU a)
  | inr a =>
    cases b with
    | inl b =>
      change Integrable (fun r => F r a * U b) μ ∧
        (∫ r, F r a * U b ∂μ) ≤ P ^ (1/3 : ℝ) * U b
      refine ⟨(hFI a).mul_const _, ?_⟩
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hF₁ a) (hU b)
    | inr b =>
      change Integrable (fun r => F r a * F r b) μ ∧
        (∫ r, F r a * F r b ∂μ) ≤ P ^ (1/3 : ℝ) * P ^ (1/3 : ℝ)
      have hfi (r : Fin n → ℝ) (i : Fin n) : 0 ≤ F r i :=
        Real.rpow_nonneg (cube_nonneg D _) _
      have hPoint (r : Fin n → ℝ) : F r a * F r b ≤ (G r a + G r b)/2 := by
        have ha : (F r a)^2 = G r a := cube_root_sq _ (cube_nonneg D _)
        have hb : (F r b)^2 = G r b := cube_root_sq _ (cube_nonneg D _)
        nlinarith only [sq_nonneg (F r a-F r b), ha, hb]
      have hInt : Integrable (fun r => (G r a+G r b)/2) μ :=
        Integrable.div_const ((hGI a).add (hGI b)) 2
      have hProd : Integrable (fun r => F r a * F r b) μ :=
        hInt.mono' ((hFI a).aestronglyMeasurable.mul (hFI b).aestronglyMeasurable)
          (.of_forall fun r => by rw [Real.norm_of_nonneg (mul_nonneg (hfi r a) (hfi r b))]; exact hPoint r)
      refine ⟨hProd, (integral_mono hProd hInt hPoint).trans ?_⟩
      rw [integral_div, integral_add (hGI a) (hGI b), ← pow_two, cube_root_sq P hP]
      linarith only [hG₂ a, hG₂ b]

theorem fixedOriginal_cube_product (D : Trial) (hρ : 0 < D.ρ) (p q : Level)
    {P : ℝ} (hP : 0 ≤ P)
    (h₁ : (∫ z, cube D z ^ (1/3 : ℝ) ∂freeMeasure D) ≤ P ^ (1/3 : ℝ))
    (h₂ : (∫ z, cube D z ^ (2/3 : ℝ) ∂freeMeasure D) ≤ P ^ (2/3 : ℝ))
    {n : ℕ} (i : Fin 2) (a b : Fin 2 ⊕ Fin n) :
    let μ := taylorCreationRankLawV2 D n
    let f := fun r => cubicOccurrenceRoot D p q r (.inl i) *
      (cubicOccurrenceRoot D p q r a * cubicOccurrenceRoot D p q r b)
    Integrable f μ ∧ (∫ r, f r ∂μ) ≤
      (budgetCube D p q P (Sum.inl i : Fin 2 ⊕ Fin n) +
        budgetCube D p q P a + budgetCube D p q P b)/3 := by
  intro μ f
  let u := budgetCube D p q P (Sum.inl i : Fin 2 ⊕ Fin n)
  let v := budgetCube D p q P a
  let w := budgetCube D p q P b
  have hu := budgetCube_nonneg D p q hP (Sum.inl i : Fin 2 ⊕ Fin n)
  have hv := budgetCube_nonneg D p q hP a
  have hw := budgetCube_nonneg D p q hP b
  obtain ⟨hint,hbound⟩ := twoSlot_cube_bound D hρ p q hP h₁ h₂ a b
  refine ⟨hint.const_mul (u ^ (1/3 : ℝ)), ?_⟩
  change (∫ r, u ^ (1/3 : ℝ) * (cubicOccurrenceRoot D p q r a *
    cubicOccurrenceRoot D p q r b) ∂μ) ≤ (u+v+w)/3
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hu _)).trans ?_
  rw [← mul_assoc]
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1/3) (w₂ := 1/3) (w₃ := 1/3) (by norm_num) (by norm_num) (by norm_num)
      hu hv hw (by norm_num)
  convert h using 1 <;> ring

private theorem budgetCube_le (D : Trial) (p q : Level) {P : ℝ} (hP : 0 ≤ P)
    {n : ℕ} (a : Fin 2 ⊕ Fin n) : budgetCube D p q P a ≤ cube D p + cube D q + P := by
  cases a with
  | inl a =>
    fin_cases a
    · change cube D p ≤ _
      linarith only [cube_nonneg D q, hP]
    · change cube D q ≤ _
      linarith only [cube_nonneg D p, hP]
  | inr a =>
    change P ≤ _
    linarith only [cube_nonneg D p, cube_nonneg D q]

theorem mixedOccurrence_abs_integral_le (D : Trial) (hρ : 0 < D.ρ) (p q : Level)
    {P : ℝ} (hP : 0 ≤ P)
    (h₁ : (∫ z, cube D z ^ (1/3 : ℝ) ∂freeMeasure D) ≤ P ^ (1/3 : ℝ))
    (h₂ : (∫ z, cube D z ^ (2/3 : ℝ) ∂freeMeasure D) ≤ P ^ (2/3 : ℝ))
    {n : ℕ} (o : Fin 3 → Fin 2 ⊕ Fin n) (hOld : ∃ i j, o i = .inl j)
    (pay : (Fin n → ℝ) → ℝ) {A rate : ℝ} (hA : 0 ≤ A) (hRate : 0 ≤ rate)
    (hPay : ∀ᵐ r ∂taylorCreationRankLawV2 D n,
      |pay r| ≤ (A*rate) * ∏ a, cubicOccurrenceRoot D p q r (o a)) :
    |∫ r, pay r ∂taylorCreationRankLawV2 D n| ≤
      (A*rate) * (cube D p + cube D q + P) := by
  let μ := taylorCreationRankLawV2 D n
  let f (r : Fin n → ℝ) := ∏ a, cubicOccurrenceRoot D p q r (o a)
  let C := A * rate
  have hC : 0 ≤ C := mul_nonneg hA hRate
  obtain ⟨i,j,hj⟩ := hOld
  have haux (a b : Fin 2 ⊕ Fin n) (e : f = fun r => cubicOccurrenceRoot D p q r (.inl j) *
      (cubicOccurrenceRoot D p q r a * cubicOccurrenceRoot D p q r b)) :
      Integrable f μ ∧ (∫ r, f r ∂μ) ≤ cube D p + cube D q + P := by
    obtain ⟨hi,hb⟩ := fixedOriginal_cube_product D hρ p q hP h₁ h₂ j a b
    rw [e]
    refine ⟨hi, hb.trans ?_⟩
    linarith only [budgetCube_le D p q hP (Sum.inl j : Fin 2 ⊕ Fin n),
      budgetCube_le D p q hP a, budgetCube_le D p q hP b]
  have hF : Integrable f μ ∧ (∫ r, f r ∂μ) ≤ cube D p + cube D q + P := by
    fin_cases i
    · change o 0 = .inl j at hj
      apply haux (o 1) (o 2)
      funext r
      simp only [f, Fin.prod_univ_three, hj]
      ring
    · change o 1 = .inl j at hj
      apply haux (o 0) (o 2)
      funext r
      simp only [f, Fin.prod_univ_three, hj]
      ring
    · change o 2 = .inl j at hj
      apply haux (o 0) (o 1)
      funext r
      simp only [f, Fin.prod_univ_three, hj]
      ring
  calc
    _ ≤ ∫ r, C * f r ∂μ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hF.1.const_mul C)
        (by simpa only [Real.norm_eq_abs] using hPay)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hF.2 hC

end SKUpper.Route.MarkedHeat.ThirdNative
