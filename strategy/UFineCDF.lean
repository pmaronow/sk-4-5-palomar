module
public import UActualWidth
import all SKUpper.W.K_I_3_3_154dc038eee7.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory SKUpper QuantitativeFollowup QuantitativePaper
open scoped ENNReal

namespace SKSharp
noncomputable section

open private sr_small_point_len sr_diff_bound sr_window_upper sr_window_lower sr_root_bound
  from SKUpper.W.K_I_3_3_154dc038eee7.Main

theorem scalarCDF_deviation_interior (β : ℝ) (μ : Paper.ParisiMeasure)
    {δ top L : ℝ} (hδ : 0 < δ) (htop : top ≤ 1) (hL : 0 ≤ L)
    (hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < top →
      Paper.parisiCDF (scalarReference β) y - Paper.parisiCDF (scalarReference β) x ≤ L*(y-x))
    (hZero : Paper.parisiCDF (scalarReference β) 0 = 0)
    (hE : scalarReferencePrimitiveEnergy β μ ≤ δ^5)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq : q + 2*δ ≤ top) :
    |Paper.parisiCDF μ q - Paper.parisiCDF (scalarReference β) q| ≤ (L+16)*δ := by
  let h := δ/4
  let F := Paper.parisiCDF μ
  let G := Paper.parisiCDF (scalarReference β)
  have hh : 0 < h := by dsimp [h]; positivity
  have he : 2 * Real.sqrt (δ^5/h) ≤ 16*δ*h := by
    simpa only [one_mul,Real.sqrt_one,mul_one] using
      (sr_root_bound 1 (δ^5) δ h (by norm_num) rfl hδ.le hh (by dsimp [h]; linarith))
  apply abs_le.mpr
  constructor
  · by_cases hqL : δ ≤ q
    · obtain ⟨a,ha,haE⟩ := sr_small_point_len β μ (δ^5) h hE (q-3*h) (q-2*h)
        (by linarith) (by ring) (by dsimp [h] at *; linarith) (by linarith)
      obtain ⟨b,hb,hbE⟩ := sr_small_point_len β μ (δ^5) h hE (q-h) q
        (by linarith) (by ring) (by dsimp [h] at *; linarith) (by linarith)
      have hab : a < b := by linarith [ha.2,hb.1]
      have hlen : h ≤ b-a := by linarith [ha.2,hb.1]
      have hbq : b ≤ q := hb.2.le
      have hb1 : b ≤ 1 := by linarith
      have hg : ∀ x ∈ Icc a b, 1*(G q-L*δ) ≤ G x := by
        intro x hx
        have hxx : 0 ≤ x := by
          have ha' := ha.1
          have hx' := hx.1
          dsimp [h] at ha'
          linarith
        have hxq := hx.2.trans hbq
        have hDiff := hLip x q hxx hxq (by linarith)
        have hDist : q-x ≤ δ := by
          have ha' := ha.1
          have hx' := hx.1
          dsimp [h] at ha'
          linarith
        have hB := mul_le_mul_of_nonneg_left hDist hL
        change G q - G x ≤ _ at hDiff
        linarith only [hDiff,hB]
      have hd := (sr_diff_bound β μ haE hbE).2
      have hw := sr_window_lower β μ 1 (G q-L*δ) q a b hbq hab hb1 hg
      have hmul := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 16*δ by positivity)
      have hp : (b-a)*((G q-L*δ)-F q) ≤ (b-a)*(16*δ) := by
        change (b-a)*(1*(G q-L*δ)) ≤ (b-a)*F q + _ at hw
        linarith only [hw,hd,he,hmul]
      have hp' := le_of_mul_le_mul_left hp (sub_pos.mpr hab)
      change -((L+16)*δ) ≤ F q-G q
      linarith only [hp']
    · have hG := hLip 0 q le_rfl hq₀ (by linarith)
      rw [hZero,sub_zero,sub_zero] at hG
      have hGd := hG.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hqL) hL)
      have hF := Paper.parisiCDF_nonneg μ q
      have hRem : 0 ≤ 16*δ := by positivity
      linarith only [hGd,hF,hRem]
  · obtain ⟨a,ha,haE⟩ := sr_small_point_len β μ (δ^5) h hE q (q+h)
      (by linarith) (by ring) hq₀ (by dsimp [h] at *; linarith)
    obtain ⟨b,hb,hbE⟩ := sr_small_point_len β μ (δ^5) h hE (q+2*h) (q+3*h)
      (by linarith) (by ring) (by linarith) (by dsimp [h] at *; linarith)
    have hab : a < b := by linarith [ha.2,hb.1]
    have hlen : h ≤ b-a := by linarith [ha.2,hb.1]
    have hqa : q ≤ a := ha.1.le
    have hb1 : b ≤ 1 := by
      have hb' := hb.2
      dsimp [h] at hb'
      linarith
    have hg : ∀ x ∈ Icc a b, G x ≤ 1*(G q+L*δ) := by
      intro x hx
      have hxq := hqa.trans hx.1
      have hDist : x-q ≤ δ := by
        have hb' := hb.2
        have hx' := hx.2
        dsimp [h] at hb'
        linarith
      have hDiff := hLip q x hq₀ hxq (by linarith)
      have hB := mul_le_mul_of_nonneg_left hDist hL
      change G x - G q ≤ _ at hDiff
      linarith only [hDiff,hB]
    have hd := (sr_diff_bound β μ haE hbE).1
    have hw := sr_window_upper β μ 1 (G q+L*δ) q a b hqa hab hb1 hg
    have hmul := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 16*δ by positivity)
    have hp : (b-a)*(F q-(G q+L*δ)) ≤ (b-a)*(16*δ) := by
      change (b-a)*F q ≤ (b-a)*(1*(G q+L*δ)) + _ at hw
      linarith only [hw,hd,he,hmul]
    have hp' := le_of_mul_le_mul_left hp (sub_pos.mpr hab)
    change F q-G q ≤ (L+16)*δ
    linarith only [hp']

private theorem scalarPrimitiveForUpper : ScalarReferenceComparisonPrimitiveCoercivityStatement := by
  have support := scalarReferenceComparisonReferenceSupport
  have control := SKUpper.W.K_I_3_2a_d9451d3442cc.main support
  have fourth := scalarReferenceShiftFourthMoment_of_deps control
    SKUpper.W.K_I_3_2c_8133e3dcb42a.main SKUpper.W.K_I_3_2d_cab38d6f4023.main
  exact scalarReferenceComparisonPrimitiveCoercivity_of_deps control
    SKUpper.W.K_I_3_2b_d69f912b5134.main fourth scalarReferenceMultiplierLower

theorem trialCenterInteriorCDF_with_reference_top {β : ℝ} (hβ : 1 < β) :
    ∃ top Cw C : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ Cw ∧ 1 ≤ C ∧
    (∀ z ∈ Icc top 1, Paper.parisiCDF (scalarReference β) z = 1) ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let Δ := Cw*pressureWidth D
      ∀ q t : ℝ, 0 ≤ q → q ≤ t → t+2*Δ ≤ top →
        ∀ ν ∈ ({D.profile.val,imageProfile D} : Set Paper.ParisiMeasure),
        Paper.parisiCDF ν t - Paper.parisiCDF ν q ≤ C*((t-q)+Δ) := by
  obtain ⟨top,r,c,L,hTop,hr,hc,hcL,_,_,hAbove,_,hNear,hLip⟩ :=
    scalarReferenceComparisonReferenceSupport β hβ
  obtain ⟨K,hK,hPrim⟩ := scalarPrimitiveForUpper β hβ
  obtain ⟨B,hB,hBnd⟩ := trialCenterBothExcesses hβ
  let Cw := max 1 ((K*B)^(1/5:ℝ))
  let C := 1+2*(L+16)
  have hL := hc.le.trans hcL
  have hZero : Paper.parisiCDF (scalarReference β) 0 = 0 := by
    have h := (hNear 0 ⟨le_rfl,hr.1.le⟩).2
    rw [mul_zero] at h
    exact le_antisymm h (Paper.parisiCDF_nonneg _ _)
  refine ⟨top,Cw,C,hTop,le_max_left _ _,by dsimp [C]; linarith,(fun z hz => (hAbove z hz).1),?_⟩
  intro n hn ρ hρ hρ' O hO ho μ hp
  let D := atProfile O μ
  let Δ := Cw*pressureWidth D
  let P := pressureBudget n / ρ + defect D
  have hρ₀ : 0 < ρ := (pow_pos (radius_pos (by omega : 0 < n)) 2).trans_le hρ
  have hP : 0 < P := add_pos_of_pos_of_nonneg
    (div_pos (pow_pos (radius_pos (by omega : 0 < n)) _) hρ₀)
    (vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _)
  have hW : pressureWidth D = P^(1/5:ℝ) := by
    unfold pressureWidth P
    rw [show D.N = n from hO.1,show D.ρ = ρ from hO.2.2.1]
  have hΔ : 0 < Δ := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (hW.symm ▸ Real.rpow_pos_of_pos hP _)
  have hBudget : K*(B*P) ≤ Δ^5 := by
    have hEq : ((K*B)^(1/5:ℝ)*P^(1/5:ℝ))^5 = K*(B*P) := by
      rw [← Real.mul_rpow (mul_nonneg hK.le hB.le) hP.le]
      rw [show (1/5:ℝ) = ((5:ℕ):ℝ)⁻¹ by norm_num]
      rw [Real.rpow_inv_natCast_pow (by positivity) (by decide : (5:ℕ) ≠ 0)]
      ring
    rw [← hEq]
    apply pow_le_pow_left₀ (by positivity) _ 5
    change _ ≤ Cw*pressureWidth D
    rw [hW]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hP.le _)
  obtain ⟨hPhys,hImg⟩ := hBnd n hn ρ hρ hρ' O hO ho μ hp
  dsimp only
  intro q t hq hqt ht ν hν
  have hνE : scalarReferencePrimitiveEnergy β ν ≤ Δ^5 := by
    apply (hPrim ν).trans
    apply le_trans _ hBudget
    apply mul_le_mul_of_nonneg_left _ hK.le
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hν
    rcases hν with h | h
    · rw [h]
      exact hPhys
    · rw [h]
      exact hImg
  have hSq := scalarCDF_deviation_interior β ν hΔ hTop.2.le hL hLip hZero hνE hq (by linarith)
  have hSt := scalarCDF_deviation_interior β ν hΔ hTop.2.le hL hLip hZero hνE
    (hq.trans hqt) ht
  have hRef := hLip q t hq hqt (by linarith)
  have hInc : 0 ≤ t-q := sub_nonneg.mpr hqt
  have hCL : L ≤ C := by dsimp [C]; linarith
  have hC : 2*(L+16) ≤ C := by dsimp [C]; linarith
  have hFirst := mul_le_mul_of_nonneg_right hCL hInc
  have hLast := mul_le_mul_of_nonneg_right hC hΔ.le
  linarith only [(abs_le.mp hSq).1,(abs_le.mp hSt).2,hRef,hFirst,hLast]

theorem trialCenterInteriorCDF {β : ℝ} (hβ : 1 < β) :
    ∃ top Cw C : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ Cw ∧ 1 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let Δ := Cw*pressureWidth D
      ∀ q t : ℝ, 0 ≤ q → q ≤ t → t+2*Δ ≤ top →
        ∀ ν ∈ ({D.profile.val,imageProfile D} : Set Paper.ParisiMeasure),
        Paper.parisiCDF ν t - Paper.parisiCDF ν q ≤ C*((t-q)+Δ) := by
  obtain ⟨top,Cw,C,hTop,hW,hC,_,hInc⟩ := trialCenterInteriorCDF_with_reference_top hβ
  exact ⟨top,Cw,C,hTop,hW,hC,hInc⟩

private theorem fullCDF_Ioc (μ : Paper.ParisiMeasure) {q t : Level} (hqt : q ≤ t) :
    (μ : Measure Level).real (Ioc q t) = Paper.parisiCDF μ t - Paper.parisiCDF μ q := by
  have hDisj : Disjoint (Iic q) (Ioc q t) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  have he := measureReal_union (μ := (μ : Measure Level)) hDisj measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic hqt] at he
  change _ = ((μ : Measure Level).real (Iic t)) - ((μ : Measure Level).real (Iic q))
  linarith

theorem trialCenterInteriorMass {β : ℝ} (hβ : 1 < β) :
    ∃ top Cw C : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ Cw ∧ 1 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let Δ := Cw*pressureWidth D
      ∀ q t : Level, q ≤ t → (t:ℝ)+2*Δ ≤ top →
        (freeMeasure D).real (Ioc q t) ≤ C*(((t:ℝ)-(q:ℝ))+Δ) := by
  obtain ⟨top,Cw,C,hTop,hW,hC,h⟩ := trialCenterInteriorCDF hβ
  refine ⟨top,Cw,C,hTop,hW,hC,?_⟩
  intro n hn ρ hρ ht O hO ho μ hp
  dsimp only
  intro q t hqt htTop
  let D := atProfile O μ
  have hf : freeMeasure D ≤ (D.profile.val : Measure Level) := by
    rw [← root_add_parisiFreeMeasure D.profile.val D.s
      ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ D.profile.property]
    exact Measure.le_add_left le_rfl
  have hFree : (freeMeasure D).real (Ioc q t) ≤ (D.profile.val : Measure Level).real (Ioc q t) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hf _)
  rw [fullCDF_Ioc _ hqt] at hFree
  exact hFree.trans (h n hn ρ hρ ht O hO ho μ hp q t q.property.1 hqt htTop _ (by simp [D]))

open private sr_tail_sub from SKUpper.W.K_I_3_3_154dc038eee7.Main

theorem scalarCDF_top_tail (β : ℝ) (μ : Paper.ParisiMeasure)
    {top l : ℝ} (htop : 0 ≤ top) (hl : 0 < l) (ht₁ : top+l ≤ 1)
    (hTop : ∀ z ∈ Icc top 1, Paper.parisiCDF (scalarReference β) z = 1) :
    1-Paper.parisiCDF μ (top+l) ≤
      Real.sqrt (scalarReferencePrimitiveEnergy β μ/(l/2))/(l/2) := by
  let E := scalarReferencePrimitiveEnergy β μ
  let T := scalarReferencePrimitive β μ
  have h₁ : top+l/2 ≤ 1 := by linarith
  obtain ⟨a,ha,haE⟩ := sr_small_point_len β μ E (l/2) le_rfl top (top+l/2)
    (by linarith) (by ring) htop h₁
  let d := fun z => Paper.parisiCDF μ z-Paper.parisiCDF (scalarReference β) z
  have hd (u v : ℝ) : IntervalIntegrable d volume u v :=
    (Paper.parisiCDF_intervalIntegrable μ u v).sub
      (Paper.parisiCDF_intervalIntegrable (scalarReference β) u v)
  have ha' : a ≤ top+l := by linarith [ha.2]
  have hY (z : ℝ) (hz : z ∈ Icc a (top+l)) : d z ≤ Paper.parisiCDF μ (top+l)-1 := by
    dsimp [d]
    rw [hTop z ⟨ha.1.le.trans hz.1,hz.2.trans ht₁⟩]
    exact sub_le_sub_right (Paper.parisiCDF_monotone μ hz.2) _
  have hInt := intervalIntegral.integral_mono_on ha' (hd a (top+l))
    intervalIntegrable_const hY
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hNeg (z : ℝ) (hz : z ∈ Icc (top+l) 1) : d z ≤ 0 := by
    dsimp [d]
    rw [hTop z ⟨(by linarith : top ≤ top+l).trans hz.1,hz.2⟩,sub_nonpos]
    exact Paper.parisiCDF_le_one μ z
  have hup : (∫ z in top+l..1, d z) ≤ 0 := by
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_mono_on ht₁ (hd (top+l) 1) intervalIntegrable_const hNeg
  rw [← sr_tail_sub β μ ha' ht₁] at hInt
  change T (top+l) ≤ 0 at hup
  have hδ₀ := sub_nonneg.mpr (Paper.parisiCDF_le_one μ (top+l))
  have hprod := mul_le_mul_of_nonneg_right (show l/2 ≤ top+l-a by linarith [ha.2]) hδ₀
  have hb := (abs_le.mp (Real.abs_le_sqrt haE)).1
  change -Real.sqrt (E/(l/2)) ≤ T a at hb
  apply (le_div_iff₀ (show 0 < l/2 by positivity)).2
  change T a - T (top+l) ≤ (top+l-a)*(Paper.parisiCDF μ (top+l)-1) at hInt
  linarith only [hInt,hup,hprod,hb]

end
end SKSharp
