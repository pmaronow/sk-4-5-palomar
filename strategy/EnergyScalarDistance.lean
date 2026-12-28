module
public import UFineCDF
import all UFineCDF
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem scalarCDFDistance_le_of_primitive (β : ℝ) (μ : Paper.ParisiMeasure)
    {δ top L : ℝ} (hδ : 0 < δ) (htop : top ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L)
    (hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y < top →
      Paper.parisiCDF (scalarReference β) y-Paper.parisiCDF (scalarReference β) x ≤ L*(y-x))
    (hZero : Paper.parisiCDF (scalarReference β) 0 = 0)
    (hTop : ∀ x ∈ Icc top 1, Paper.parisiCDF (scalarReference β) x = 1)
    (hE : scalarReferencePrimitiveEnergy β μ ≤ δ^5) :
    Paper.parisiCDFDistance μ (scalarReference β) ≤ (L+19)*δ := by
  let F := Paper.parisiCDF μ
  let G := Paper.parisiCDF (scalarReference β)
  let W := Icc (top-2*δ) (top+δ)
  let A := (L+16)*δ
  have hW : MeasurableSet W := measurableSet_Icc
  have hA : 0 ≤ A := by unfold A; positivity
  have hPt (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : |F x-G x| ≤ A+W.indicator (fun _ => 1) x := by
    by_cases hInt : x+2*δ ≤ top
    · exact (scalarCDF_deviation_interior β μ hδ htop.2.le hL hLip hZero hE hx.1.le hInt).trans
        (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) x))
    · by_cases hTopX : x ≤ top+δ
      · have hxW : x ∈ W := ⟨by linarith only [lt_of_not_ge hInt],hTopX⟩
        rw [Set.indicator_of_mem hxW]
        have hLower : -(1:ℝ) ≤ F x-G x := by
          unfold F G
          linarith only [Paper.parisiCDF_nonneg μ x,Paper.parisiCDF_le_one (scalarReference β) x]
        have hUpper : F x-G x ≤ (1:ℝ) := by
          unfold F G
          linarith only [Paper.parisiCDF_le_one μ x,Paper.parisiCDF_nonneg (scalarReference β) x]
        have he := abs_le.mpr ⟨hLower,hUpper⟩
        exact he.trans (le_add_of_nonneg_left hA)
      · have hx' := (lt_of_not_ge hTopX).le
        have ht₁ := hx'.trans hx.2
        have he : 1-F (top+δ) ≤ 4*δ := by
          have hTail := scalarCDF_top_tail β μ htop.1.le hδ ht₁ hTop
          have h₁ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hE (half_pos hδ).le)
          have h₂ : Real.sqrt (δ^5/(δ/2)) ≤ 2*δ^2 := by
            apply (Real.sqrt_le_iff).mpr
            refine ⟨by positivity,?_⟩
            rw [show δ^5/(δ/2)=2*δ^4 by field_simp [hδ.ne']]
            nlinarith only [pow_nonneg hδ.le 4]
          exact hTail.trans ((div_le_div_of_nonneg_right (h₁.trans h₂) (half_pos hδ).le).trans_eq (by field_simp [hδ.ne'] ; norm_num))
        have hg := hTop x ⟨(le_add_of_nonneg_right hδ.le).trans hx',hx.2⟩
        change G x = 1 at hg
        rw [hg,abs_of_nonpos (sub_nonpos.mpr (Paper.parisiCDF_le_one μ x)),neg_sub]
        have hn : 1-F x ≤ 4*δ := (sub_le_sub_left (Paper.parisiCDF_monotone μ hx') 1).trans he
        have h4 : 4*δ ≤ A := by unfold A; nlinarith only [mul_nonneg hL hδ.le,hδ.le]
        exact (hn.trans h4).trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => zero_le_one) x))
  rw [Paper.parisiCDFDistance,intervalIntegral.integral_of_le zero_le_one]
  have hInt₁ : IntegrableOn (W.indicator fun _ => (1:ℝ)) (Ioc (0:ℝ) 1) :=
    (integrable_const (1:ℝ)).indicator hW
  refine (setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _) hPt ((integrable_const A).add hInt₁)).trans ?_
  rw [integral_add (integrable_const A) hInt₁,integral_const,measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le zero_le_one,
    sub_zero,smul_eq_mul,one_mul,integral_indicator hW,integral_const,measureReal_restrict_apply_univ,
    smul_eq_mul,mul_one,measureReal_restrict_apply hW]
  have hW' : volume.real W = 3*δ := by
    unfold W
    rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith only [hδ])]
    ring
  have hVol : volume.real (W ∩ Ioc (0:ℝ) 1) ≤ 3*δ :=
    (measureReal_mono (μ:=volume) inter_subset_left (by unfold W; exact measure_Icc_lt_top.ne)).trans_eq hW'
  unfold A
  linarith only [hVol]

open private scalarPrimitiveForUpper from UFineCDF

theorem trialCenter_imageCDFDistance {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
    ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
    ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
    let D := atProfile O μ
    Paper.parisiCDFDistance (imageProfile D) (scalarReference β) ≤ C*pressureWidth D := by
  obtain ⟨top,a,c,L,hTop,ha,hc,hcL,_,_,hAbove,_,hNear,hLip⟩ :=
    scalarReferenceComparisonReferenceSupport β hβ
  obtain ⟨K,hK,hPrim⟩ := scalarPrimitiveForUpper β hβ
  obtain ⟨B,hB,hBnd⟩ := trialCenterBothExcesses hβ
  let W := (K*B)^(1/5:ℝ)
  have hW : 0 < W := Real.rpow_pos_of_pos (mul_pos hK hB) _
  have hL : 0 ≤ L := hc.le.trans hcL
  have h0 : Paper.parisiCDF (scalarReference β) 0 = 0 := by
    have h := (hNear 0 ⟨le_rfl,ha.1.le⟩).2
    rw [mul_zero] at h
    exact le_antisymm h (Paper.parisiCDF_nonneg _ _)
  refine ⟨(L+19)*W,by positivity,?_⟩
  intro n hn ρ hρ hρ' O hO ho μ hp
  dsimp only
  let D := atProfile O μ
  let P := pressureBudget n / ρ + defect D
  have hρ₀ : 0 < ρ := (pow_pos (radius_pos (by omega : 0 < n)) 2).trans_le hρ
  have hP : 0 < P := add_pos_of_pos_of_nonneg
    (div_pos (pow_pos (radius_pos (by omega : 0 < n)) _) hρ₀)
    (vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _)
  have hPW : pressureWidth D = P^(1/5:ℝ) := by
    unfold pressureWidth P
    rw [show D.N = n from hO.1,show D.ρ = ρ from hO.2.2.1]
  let δ := W*pressureWidth D
  have hδ : 0 < δ := mul_pos hW (hPW.symm ▸ Real.rpow_pos_of_pos hP _)
  have hδeq : δ^5 = K*(B*P) := by
    unfold δ W
    rw [hPW,← Real.mul_rpow (mul_nonneg hK.le hB.le) hP.le,
      show (1/5:ℝ) = ((5:ℕ):ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by decide : (5:ℕ) ≠ 0)]
    ring
  have hE : scalarReferencePrimitiveEnergy β (imageProfile D) ≤ δ^5 := by
    rw [hδeq]
    exact (hPrim _).trans (mul_le_mul_of_nonneg_left (hBnd n hn ρ hρ hρ' O hO ho μ hp).2 hK.le)
  exact (scalarCDFDistance_le_of_primitive β (imageProfile D) hδ hTop hL hLip h0
    (fun z hz => (hAbove z hz).1) hE).trans_eq (by unfold δ; ring)

end
end SKSharp.Energy
