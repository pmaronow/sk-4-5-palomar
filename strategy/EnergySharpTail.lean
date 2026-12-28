module
public import EnergyTailPowers
public import EnergyTailClock

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem elapsedClock_growing_lower (D : Trial) (hρ : 0 < D.ρ) {v α : ℝ}
    (hv : 0 < v) (hα : 0 ≤ α) (q u : Level) (hqu : q ≤ u)
    (hCDF : ∀ x ∈ Icc (q:ℝ) 1, α*(v+(x-q)) ≤ cdf D x) :
    (α^2/8)*clockMass D.N D.β D.ρ*((u:ℝ)-q)*(v+((u:ℝ)-q))^2 ≤ elapsedClock D q u := by
  let d := (u:ℝ)-q
  let z := ((q:ℝ)+u)/2
  have hquR : (q:ℝ) ≤ (u:ℝ) := hqu
  have hd : 0 ≤ d := sub_nonneg.mpr hquR
  have hqz : (q:ℝ) ≤ z := by unfold z; linarith only [hquR]
  have hzu : z ≤ (u:ℝ) := by unfold z; linarith only [hquR]
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) := fun x _ hxy =>
    pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  have hA : (∫ _ in z..(u:ℝ), (α*((v+d)/2))^2) ≤ ∫ x in z..(u:ℝ), cdf D x^2 := by
    apply intervalIntegral.integral_mono_on hzu intervalIntegrable_const hm.intervalIntegrable
    intro x hx
    have hB : (v+d)/2 ≤ v+(x-q) := by
      have hzx : z ≤ x := hx.1
      unfold z at hzx
      unfold d
      linarith only [hv,hzx]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hB hα).trans (hCDF x ⟨hqz.trans hx.1,hx.2.trans u.property.2⟩)) 2
  have hB : (∫ x in z..(u:ℝ), cdf D x^2) ≤ ∫ x in (q:ℝ)..(u:ℝ), cdf D x^2 := by
    apply intervalIntegral.integral_mono_interval hqz hzu le_rfl
    · exact ae_of_all _ fun _ => sq_nonneg _
    · exact hm.intervalIntegrable
  rw [intervalIntegral.integral_const,smul_eq_mul] at hA
  change (α^2/8)*clockMass D.N D.β D.ρ*d*(v+d)^2 ≤
    clockMass D.N D.β D.ρ * ∫ x in (q:ℝ)..(u:ℝ), cdf D x^2
  calc
    _ = clockMass D.N D.β D.ρ * (((u:ℝ)-z)*(α*((v+d)/2))^2) := by unfold z d; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hA.trans hB) (clockMass_pos D hρ).le

private theorem sqrt_product_inverse {c h z : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (hz : 0 ≤ z) :
    Real.sqrt (1/(c*h*z^2)) = (Real.sqrt c)⁻¹*((Real.sqrt h)⁻¹/z) := by
  rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_mul (mul_nonneg hc hh),
    Real.sqrt_mul hc,Real.sqrt_sq hz,one_div,mul_inv,mul_inv,div_eq_mul_inv]
  ring

theorem tailClock_le_of_linear_mass_clock (D : Trial) (hρ : 0 < D.ρ) {η v c K : ℝ}
    (hη : 0 < η) (hv : 0 < v) (hc : 0 < c) (hK : 0 ≤ K) (q : Level)
    (hMass : LinearTailMass (D.profile.val : Measure Level) (fun u => (u:ℝ)-q) η K)
    (hClock : ∀ u : Level, (q:ℝ)+η ≤ (u:ℝ) →
      c*clockMass D.N D.β D.ρ*((u:ℝ)-q)*(v+((u:ℝ)-q))^2 ≤ elapsedClock D q u) :
    tailClock D η q ≤ 5*K / Real.sqrt (c*v) := by
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := clockMass_pos D hρ
  let d : Level → ℝ := fun u => (u:ℝ)-q
  have hd : Measurable d := measurable_subtype_coe.sub_const _
  let G := inverseHalfNear d η v
  let H := inverseThreeHalvesFar d η v
  have hG := inverseHalfNear_integrable (μ:=(D.profile.val : Measure Level)) d hd (v:=v) hη
  have hH := inverseThreeHalvesFar_integrable (μ:=(D.profile.val : Measure Level)) d hd (v:=v) hη
  have hF (u : Level) : tailClockIntegrand D η q u ≤ (Real.sqrt c)⁻¹*(v⁻¹*G u + H u) := by
    have hg : 0 ≤ G u := inverseHalfNear_nonneg d hη u
    have hhf : 0 ≤ H u := inverseThreeHalvesFar_nonneg d hη u
    unfold tailClockIntegrand
    split_ifs with hu
    · have hηu : η ≤ d u := le_sub_iff_add_le'.mpr hu
      have hh : 0 < d u := hη.trans_le hηu
      have hz : 0 < v+d u := add_pos hv hh
      have hBase : 0 < c*M*d u*(v+d u)^2 := by positivity
      have hE : Real.sqrt (M/elapsedClock D q u) ≤ (Real.sqrt c)⁻¹*((Real.sqrt (d u))⁻¹/(v+d u)) := by
        rw [← sqrt_product_inverse hc.le hh.le hz.le]
        apply Real.sqrt_le_sqrt
        calc
          M/elapsedClock D q u ≤ M/(c*M*d u*(v+d u)^2) :=
            div_le_div_of_nonneg_left hM.le hBase (hClock u hu)
          _ = 1/(c*d u*(v+d u)^2) := by field_simp
      refine hE.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      by_cases hn : d u ≤ v
      · have eg : G u = (Real.sqrt (d u))⁻¹ := by
          unfold G inverseHalfNear
          rw [ite_eq_left ⟨hηu,hn⟩,Real.rpow_neg hh.le,Real.sqrt_eq_rpow]
        calc
          _ ≤ (Real.sqrt (d u))⁻¹/v := div_le_div_of_nonneg_left (by positivity) hv (le_add_of_nonneg_right hh.le)
          _ ≤ _ := by rw [eg,div_eq_mul_inv,mul_comm (Real.sqrt (d u))⁻¹]; exact le_add_of_nonneg_right hhf
      · have eh : H u = (d u)^(-(3/2:ℝ)) := by
          unfold H inverseThreeHalvesFar
          rw [ite_eq_left ⟨hηu,(lt_of_not_ge hn).le⟩]
        calc
          _ ≤ (Real.sqrt (d u))⁻¹/d u := div_le_div_of_nonneg_left (by positivity) hh (le_add_of_nonneg_left hv.le)
          _ = H u := by
            rw [eh,Real.sqrt_eq_rpow,← Real.rpow_neg hh.le,div_eq_mul_inv,
              ← Real.rpow_neg_one,← Real.rpow_add hh]
            norm_num
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hv.le) hg)
    · exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) hg) hhf)
  have hI := integral_mono (tailClockIntegrand_integrable D hρ hη q)
    (((hG.const_mul v⁻¹).add hH).const_mul (Real.sqrt c)⁻¹) hF
  rw [integral_const_mul,integral_add' (hG.const_mul v⁻¹) hH,integral_const_mul] at hI
  refine hI.trans ?_
  have hGN := inverseHalfNear_integral_le d hd hη hv hK hMass
  have hHF := inverseThreeHalvesFar_integral_le d hd hη hv hK hMass
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hGN (inv_nonneg.mpr hv.le)) hHF) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul hc.le]
  have hV := Real.sq_sqrt hv.le
  field_simp [hv.ne', (Real.sqrt_pos.mpr hv).ne', (Real.sqrt_pos.mpr hc).ne']
  nlinarith only [congrArg (fun x => K*x) hV]

theorem linearTailMass_of_cdf_increment (D : Trial) {η h₀ Δ K : ℝ} (q : Level)
    (hη : 0 < η) (h₀pos : 0 < h₀) (hΔ : Δ ≤ η) (hK : 0 ≤ K)
    (hCDF : ∀ h ∈ Icc η h₀, cdf D ((q:ℝ)+h) - cdf D q ≤ K*(h+Δ)) :
    LinearTailMass (D.profile.val : Measure Level) (fun u => (u:ℝ)-q) η (max (2*K) (1/h₀)) := by
  intro h hh
  have hhpos := hη.trans_le hh
  by_cases he : h ≤ h₀
  · let a := {u : Level | (u:ℝ) ≤ (q:ℝ)+h}
    let b := {u : Level | (u:ℝ) ≤ (q:ℝ)}
    have hb : MeasurableSet b := measurableSet_le measurable_subtype_coe measurable_const
    have hba : b ⊆ a := fun _ hx => hx.trans (le_add_of_nonneg_right hhpos.le)
    have hs : {u : Level | η≤(u:ℝ)-q ∧ (u:ℝ)-q≤h} ⊆ a\b := by
      intro u hu
      exact ⟨sub_le_iff_le_add'.mp hu.2,not_le.mpr (sub_pos.mp (hη.trans_le hu.1))⟩
    calc
      _ ≤ (D.profile.val : Measure Level).real (a\b) := measureReal_mono hs
      _ = cdf D ((q:ℝ)+h) - cdf D q := measureReal_sdiff hba hb
      _ ≤ K*(h+Δ) := hCDF h ⟨hh,he⟩
      _ ≤ (2*K)*h := by
        have hW : h+Δ ≤ 2*h := by linarith only [hΔ.trans hh]
        exact (mul_le_mul_of_nonneg_left hW hK).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hhpos.le
  · calc
      _ ≤ 1 := measureReal_le_one
      _ = (1/h₀)*h₀ := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_of_not_ge he) h₀pos.le
        ((mul_nonneg (by norm_num) hK).trans (le_max_left _ _))

theorem tailClock_le_of_cdf_increment (D : Trial) (hρ : 0 < D.ρ) {η h₀ Δ K v α : ℝ}
    (q : Level) (hη : 0 < η) (h₀pos : 0 < h₀) (hΔ : Δ ≤ η) (hK : 0 ≤ K)
    (hv : 0 < v) (hα : 0 < α)
    (hInc : ∀ h ∈ Icc η h₀, cdf D ((q:ℝ)+h) - cdf D q ≤ K*(h+Δ))
    (hGrow : ∀ x ∈ Icc (q:ℝ) 1, α*(v+(x-q)) ≤ cdf D x) :
    tailClock D η q ≤ 5*max (2*K) (1/h₀) / Real.sqrt ((α^2/8)*v) := by
  refine tailClock_le_of_linear_mass_clock D hρ hη hv (by positivity)
    ((mul_nonneg (by norm_num) hK).trans (le_max_left _ _)) q
    (linearTailMass_of_cdf_increment D q hη h₀pos hΔ hK hInc) ?_
  intro u hu
  exact elapsedClock_growing_lower D hρ hv hα.le q u ((le_add_of_nonneg_right hη.le).trans hu) hGrow

theorem cdf_growth_of_linear_defect (D : Trial) {C Δ v : ℝ} (q : Level)
    (hC : 0 < C) (hΔ : Δ ≤ v) (hV : v ≤ cdf D q)
    (hDefect : ∀ x ∈ Icc (q:ℝ) 1, x ≤ C*(cdf D x + Δ)) :
    ∀ x ∈ Icc (q:ℝ) 1, (1/(1+2*C))*(v+(x-q)) ≤ cdf D x := by
  intro x hx
  have hv : v ≤ cdf D x := hV.trans (Paper.parisiCDF_monotone _ hx.1)
  have hSum : cdf D x + Δ ≤ cdf D x + cdf D x := add_le_add_right (hΔ.trans hv) _
  have hX : x ≤ 2*C*cdf D x := (hDefect x hx).trans
    ((mul_le_mul_of_nonneg_left hSum hC.le).trans_eq (by ring))
  rw [one_div,mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [hv,hX,q.property.1]

end
end SKSharp.Energy
