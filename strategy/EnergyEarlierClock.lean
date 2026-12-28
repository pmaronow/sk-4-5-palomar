module
public import EnergyTailClock
public import EnergyTailPowers

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

def levelMidpoint (p : Level) : Level :=
  ⟨(p:ℝ)/2, ⟨by positivity [p.property.1], by linarith only [p.property.2]⟩⟩

def resolvedStart (p z : Level) : Level := max z (levelMidpoint p)

theorem resolvedStart_measurable (p : Level) : Measurable (resolvedStart p) :=
  measurable_id.max measurable_const

theorem continuous_elapsedClock (D : Trial) : Continuous (fun q : Level × Level => elapsedClock D q.1 q.2) := by
  let o : Level := ⟨0,⟨le_rfl,zero_le_one⟩⟩
  have h (q : Level × Level) : elapsedClock D q.1 q.2 = elapsedClock D o q.2-elapsedClock D o q.1 := by
    unfold elapsedClock
    have hm : Monotone (fun r : ℝ => cdf D r^2) := fun x _ hxy =>
      pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hm.intervalIntegrable (a:=(o:ℝ)) (b:=(q.1:ℝ)))
      (hm.intervalIntegrable (a:=(q.1:ℝ)) (b:=(q.2:ℝ)))
    rw [← he]
    ring
  simp_rw [h]
  exact ((continuous_elapsedClock_right D o).comp continuous_snd).sub
    ((continuous_elapsedClock_right D o).comp continuous_fst)

theorem resolvedStart_lt {z p u : Level} (hz : z < p) (hpu : p ≤ u) : resolvedStart p z < u := by
  have hp : 0 < (p:ℝ) := (z.property.1).trans_lt hz
  have hm : levelMidpoint p < p := half_lt_self hp
  exact (max_lt hz hm).trans_le hpu

theorem elapsedClock_resolvedStart_lower (D : Trial) (hρ : 0 < D.ρ) {z p u : Level}
    (hz : z ≤ p) (hpu : p ≤ u) {v : ℝ} (hv : 0 ≤ v) (hCDF : v ≤ cdf D ((p:ℝ)/2)) :
    clockMass D.N D.β D.ρ*v^2*(((p:ℝ)-z)/2) ≤ elapsedClock D (resolvedStart p z) u := by
  have hb : (resolvedStart p z:ℝ) ≤ ((p:ℝ)+(z:ℝ))/2 := by
    change max (z:ℝ) ((p:ℝ)/2) ≤ ((p:ℝ)+(z:ℝ))/2
    exact max_le (by linarith only [show (z:ℝ) ≤ (p:ℝ) from hz]) (by linarith only [z.property.1])
  have hd : ((p:ℝ)-z)/2 ≤ (u:ℝ)-(resolvedStart p z:ℝ) := by
    linarith only [hb, show (p:ℝ) ≤ (u:ℝ) from hpu]
  have hdp : 0 ≤ ((p:ℝ)-z)/2 := by
    linarith only [show (z:ℝ) ≤ (p:ℝ) from hz]
  have hs : resolvedStart p z ≤ u := by
    change (resolvedStart p z:ℝ) ≤ (u:ℝ)
    exact sub_nonneg.mp (hdp.trans hd)
  have hA : (p:ℝ)/2 ≤ (resolvedStart p z:ℝ) := le_max_right _ _
  have hCDF' := hCDF.trans (Paper.parisiCDF_monotone D.profile.val hA)
  exact (mul_le_mul_of_nonneg_left hd (mul_nonneg (clockMass_pos D hρ).le (sq_nonneg _))).trans
    (elapsedClock_lower D hρ hv _ _ hs hCDF')

def earlierShell (p : Level) (η w : ℝ) : Set Level := {z | η ≤ (p:ℝ)-z ∧ (p:ℝ)-z ≤ w}

theorem measurableSet_earlierShell (p : Level) (η w : ℝ) : MeasurableSet (earlierShell p η w) :=
  (measurableSet_le measurable_const (measurable_const.sub measurable_subtype_coe)).inter
    (measurableSet_le (measurable_const.sub measurable_subtype_coe) measurable_const)

theorem earlierShell_restrict_mass (ν : Measure Level) [IsFiniteMeasure ν] (p : Level)
    {η w K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K) (hMass : ∀ h ∈ Icc η w, ν.real (earlierShell p η h) ≤ K*h) :
    LinearTailMass (ν.restrict (earlierShell p η w)) (fun z : Level => (p:ℝ)-z) η K := by
  intro h hh
  change (ν.restrict (earlierShell p η w)).real (earlierShell p η h) ≤ K*h
  rw [measureReal_restrict_apply (measurableSet_earlierShell p η h)]
  by_cases hhw : h ≤ w
  · have hS : earlierShell p η h ⊆ earlierShell p η w := fun z hz => ⟨hz.1,hz.2.trans hhw⟩
    rw [inter_eq_left.mpr hS]
    exact hMass h ⟨hh,hhw⟩
  · have hwh : w ≤ h := le_of_not_ge hhw
    by_cases he : η ≤ w
    · have hS : earlierShell p η w ⊆ earlierShell p η h := fun z hz => ⟨hz.1,hz.2.trans hwh⟩
      rw [inter_eq_right.mpr hS]
      exact (hMass w ⟨he,le_rfl⟩).trans (mul_le_mul_of_nonneg_left hwh hK)
    · have hEmpty : earlierShell p η w = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => he (hz.1.trans hz.2)
      rw [hEmpty,inter_empty,measureReal_empty]
      exact mul_nonneg hK (hη.trans hh)

theorem earlierShell_clock_bound (D : Trial) (hρ : 0 < D.ρ)
    (ν : Measure Level) [IsFiniteMeasure ν] (p : Level) (u : Level → Level) (hu : Measurable u)
    {η w K v B C₀ G₀ : ℝ} (hη : 0 < η) (hw : 0 < w) (hK : 0 ≤ K)
    (hv : 0 < v) (hCDF : v ≤ cdf D ((p:ℝ)/2)) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) (hG₀ : 0 ≤ G₀)
    (hMass : ∀ h ∈ Icc η w, ν.real (earlierShell p η h) ≤ K*h)
    (hpu : ∀ z ∈ earlierShell p η w, p ≤ u z)
    (C G : Level → ℝ) (hC : Measurable C) (hG : Measurable G)
    (hCG : ∀ z ∈ earlierShell p η w, |C z| ≤ C₀ ∧ 0 ≤ G z ∧ G z ≤ G₀) :
    let F := fun z => |C z| * Real.sqrt (B*(2160/elapsedClock D (resolvedStart p z) (u z))*G z)
    IntegrableOn F (earlierShell p η w) ν ∧
      (∫ z in earlierShell p η w, F z ∂ν) ≤
        C₀ * Real.sqrt (4320*B*G₀/(clockMass D.N D.β D.ρ*v^2)) * (2*K*Real.sqrt w) := by
  let d := fun z : Level => (p:ℝ)-z
  let μ := ν.restrict (earlierShell p η w)
  let M := clockMass D.N D.β D.ρ
  let R := C₀*Real.sqrt (4320*B*G₀/(M*v^2))
  let F := fun z => |C z| * Real.sqrt (B*(2160/elapsedClock D (resolvedStart p z) (u z))*G z)
  change Integrable F μ ∧ (∫ z, F z ∂μ) ≤ R*(2*K*Real.sqrt w)
  have hM : 0 < M := clockMass_pos D hρ
  have hd : Measurable d := measurable_const.sub measurable_subtype_coe
  have hR : 0 ≤ R := mul_nonneg hC₀ (Real.sqrt_nonneg _)
  have hF : Measurable F := hC.abs.mul <| ((measurable_const.mul <| measurable_const.div <|
    (continuous_elapsedClock D).measurable.comp ((resolvedStart_measurable p).prodMk hu)).mul hG).sqrt
  have hFine : ∀ᵐ z ∂μ, ‖F z‖ ≤ R*inverseHalfNear d η w z := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_earlierShell p η w)] with z hz
    have hD : 0 < d z := hη.trans_le hz.1
    have hzp : z ≤ p := by
      change (z:ℝ) ≤ (p:ℝ)
      exact sub_nonneg.mp hD.le
    have hE : M*v^2*(d z/2) ≤ elapsedClock D (resolvedStart p z) (u z) :=
      elapsedClock_resolvedStart_lower D hρ hzp (hpu z hz) hv.le hCDF
    have hDen : 0 < M*v^2*(d z/2) := by positivity
    have hEpos := hDen.trans_le hE
    obtain ⟨hCZ,hGZ,hGZ'⟩ := hCG z hz
    have hL : B*(2160/elapsedClock D (resolvedStart p z) (u z))*G z ≤
        (4320*B*G₀/(M*v^2))/d z := calc
      _ ≤ B*(2160/(M*v^2*(d z/2)))*G z := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by norm_num) hDen hE) hB) hGZ
      _ ≤ B*(2160/(M*v^2*(d z/2)))*G₀ :=
        mul_le_mul_of_nonneg_left hGZ' (mul_nonneg hB (div_nonneg (by norm_num) hDen.le))
      _ = _ := by field_simp [hM.ne',hv.ne',hD.ne']; ring
    have hL' := Real.sqrt_le_sqrt hL
    rw [Real.sqrt_div (show 0 ≤ 4320*B*G₀/(M*v^2) by positivity)] at hL'
    have hSinv : (d z)^(-(1/2:ℝ)) = (Real.sqrt (d z))⁻¹ := by
      rw [Real.rpow_neg hD.le, Real.sqrt_eq_rpow]
    change ‖F z‖ ≤ R * (if η ≤ d z ∧ d z ≤ w then _ else _)
    rw [ite_eq_left (show η ≤ d z ∧ d z ≤ w from hz),hSinv,Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))]
    unfold R
    rw [div_eq_mul_inv] at hL'
    exact (mul_le_mul hCZ hL' (Real.sqrt_nonneg _) hC₀).trans_eq (by ring)
  have hI := inverseHalfNear_integrable (μ:=μ) d hd (v:=w) hη
  have hIR := hI.const_mul R
  refine ⟨hIR.mono' hF.aestronglyMeasurable hFine,?_⟩
  have hb : (∫ z, F z ∂μ) ≤ ∫ z, R*inverseHalfNear d η w z ∂μ := by
    apply integral_mono_of_nonneg (.of_forall fun z => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hIR
    exact hFine.mono fun z hz => (le_abs_self (F z)).trans hz
  rw [integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (inverseHalfNear_integral_le d hd hη hw hK (earlierShell_restrict_mass ν p hη.le hK hMass)) hR)

theorem earlierWindow_mass_of_intervals (ν : Measure Level) [IsFiniteMeasure ν] (p : Level)
    {η Δ K h : ℝ} (hη : 0 ≤ η) (hΔ : Δ ≤ h) (hHp : 0 < h) (hK : 0 ≤ K)
    (hIoc : ∀ q : Level, q ≤ p → ν.real (Ioc q p) ≤ K*(((p:ℝ)-(q:ℝ))+Δ))
    (hIic : ν.real (Iic p) ≤ K*((p:ℝ)+Δ)) :
    ν.real (earlierShell p η h) ≤ (3*K)*h := by
  by_cases hCut : 2*h ≤ (p:ℝ)
  · let q : Level := ⟨(p:ℝ)-2*h,⟨sub_nonneg.mpr hCut,by linarith only [p.property.2,hHp]⟩⟩
    have hQ : q ≤ p := by change (p:ℝ)-2*h ≤ (p:ℝ); linarith only [hHp]
    have hS : earlierShell p η h ⊆ Ioc q p := by
      intro z hz
      change (p:ℝ)-2*h < (z:ℝ) ∧ (z:ℝ) ≤ (p:ℝ)
      exact ⟨by linarith only [hHp,hz.2],by linarith only [hη,hz.1]⟩
    calc
      _ ≤ ν.real (Ioc q p) := measureReal_mono hS
      _ ≤ K*(((p:ℝ)-(q:ℝ))+Δ) := hIoc q hQ
      _ ≤ (3*K)*h := by
        apply (mul_le_mul_of_nonneg_left _ hK).trans_eq (by ring : K*(3*h) = (3*K)*h)
        change (p:ℝ)-((p:ℝ)-2*h)+Δ ≤ 3*h
        linarith only [hΔ]
  · have hS : earlierShell p η h ⊆ Iic p := by
      intro z hz
      change (z:ℝ) ≤ (p:ℝ)
      linarith only [hη,hz.1]
    calc
      _ ≤ ν.real (Iic p) := measureReal_mono hS
      _ ≤ K*((p:ℝ)+Δ) := hIic
      _ ≤ (3*K)*h := (mul_le_mul_of_nonneg_left
        (show (p:ℝ)+Δ ≤ 3*h from by linarith only [hΔ,lt_of_not_ge hCut]) hK).trans_eq (by ring)

theorem earlierShell_mass_of_intervals (ν : Measure Level) [IsFiniteMeasure ν] (p : Level)
    {η Δ K : ℝ} (hη : 0 < η) (hΔ : Δ ≤ η) (hK : 0 ≤ K)
    (hIoc : ∀ q : Level, q ≤ p → ν.real (Ioc q p) ≤ K*(((p:ℝ)-(q:ℝ))+Δ))
    (hIic : ν.real (Iic p) ≤ K*((p:ℝ)+Δ)) :
    ∀ h : ℝ, η ≤ h → ν.real (earlierShell p η h) ≤ (3*K)*h :=
  fun _ hh => earlierWindow_mass_of_intervals ν p hη.le (hΔ.trans hh) (hη.trans_le hh) hK hIoc hIic

end
end SKSharp.Energy
