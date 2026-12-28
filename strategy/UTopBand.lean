module
public import UEarlyRangeVariance
public import UTopPowers
import all LowBands
import all UFarActual
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativeFollowup
open scoped ENNReal Classical

namespace SKSharp.UpperFlank
noncomputable section

open private farClockMass from UFarActual
open private bandBorel from LowBands
open SKSharp.BudgetScale

theorem free_submeasure_mass_le_one {D : Trial} {η : Measure Level} (hη : η ≤ freeMeasure D) :
    η.real univ ≤ 1 := by
  have h := hη univ
  rw [freeMeasure,parisiFreeMeasure_univ] at h
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (show 0 ≤ 1-D.s by linarith only [D.floorRange.2])]
  linarith only [D.floorRange.1]

theorem free_exterior_mass_le (D : Trial) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1)
    {η : Measure Level} (hη : η ≤ (freeMeasure D).restrict {q : Level | z < (q:ℝ)}) :
    η.real univ ≤ 1-cdf D z := by
  let q : Level := ⟨z,hz⟩
  let ν := (D.profile.val : Measure Level)
  have hFree : freeMeasure D ≤ ν := by
    unfold ν
    rw [← root_add_parisiFreeMeasure D.profile.val D.s
      ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ D.profile.property]
    exact Measure.le_add_left le_rfl
  have hSet : {p : Level | z < (p:ℝ)} = (Iic q)ᶜ := by
    ext p
    exact ⟨fun h => not_le_of_gt h,fun h => lt_of_not_ge h⟩
  have hDom := (hη.trans (Measure.restrict_mono le_rfl hFree)) univ
  rw [Measure.restrict_apply_univ,hSet] at hDom
  refine (ENNReal.toReal_mono (measure_ne_top ν _) hDom).trans_eq ?_
  change ν.real (Iic q)ᶜ = 1-cdf D z
  rw [measureReal_compl measurableSet_Iic,probReal_univ]
  rfl

theorem early_band_noise_price {β C : ℝ} (hβ : 1 ≤ β) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ D : Trial, D.N = n → D.β = β → D.s = scheduledFloor n β →
      hardStart n ≤ D.ρ →
      ∀ i : ℕ, D.ρ*(C^2*logSize n^C/(clockMass D.N D.β D.ρ*bandValue D.s i)) ≤
        pressureBudget n*(D.ρ/hardStart n)^(-(1/250:ℝ)) := by
  have hκ : 0 < 1/(C^2+1) := by positivity
  obtain ⟨N,hN⟩ := native.decay C (1/100) (1/(C^2+1)) hC.le (by norm_num) hκ
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  intro D hDN hDB hs hρ i
  subst n
  let v := bandValue D.s i
  let M := clockMass D.N D.β D.ρ
  let P := pressureBudget D.N
  let A := D.ρ/hardStart D.N
  have hN₀ : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN₁ : 1 ≤ (D.N:ℝ) := by exact_mod_cast D.positiveSize
  have hA := centerScales D hρ
  have hAp := zero_lt_one.trans_le hA.1
  have hρp := (sq_pos_of_pos (radius_pos D.positiveSize)).trans_le hρ
  have hM : 0 < M := mul_pos hN₀ (mul_pos (sq_pos_of_pos D.positiveBeta) hρp)
  have hv : 0 < v := Geometry.bandValue_pos D i
  have hN' := (hN D.N (by omega)).2
  have hLog : C^2*logSize D.N^C ≤ (D.N:ℝ)^(1/100:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hN' (sq_nonneg C)
    have hB : C^2*(1/(C^2+1)) ≤ 1 := by
      rw [mul_one_div]
      exact (div_le_one₀ (by positivity)).2 (le_add_of_nonneg_right zero_le_one)
    have hE : C^2*logSize D.N^C*(D.N:ℝ)^(-(1/100:ℝ)) ≤ 1 := by
      rw [mul_assoc]
      exact h.trans hB
    exact (le_of_mul_le_mul_right (hE.trans_eq (by rw [← Real.rpow_add hN₀]; norm_num))
      (Real.rpow_pos_of_pos hN₀ (-(1/100:ℝ))))
  have hFloor : scheduledFloor D.N D.β ≤ v := by rw [hDB,← hs]; exact long_clock_band_floor D i
  have hNoise := long_clock_floor_price D.positiveSize (hDB.symm ▸ hβ) hρp hN₀ le_rfl hFloor
  have hP : 0 ≤ P := pow_nonneg (radius_pos D.positiveSize).le _
  calc
    _ = (C^2*logSize D.N^C)*(D.ρ/(M*v)) := by ring
    _ ≤ (D.N:ℝ)^(1/100:ℝ)*(P*(D.N:ℝ)^(-(1/25:ℝ))) :=
      mul_le_mul hLog hNoise (div_nonneg hρp.le (mul_nonneg hM.le hv.le)) (Real.rpow_nonneg hN₀.le _)
    _ = P*(D.N:ℝ)^(-(3/100:ℝ)) := by
      have he : (D.N:ℝ)^(1/100:ℝ)*(D.N:ℝ)^(-(1/25:ℝ)) = (D.N:ℝ)^(-(3/100:ℝ)) := by
        rw [← Real.rpow_add hN₀,show (1/100:ℝ)+ -(1/25) = -(3/100) by norm_num]
      linear_combination P*he
    _ ≤ P*(D.N:ℝ)^(-(1/250:ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)) hP
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hAp hA.2.1 (by norm_num)) hP

set_option maxHeartbeats 2600000 in
theorem early_top_band_price {β : ℝ} (hβ : 1 < β) :
    ∃ top C Cw Q A₀ Ctop : ℝ, top ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ C ∧ 1 ≤ Cw ∧ 1 ≤ Q ∧
      1 ≤ A₀ ∧ 0 < Ctop ∧
      ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let Δ := Cw*pressureWidth D
      CDFControls D top C Δ ∧ Δ ≤ Q*(root n)^40 ∧
      (A₀ ≤ A → A ≤ (radius n)^(-(7/20:ℝ)) →
        ∀ i : ℕ, D.ρ*integratedVariance D (topBandLaw D i top A) ≤
          Ctop*(pressureBudget n*A^(-(1/250:ℝ)))) := by
  obtain ⟨top,C,Cw,Q,E,hTop,hC,hCw,hQ,hE,hRef,getControl⟩ := trial_controls_with_reference_top hβ
  obtain ⟨K,hK,getVar⟩ := early_restricted_variance_price (zero_lt_one.trans hβ)
  let δtop := min (top/2) ((1-top)/2)
  have hδtop : 0 < δtop := lt_min (by linarith only [hTop.1]) (by linarith only [hTop.2])
  have hAtop := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<13/25)).eventually_lt_const hδtop
  obtain ⟨A₁,hA₁⟩ := eventually_atTop.mp hAtop
  let A₀ := max 1 A₁
  let d := top/(8*C)
  let Cn := (8/d)^(2/3:ℝ)
  let Cf := (1/d)^(2/3:ℝ)*(Real.sqrt (8*E))^(1/3:ℝ)
  let Ctop := 2+K*(Cn+Cf)
  have hCp := zero_lt_one.trans_le hC
  have hd : 0 < d := by unfold d; positivity [hTop.1]
  have hCn : 0 ≤ Cn := by unfold Cn; positivity
  have hCf : 0 ≤ Cf := by unfold Cf; positivity
  have hCtop : 0 < Ctop := by unfold Ctop; positivity
  refine ⟨top,C,Cw,Q,A₀,Ctop,hTop,hC,hCw,hQ,le_max_left _ _,hCtop,?_⟩
  filter_upwards [getControl,early_band_noise_price hβ.le hK,
    root_small_multiple (A:=4*C*Q/top) (p:=40) (by decide),eventually_ge_atTop 2] with n hCtrl hNoise hΔtop hn
  intro ρ hρ hHalf O hO hOrd μ hPen D A Δ
  obtain ⟨hCDF,hWidth,hEnergy⟩ := hCtrl ρ hρ hHalf O hO hOrd μ hPen
  refine ⟨hCDF,hWidth,?_⟩
  intro hALo hAHi i
  let l := A^(-(13/25:ℝ))
  let r := radius n
  let P := pressureBudget n
  let M := clockMass D.N D.β D.ρ
  let v := bandValue D.s i
  let B := cdfBand D i
  let U := B ∩ {q : Level | top < (q:ℝ)+l}
  let U₁ := B ∩ ((Subtype.val : Level → ℝ) ⁻¹' Icc (top-l) (top+l))
  let U₂ := B ∩ {q : Level | top+l < (q:ℝ)}
  let η := (freeMeasure D).restrict U
  let η₁ := (freeMeasure D).restrict U₁
  let η₂ := (freeMeasure D).restrict U₂
  let P' := P*A^(-(1/250:ℝ))
  have hA : 1 ≤ A := (le_max_left _ _).trans hALo
  have hAp := zero_lt_one.trans_le hA
  have hl : 0 < l := Real.rpow_pos_of_pos hAp _
  have hL : l ≤ min (top/2) ((1-top)/2) := (hA₁ A ((le_max_right _ _).trans hALo)).le
  have hLp : top+l ∈ Icc (0:ℝ) 1 := ⟨by positivity [hTop.1],by linarith only [min_le_right (top/2) ((1-top)/2),hL,hTop.2]⟩
  have hDN : D.N = n := hO.1
  have hDB : D.β = β := hO.2.1
  have hDR : D.ρ = ρ := hO.2.2.1
  have hDS : D.s = scheduledFloor n β := hO.2.2.2
  have hD : MomentTrial D := ⟨hDN.symm ▸ hn,hDB.symm ▸ hβ,hPen.1,(native.slope.1 D (trialCenter O) hPen).2⟩
  have hr := radius_pos (show 0 < n by omega)
  have hr₁ := radius_le (show 0 < n by omega)
  have hR : D.ρ = r^2*A := by rw [hDR]; exact (mul_div_cancel₀ _ (sq_pos_of_pos hr).ne').symm
  have hM : r^(-(3:ℝ))*A ≤ M := by
    have hb := farClockMass D.positiveSize hD.2.1 hD.2.2.1
    unfold M r A
    rw [hDN,hDR] at hb ⊢
    exact hb
  have hP : 0 ≤ P := pow_nonneg hr.le 4
  have hP' : 0 ≤ P' := mul_nonneg hP (Real.rpow_nonneg hAp.le _)
  have hCpad : Δ ≤ top/(4*C) := by
    refine hWidth.trans ?_
    apply (le_div_iff₀ (show 0 < 4*C by positivity)).2
    calc
      _ = ((4*C*Q/top)*(root n)^40)*top := by field_simp [hTop.1.ne']
      _ ≤ top := (mul_le_mul_of_nonneg_right hΔtop hTop.1.le).trans_eq (one_mul _)
  change D.ρ*integratedVariance D η ≤ Ctop*P'
  by_cases hEmpty : U.Nonempty
  swap
  · have he : η = 0 := by unfold η; rw [Set.not_nonempty_iff_eq_empty.mp hEmpty,Measure.restrict_empty]
    rw [he,integratedVariance,integral_zero_measure,mul_zero]
    exact mul_nonneg hCtop.le hP'
  obtain ⟨q,hq⟩ := hEmpty
  have hvd : d ≤ v := by
    have hqL : top < (q:ℝ)+l := hq.2
    have hqCDF : cdf D q ≤ 2*v := by
      rcases hq.1.2.2 with h | ⟨h,he⟩
      · exact h.le
      · rw [he]; exact h.le
    have hGrow : (q:ℝ) ≤ C*(cdf D q+Δ) := hCDF.growth q q.property
    have hqGrowth := hGrow.trans (mul_le_mul_of_nonneg_left (add_le_add_left hqCDF Δ) hCp.le)
    have hMul := mul_le_mul_of_nonneg_left hCpad hCp.le
    have hPad : C*Δ ≤ top/4 := hMul.trans_eq (by field_simp)
    unfold d
    apply (div_le_iff₀ (by positivity : 0 < 8*C)).2
    nlinarith only [hqGrowth,hPad,hqL,min_le_left (top/2) ((1-top)/2),hL]
  have hB₁ : η₁ ≤ (freeMeasure D).restrict B := Measure.restrict_mono inter_subset_left le_rfl
  have hB₂ : η₂ ≤ (freeMeasure D).restrict B := Measure.restrict_mono inter_subset_left le_rfl
  have hU₁ : MeasurableSet U₁ := (bandBorel D i).inter (measurable_subtype_coe measurableSet_Icc)
  have hU₂ : MeasurableSet U₂ := (bandBorel D i).inter (measurableSet_lt measurable_const measurable_subtype_coe)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  let : IsFiniteMeasure η₁ := by unfold η₁; infer_instance
  let : IsFiniteMeasure η₂ := by unfold η₂; infer_instance
  have hDom : η ≤ η₁+η₂ := by
    have hSub : U ⊆ U₁∪U₂ := by
      intro q hq
      have hqL : top < (q:ℝ)+l := hq.2
      rcases le_or_gt (q:ℝ) (top+l) with h | h
      · exact Or.inl ⟨hq.1,⟨by linarith only [hqL],h⟩⟩
      · exact Or.inr ⟨hq.1,h⟩
    exact (Measure.restrict_mono hSub le_rfl).trans (Measure.restrict_union_le _ _)
  have hNearLen (hne : η₁ ≠ 0) : restrictedMeanDiameter D η₁ ≤ 8*l :=
    (restrictedMeanDiameter_on_level_interval D hD Measure.restrict_le_self hne
      ((ae_restrict_mem hU₁).mono fun _ h => h.2)).trans_eq (by ring)
  have hMassFar : η₂.real univ ≤ Real.sqrt (8*E)*r^(7/10:ℝ) := by
    have hTail := scalarCDF_top_tail β D.profile.val hTop.1.le hl hLp.2 hRef
    have hDomFar : η₂ ≤ (freeMeasure D).restrict {q : Level | top+l < (q:ℝ)} :=
      Measure.restrict_mono inter_subset_right le_rfl
    have hε := (free_exterior_mass_le D hLp hDomFar).trans hTail
    have hEng : scalarReferencePrimitiveEnergy β D.profile.val ≤ E*r^2 := by
      change _ ≤ E*(radius n)^2
      rw [← root_pow n,← pow_mul]
      simpa only [← pow_mul,show (40:ℕ)*5=100*2 by decide] using hEnergy
    have hE' := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hEng (half_pos hl).le)) (half_pos hl).le
    exact top_primitive_tail_power hr hr₁ hA hAHi hE.le measureReal_nonneg (hε.trans hE')
  have hS₁ := top_interval_shape_power hr hA hM hd hvd
    ⟨measureReal_nonneg,free_submeasure_mass_le_one (show η₁ ≤ freeMeasure D from Measure.restrict_le_self)⟩
  have hS₂ := top_exterior_shape_power hr hA hAHi hM hd hvd (Real.sqrt_nonneg (8*E))
    ⟨measureReal_nonneg,hMassFar⟩
  have hNear := getVar D hDB hD i η₁ hB₁ (8*l) (by positivity) hNearLen
  have hFar := getVar D hDB hD i η₂ hB₂ 1 zero_le_one (restrictedMeanDiameter_le_one D)
  have hR₀ := hD.2.2.1
  have hI := (physicalTraceDecompositionV3 D hR₀).varianceIntegrable
  have hV := integral_mono_measure hDom (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (hI.restrict.add_measure hI.restrict)
  change integratedVariance D η ≤ ∫ q, varianceIntegrand D q ∂(η₁+η₂) at hV
  rw [integral_add_measure hI.restrict hI.restrict] at hV
  have hρD : hardStart n ≤ D.ρ := hDR.symm ▸ hρ
  have hNoise' := hNoise D hDN hDB hDS hρD i
  have h1 : D.ρ*((8*l/(M*v))^(2/3:ℝ)*(η₁.real univ)^(1/3:ℝ)) ≤ Cn*P' := by
    rw [hR]
    exact hS₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP) hCn)
  have h2 : D.ρ*((1/(M*v))^(2/3:ℝ)*(η₂.real univ)^(1/3:ℝ)) ≤ Cf*P' := by
    rw [hR]
    exact hS₂.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) hP) hCf)
  have hN₁ := mul_le_mul_of_nonneg_left hNear hR₀.le
  have hN₂ := mul_le_mul_of_nonneg_left hFar hR₀.le
  have h3 : D.ρ*(K^2*logSize n^K/(M*v)) ≤ P' := by
    change D.ρ*(K^2*logSize n^K/(M*v)) ≤ P*(D.ρ/hardStart n)^(-(1/250:ℝ)) at hNoise'
    rw [hDR] at hNoise' ⊢
    exact hNoise'
  have hVρ := mul_le_mul_of_nonneg_left hV hR₀.le
  change D.ρ*integratedVariance D η ≤ D.ρ*(integratedVariance D η₁+integratedVariance D η₂) at hVρ
  change D.ρ*integratedVariance D η₁ ≤ D.ρ*(K*(K*logSize D.N^K/(M*v)+(8*l/(M*v))^(2/3:ℝ)*(η₁.real univ)^(1/3:ℝ))) at hN₁
  change D.ρ*integratedVariance D η₂ ≤ D.ρ*(K*(K*logSize D.N^K/(M*v)+(1/(M*v))^(2/3:ℝ)*(η₂.real univ)^(1/3:ℝ))) at hN₂
  rw [hDN] at hN₁ hN₂
  unfold Ctop
  linear_combination (norm := ring_nf) hVρ+hN₁+hN₂+2*h3+K*h1+K*h2; norm_num

end
end SKSharp.UpperFlank
