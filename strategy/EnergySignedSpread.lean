module
public import EnergySpreadMeasure

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Interval NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 890000
set_option backward.isDefEq.respectTransparency false

theorem signed_cdf_continuousOn {β : ℝ} {J : Core β} {D : Trial}
    {n : ℕ} {l : Fin n → ℝ} {B M L δ R : ℝ} (d : Design D J l B M L δ R)
    {v : Fin n → Bool} (hv : Formula D.profile (J.spreadCDF D.s R) l L δ v) :
    ContinuousOn (cdf D) (Icc (0:ℝ) 1) :=
  ((J.spreadCont d.hot D.s R).add (tapsCont l L δ v)).continuousOn.congr (fun x hx => hv x hx)

theorem signed_rootCDF_eq_floor {β : ℝ} {J : Core β} {D : Trial}
    {n : ℕ} {l : Fin n → ℝ} {B M L δ R : ℝ} (d : Design D J l B M L δ R)
    {v : Fin n → Bool} (hv : Formula D.profile (J.spreadCDF D.s R) l L δ v) :
    cdf D 0 = D.s := by
  have hL : 0 ≤ J.q-R := J.start.le.trans (J.width.le.trans d.top)
  rw [show cdf D 0 = _ from hv 0 ⟨le_rfl,zero_le_one⟩,
    J.spreadBefore d.hot _ d.spread le_rfl hL, d.tiling.off v (fun h => J.start.not_gt h.1),add_zero,
    initial,J.left d.hot ⟨le_rfl,J.top.1⟩,smoothPart,FRSB.momentQuotient_initial_zero,max_eq_left D.floorRange.1.le]

theorem freeReal_restrict_eq (D : Trial) (h0 : cdf D 0 = D.s) :
    let ν := (freeMeasure D).map (Subtype.val : Level → ℝ)
    ν.restrict (Ioc 0 1) = ν := by
  intro ν
  have hz : ν (Iic 0) = 0 := by
    unfold ν
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic]
    change parisiFreeMeasure D.profile.val D.s {x : Level | (x:ℝ) ≤ 0} = 0
    rw [parisiFreeMeasure_cdf _ _ _ (floorBound D) D.profile.property ⟨le_rfl,zero_le_one⟩]
    change ENNReal.ofReal (cdf D 0-D.s) = 0
    rw [h0,sub_self,ENNReal.ofReal_zero]
  have hN : ∀ᵐ p ∂ν, 0 < p := by
    apply ae_iff.mpr
    simp only [not_lt]
    exact hz
  have hT : ∀ᵐ p ∂ν, p ≤ 1 :=
    (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Iic).mpr
      (.of_forall fun p => p.property.2)
  exact Measure.restrict_eq_self_of_ae_mem (hN.and hT)

theorem spreadVolume_restrict_eq {q R : ℝ} (hlo : 0 ≤ q-R) (hq : q ≤ 1) :
    (spreadVolume q R).restrict (Ioc 0 1) = spreadVolume q R := by
  rw [spreadVolume,restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,inter_eq_right.mpr (Ioc_subset_Ioc hlo hq)]

theorem signed_spread_measure_bounds {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D : Trial} {n : ℕ} {l : Fin n → ℝ} {B M L δ R : ℝ}
    (_d : Design D J l B M L δ R) {v : Fin n → Bool},
    Formula D.profile (J.spreadCDF D.s R) l L δ v →
    let μ := (freeMeasure D).map (Subtype.val : Level → ℝ)
    let τ := ENNReal.ofReal J.topMass • spreadVolume J.q R
    τ ≤ μ ∧ μ ≤ ENNReal.ofReal K • volume.restrict (Ioc 0 1)+τ := by
  obtain ⟨k,K,_,_,hK,hsec⟩ := LowerDensity.uniform_secants hβ J
  refine ⟨2*K,by positivity,?_⟩
  intro D n l B M L δ R d v hf
  dsimp only
  let A := fun x : ℝ => max D.s (J.regular x)
  let G := fun x => A x+taps l L δ v x
  have hA : Monotone A := monotone_const.max (J.regularMono d.hot)
  have hCore (x : ℝ) (hx : x ∈ Icc J.a J.c) : A x = equilibrium β x := by
    have hz := J.inside hx
    unfold A Core.regular
    rw [projIcc_of_mem _ ⟨hz.1.le,hx.2.trans J.interior.le⟩,
      ← J.left d.hot ⟨hz.1.le,hx.2.trans_lt J.interior⟩]
    exact J.coreEq d.floor hx
  have hInc (x y : ℝ) (hxy : x ≤ y) :
      4*(A y-A x) ≤ 5*(G y-G x) ∧ 5*(G y-G x) ≤ 6*(A y-A x) :=
    d.tiling.increments (d.tiling.length.trans_le d.height) d.shape d.small v hA hCore x y hxy
  have hG : Monotone G := by
    intro x y hxy
    linarith only [(hInc x y hxy).1,hA hxy]
  have hAupper (x y : ℝ) (hxy : x ≤ y) : A y-A x ≤ K*(y-x) := by
    let p := projIcc 0 J.q J.top.1.le
    have hp : (p x:ℝ) ≤ (p y:ℝ) := monotone_projIcc _ hxy
    have hProj := abs_projIcc_sub_projIcc (c:=y) (d:=x) J.top.1.le
    rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hxy)] at hProj
    have hm := (hsec _ (p x).property _ (p y).property hp).2.trans
      (mul_le_mul_of_nonneg_left hProj hK.le)
    exact (max_sub_max_le_max _ _ _ _).trans
      (max_le (by simpa only [sub_self] using mul_nonneg hK.le (sub_nonneg.mpr hxy)) hm)
  have hGupper (x y : ℝ) (hxy : x ≤ y) : G y-G x ≤ (2*K)*(y-x) := by
    nlinarith only [(hInc x y hxy).2,hAupper x y hxy,mul_nonneg hK.le (sub_nonneg.mpr hxy)]
  have hGcont : Continuous G := by
    have hReg : Continuous J.regular := by
      have h := (FRSB.moments_contDiffOn_on_support_interval β d.hot.ne' _
        (FRSB.isParisiMinimizer_selected β 0) J.q J.top.1 J.top.2.le J.support).2.continuousOn
      exact (continuousOn_iff_continuous_domRestrict.mp h).comp continuous_projIcc
    exact (continuous_const.max hReg).add (tapsCont l L δ v)
  have hCDF (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      cdf D x = G x+J.topMass*stepCDF J.q R x := by
    rw [show cdf D x = _ from hf x hx]
    unfold Core.spreadCDF G A
    rcases le_or_gt x (J.q-R) with h|h
    · rw [stepZero d.spread h,mul_zero,add_zero,add_zero]
    · have hF : D.s ≤ J.regular x := by
        have hJ : J.a ≤ x := (J.width.le.trans d.top).trans h.le
        have hc := hCore J.a ⟨le_rfl,J.width.le⟩
        have hEq : J.regular J.a = equilibrium β J.a := by
          unfold Core.regular
          rw [projIcc_of_mem _ ⟨J.start.le,J.width.le.trans J.interior.le⟩]
          exact (J.left d.hot ⟨J.start.le,J.width.trans J.interior⟩).symm
        exact d.floor.trans (hEq.symm.trans_le (J.regularMono d.hot hJ))
      have hS : 0 ≤ stepCDF J.q R x := (by norm_num [ramp] : (0:ℝ) = ramp 0).trans_le
        (rampMono (le_max_left _ _))
      rw [max_eq_right hF,max_eq_right (hF.trans (le_add_of_nonneg_right (mul_nonneg (J.nonnegative d.hot) hS)))]
      ring
  let g : StieltjesFunction ℝ := ⟨G,hG,fun _ => hGcont.continuousWithinAt⟩
  let s := spreadStieltjes J.q d.spread
  let m : ℝ≥0 := ⟨J.topMass,J.nonnegative d.hot⟩
  let K' : ℝ≥0 := ⟨2*K,by positivity⟩
  let b : StieltjesFunction ℝ :=
    ⟨fun x => (2*K)*x-G x,fun x y h => by linarith only [hGupper x y h],
     fun _ => ((continuous_const.mul continuous_id).sub hGcont).continuousWithinAt⟩
  let μ := (D.profile.val : Measure Level).map Subtype.val
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance
  let ν := (freeMeasure D).map (Subtype.val : Level → ℝ)
  let U := Ioc (0:ℝ) 1
  have he₀ : μ.restrict U = ν := by
    have he : μ.restrict U = ν.restrict U := by
      unfold μ
      rw [← root_add_parisiFreeMeasure _ _ (floorBound D) D.profile.property,
        Measure.map_add _ _ measurable_subtype_coe,Measure.map_smul _ measurable_subtype_coe.aemeasurable,
        Measure.map_dirac zeroOverlap]
      change (ENNReal.ofReal D.s • Measure.dirac (0:ℝ) + ν).restrict U = _
      rw [Measure.restrict_add,Measure.restrict_smul,restrict_dirac' measurableSet_Ioc]
      simp [U]
    exact he.trans (freeReal_restrict_eq D (signed_rootCDF_eq_floor d hf))
  have he₁ : (m:ENNReal) = ENNReal.ofReal J.topMass := ENNReal.ofReal_coe_nnreal.symm
  have he₂ : (K':ENNReal) = ENNReal.ofReal (2*K) := ENNReal.ofReal_coe_nnreal.symm
  have hs : s.measure.restrict U = spreadVolume J.q R := by
    rw [spreadStieltjes_eq_volume J.q d.spread]
    exact spreadVolume_restrict_eq (J.start.le.trans (J.width.le.trans d.top)) J.top.2.le
  have hEq := stieltjes_restrict_Ioc_congr (ProbabilityTheory.cdf μ) (g+m • s) 0 1 (by
    intro x hx
    change ProbabilityTheory.cdf μ x = G x+J.topMass*stepCDF J.q R x
    rw [← FRSB.parisiCDF_eq_realCDF D.profile.val x]
    exact hCDF x hx)
  rw [measure_cdf,StieltjesFunction.measure_add,StieltjesFunction.measure_smul,
    Measure.restrict_add,Measure.restrict_smul,he₀,hs] at hEq
  change ν = g.measure.restrict U+(m:ENNReal) • spreadVolume J.q R at hEq
  rw [he₁] at hEq
  have hBg : g.measure ≤ ENNReal.ofReal (2*K) • volume := by
    have hB : g+b = K' • StieltjesFunction.id := by
      ext x
      change G x+((2*K)*x-G x) = (2*K)*x
      ring
    calc
      _ ≤ g.measure+b.measure := Measure.le_add_right le_rfl
      _ = _ := by
        rw [← StieltjesFunction.measure_add,hB,StieltjesFunction.measure_smul,← Real.volume_eq_stieltjes_id]
        change (K':ENNReal) • volume = _
        rw [he₂]
  change ENNReal.ofReal J.topMass • spreadVolume J.q R ≤ ν ∧
    ν ≤ ENNReal.ofReal (2*K) • volume.restrict U+_
  rw [hEq,← Measure.restrict_smul]
  exact ⟨Measure.le_add_left le_rfl,add_le_add (Measure.restrict_mono_measure hBg U) le_rfl⟩

end
end SKSharp.Energy
