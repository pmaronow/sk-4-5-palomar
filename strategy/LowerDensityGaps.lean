module
public import LowerDensityCovariance
public import Core
public import FRSB.BackwardsTime
public import FRSB.CrossingActualForwardMonotonicity

@[expose] public section

open Set FRSB
namespace SKSharp.LowerDensity
noncomputable section

theorem phi_gap {β : ℝ} (hβ : β ≠ 0) (J : Core β) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc J.a J.q,
      let μ := parisiMinimizer β 0
      let f := fun x => actualCrossingPhi β μ (Paper.parisiCDF μ s) (s,x)
      c ≤ f 2 - f 1 := by
  let μ := parisiMinimizer β 0
  let S := Icc J.a J.q ×ˢ Icc (1:ℝ) 2
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have ht (t : ℝ) (ht : t ∈ Icc J.a J.q) : t ∈ Icc (0:ℝ) 1 :=
    ⟨J.start.le.trans ht.1, ht.2.trans J.top.2.le⟩
  have hc : Continuous (backwardC β μ) := by
    convert continuous_parisiSpatialJet_succ β μ 1 using 1
    exact funext fun p => backwardD_eq_spatialJet β μ 2 p.1 p.2
  have hb : Continuous (backwardB β μ) := by
    convert continuous_parisiSpatialJet_succ β μ 0 using 1
    exact funext fun p => backwardD_eq_spatialJet β μ 1 p.1 p.2
  obtain ⟨C,hCp,hC⟩ := hS.exists_forall_le' hc.continuousOn
    (fun p hp => backwardC_pos β hβ μ p.1 p.2 (ht p.1 hp.1))
  obtain ⟨B,hBp,hB⟩ := hS.exists_forall_le' hb.continuousOn
    (fun p hp => backwardB_pos β hβ μ p.1 p.2 (ht p.1 hp.1)
      (zero_lt_one.trans_le hp.2.1))
  let m := equilibrium β J.a
  refine ⟨6*(m*B)*(m*C), by have := J.mass; dsimp [m]; positivity, ?_⟩
  intro s hs
  let f := fun x => actualCrossingPhi β μ (Paper.parisiCDF μ s) (s,x)
  let f' := fun x => 2 * backwardZ β μ (s,x) *
    (2 * backwardQ β μ (Paper.parisiCDF μ s) (s,x) +
      3 * Paper.parisiCDF μ s * backwardC β μ (s,x))
  have hd (x : ℝ) : HasDerivAt f (f' x) x :=
    hasDerivAt_actualCrossingPhi β hβ μ (Paper.parisiCDF μ s) s x (ht s hs)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f f' (show (1:ℝ) < 2 by norm_num)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have hm : m ≤ Paper.parisiCDF μ s := Paper.parisiCDF_monotone μ hs.1
  have hm0 : 0 ≤ m := J.mass.le
  have hC' := hC (s,x) ⟨hs,Ioo_subset_Icc_self hx⟩
  have hB' := hB (s,x) ⟨hs,Ioo_subset_Icc_self hx⟩
  have hmc := mul_le_mul hm hC' hCp.le (hm0.trans hm)
  have hmz : m*B ≤ backwardZ β μ (s,x) :=
    (mul_le_mul hm hB' hBp.le (hm0.trans hm)).trans
      (backwardZ_ge_massB β hβ μ s x (ht s hs) (zero_lt_one.trans hx.1).le)
  have hQ := backwardQ_nonneg β hβ μ s x (ht s hs)
  norm_num at he
  change 6*(m*B)*(m*C) ≤ f 2 - f 1
  rw [← he]
  calc
    6*(m*B)*(m*C) = (2*(m*B))*(3*(m*C)) := by ring
    _ ≤ f' x := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hmz (by norm_num))
      · linarith only [hmc,hQ]
      · positivity
      · exact mul_nonneg (by norm_num) ((mul_nonneg hm0 hBp.le).trans hmz)

private theorem bridgeK_curvature_lower {β : ℝ} (hβ : β ≠ 0) (μ : FRSB.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    (β^2)⁻¹ ≤ bridgeCrossingVxx β μ s hs x + backwardQ β μ (Paper.parisiCDF μ s) (s,x) := by
  have h := inv_anti₀ (mul_pos (sq_pos_of_ne_zero hβ) hs.1)
    (mul_le_of_le_one_right (sq_nonneg β) hs.2)
  unfold bridgeCrossingVxx
  linarith only [h,forwardBridgeCorrection_curvature_nonneg β hβ μ s hs x,
    backwardQ_nonneg β hβ μ s x ⟨hs.1.le,hs.2⟩]

private theorem bridgeN_lower {β : ℝ} (hβ : β ≠ 0) (μ : FRSB.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) {x : ℝ} (hx : 0 < x) :
    x*(β^2)⁻¹ ≤ bridgeCrossingN β μ s hs x := by
  have hd := hasDerivAt_bridgeCrossingN β hβ μ s hs
  obtain ⟨y,_,hy⟩ := exists_hasDerivAt_eq_slope _ _ hx
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  rw [bridgeCrossingN_origin β hβ μ s hs,sub_zero,sub_zero] at hy
  have hv := (bridgeK_curvature_lower hβ μ s hs y).trans_eq hy
  exact (mul_comm x _).le.trans ((le_div_iff₀ hx).mp hv)

theorem bridgeK_gap {β : ℝ} (hβ : β ≠ 0) (μ : FRSB.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    2*((β^2)⁻¹)^2 ≤ bridgeCrossingK β μ s hs 2 - bridgeCrossingK β μ s hs 1 := by
  let K := bridgeCrossingK β μ s hs
  have hd := hasDerivAt_bridgeCrossingK β hβ μ s hs
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope K _ (show (1:ℝ) < 2 by norm_num)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  have hβ' := inv_pos.mpr (sq_pos_of_ne_zero hβ)
  have hx0 := zero_lt_one.trans hx.1
  have hN : (β^2)⁻¹ ≤ bridgeCrossingN β μ s hs x := by
    calc
      _ = 1*(β^2)⁻¹ := (one_mul _).symm
      _ ≤ x*(β^2)⁻¹ := mul_le_mul_of_nonneg_right hx.1.le hβ'.le
      _ ≤ _ := bridgeN_lower hβ μ s hs hx0
  have hV := bridgeK_curvature_lower hβ μ s hs x
  have ht : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hQ := backwardQ_nonneg β hβ μ s x ht
  have hZ : 0 ≤ backwardZ β μ (s,x) :=
    (mul_nonneg (Paper.parisiCDF_nonneg μ s) (backwardB_nonneg β hβ μ s x ht hx0.le)).trans
      (backwardZ_ge_massB β hβ μ s x ht hx0.le)
  have hV' := forwardBridgeCorrection_third_nonpos β hβ μ s hs x hx0.le
  have hmain := mul_le_mul hN hV hβ'.le (hβ'.le.trans hN)
  norm_num at he
  change _ ≤ K 2 - K 1
  rw [← he]
  change bridgeCrossingVxxx β μ s hs x ≤ 0 at hV'
  nlinarith only [hmain, hV', mul_nonneg hZ hQ]

end
end SKSharp.LowerDensity
