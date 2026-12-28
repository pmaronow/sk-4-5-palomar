module
public import KImage
public import KCurvatureStability
public import HighOverlap

@[expose] public section

open MeasureTheory Set Filter SKUpper HexagonPaper QuantitativeFollowup
open scoped Topology

namespace SKSharp
noncomputable section

open Scalar FRSB

theorem scalarSpeed_error_le (D : Trial) :
    |scalarSpeed D-D.β^2| ≤ D.β^2/(D.N:ℝ) := by
  have hN : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have ho : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have ht : oldTime D ≤ 1 := oldTimeBound D
  have he : scalarSpeed D-D.β^2 = -(D.β^2*oldTime D/(D.N:ℝ)) := by
    unfold scalarSpeed fieldSpeed incidentVariance oldTime
    field_simp
    ring
  rw [he,abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) ho) hN.le)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) ht) hN.le

theorem radius_five (n : ℕ) : radius n ^ 5 = (n:ℝ)⁻¹ := by
  unfold radius
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num [Real.rpow_neg_one]

def scalarParameterDistance (β : ℝ) (D : Trial) : ℝ :=
  Paper.parisiCDFDistance (imageProfile D) (parisiMinimizer β 0)+|scalarSpeed D-β^2|

private theorem pulse_at_scales_le {r b : ℝ} (hr : 0 ≤ r) (hb : 1 ≤ b) :
    (1/b^11)*(r*b^4) ≤ r/b^3 := by
  have hb0 := zero_lt_one.trans_le hb
  calc
    _ = (r/b^3)*(1/b^4) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (div_nonneg hr (pow_nonneg hb0.le 3))
      ((div_le_one (pow_pos hb0 4)).mpr (one_le_pow₀ hb))

theorem Design.image_parameter_at_scales {β B M A b : ℝ} {J : Core β} {n : ℕ}
    (hβ : 1 < β) (hn : 0 < n) (hb : 1 ≤ b) (hA : 0 ≤ A)
    (hsize : radius n ^ 4*b^3 ≤ 1) {D : Trial} (hN : D.N = n)
    (hs : D.s=(radius n^4/b^10)/β) (hρ : 0 < D.ρ)
    (d : Design D J (tileLeft J (radius n*b^4)) B M (radius n*b^4) (1/b^11) (radius n/b^3))
    (v : Fin (countTiles J (radius n*b^4)) → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s (radius n/b^3)) (tileLeft J (radius n*b^4))
      (radius n*b^4) (1/b^11) v)
    (hdef : defect D ≤ A*(radius n/b^3)^2) :
    scalarParameterDistance β D ≤ (Real.sqrt A+2+M+β^2)*(radius n/b^3) := by
  let r := radius n
  let R := r/b^3
  have hr : 0 < r := radius_pos hn
  have hr1 : r ≤ 1 := radius_le hn
  have hb0 := zero_lt_one.trans_le hb
  have hβ0 := zero_lt_one.trans hβ
  have hR : 0 < R := div_pos hr (pow_pos hb0 3)
  have hclip : D.s ≤ R := calc
    _ = R*(r^3/(b^7*β)) := by
      rw [hs]
      change (r^4/b^10)/β = (r/b^3)*(r^3/(b^7*β))
      field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_right hR.le
      have hb1 : 1 ≤ b^7 := one_le_pow₀ hb
      exact (div_le_one (by positivity)).mpr ((pow_le_one₀ hr.le hr1).trans
        (one_le_mul_of_one_le_of_one_le hb1 hβ.le))
  have hpulse : (1/b^11)*(r*b^4) ≤ R := pulse_at_scales_le hr.le hb
  have hspeed : |scalarSpeed D-β^2| ≤ β^2*R := by
    have h := scalarSpeed_error_le D
    rw [d.beta,hN,div_eq_mul_inv,←radius_five] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg β))
    apply (le_div_iff₀ (pow_pos hb0 3)).mpr
    change r^5*b^3 ≤ r
    rw [show r^5*b^3=r*(r^4*b^3) by ring]
    exact mul_le_of_le_one_right hr.le hsize
  have hroot : Real.sqrt (defect D) ≤ Real.sqrt A*R := by
    refine (Real.sqrt_le_sqrt hdef).trans_eq ?_
    change Real.sqrt (A*R^2) = _
    rw [Real.sqrt_mul hA,Real.sqrt_sq hR.le]
  have hmeasure := d.imageCDFDistance (by positivity : 0 ≤ 1/b^11) hρ v hf
  have hM := d.shape.pos
  unfold scalarParameterDistance
  change Paper.parisiCDFDistance (imageProfile D) (parisiMinimizer β 0)+|scalarSpeed D-β^2| ≤
    (Real.sqrt A+2+M+β^2)*R
  change Paper.parisiCDFDistance (imageProfile D) (parisiMinimizer β 0) ≤
    Real.sqrt (defect D)+(D.s+R+M*(1/b^11)*(r*b^4)) at hmeasure
  linarith only [hmeasure,hroot,hclip,hspeed,mul_le_mul_of_nonneg_left hpulse hM.le]

theorem Design.support_le_top {β B M L δ R : ℝ} {J : Core β} {m : ℕ} {l : Fin m → ℝ}
    {D : Trial} (d : Design D J l B M L δ R) (v : Fin m → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) l L δ v)
    (z : Level) (hz : z ∈ freeSupport D) : (z:ℝ) ≤ J.q := by
  have hμ : freeMeasure D ≤ (D.profile.val : Measure Level) := by
    rw [← root_add_parisiFreeMeasure _ _ (floorBound D) D.profile.property]
    exact Measure.le_add_left le_rfl
  let S := {w : Level | (w:ℝ) ≤ J.q}
  have hS : IsClosed S := isClosed_le continuous_subtype_val continuous_const
  have hae : S ∈ ae (D.profile.val : Measure Level) := by
    change (D.profile.val : Measure Level) Sᶜ = 0
    have h1 : (D.profile.val : Measure Level) S = 1 := by
      simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one] using
        congrArg ENNReal.ofReal (show ((D.profile.val : Measure Level) S).toReal = 1 from d.cdf_top v hf)
    rw [measure_compl hS.measurableSet (measure_ne_top _ _),measure_univ,h1,tsub_self]
  exact Measure.support_subset_of_isClosed hS hae (Measure.support_mono hμ hz)

structure TrialScalarControl {β : ℝ} (D : Trial) (J : Core β) (R r K v : ℝ) : Prop where
  parameter : scalarParameterDistance β D ≤ K*R
  multiplier_upper : ∀ q ∈ Icc (0:ℝ) 1, imageMultiplier D q ≤ 1+K*R
  multiplier_support : ∀ z ∈ Icc (0:ℝ) J.q,
    |imageMultiplier D (clock D D.profile z)-1| ≤ K*Real.sqrt r
  curvature_core : ∀ z ∈ Icc J.a J.c, clock D D.profile z ∈ Icc J.a J.c →
    |curvature (scalarSpeed D) (imageProfile D) (clock D D.profile z)| ≤
      K*(R+|realMean D D.profile z-z|)
  weight_bounds : ∀ q ∈ Icc (0:ℝ) 1,
    v ≤ Scalar.weight (scalarSpeed D) (imageProfile D) q ∧
      |Scalar.weight (scalarSpeed D) (imageProfile D) q| ≤ K

theorem trialScalarControl_eventually {β M A : ℝ} (hβ : 1 < β) (J : Core β)
    (hm : ShapeBound M) (hA : 0 < A) :
    ∃ K v : ℝ, 0 < K ∧ 0 < v ∧ ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
        ∀ σ : Fin (countTiles J L) → Bool,
        Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) σ →
        defect D ≤ A*R^2 → TrialScalarControl D J R r K v := by
  have hβ0 := zero_lt_one.trans hβ
  obtain ⟨B,_,hprep⟩ := prepare hβ J hm hA
  obtain ⟨T,hT,htop⟩ := trialUpperMean hβ J
  obtain ⟨U,hU,hu⟩ := multiplier_stability_near_support hβ J
  obtain ⟨V,hV,hcurv⟩ := curvature_stability_near_support hβ0 J
  obtain ⟨ε,v,hε,hv,hweight⟩ := weight_positive_of_close β hβ0
  obtain ⟨W,hW,hw⟩ := weightBound hβ0
  let E := Real.sqrt A+2+M+β^2
  have hM := hm.pos
  have hH := J.bound
  have hE : 0 < E := by unfold E; positivity
  let K := E + U*(E+T) + V*(E+M+J.H) + W
  have hKU0 : 0 ≤ U*(E+T) := by positivity
  have hKV0 : 0 ≤ V*(E+M+J.H) := by positivity
  have hK : 0 < K := by unfold K; linarith only [hE,hKU0,hKV0,hW]
  have hK_E : E ≤ K := by unfold K; linarith only [hKU0,hKV0,hW]
  have hK_UT : U*(E+T) ≤ K := by unfold K; linarith only [hE,hKV0,hW]
  have hK_U : U*E ≤ K := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hT.le) hU.le).trans hK_UT
  have hK_VM : V*(E+M) ≤ K := by
    unfold K
    nlinarith only [hE.le,hW,hKU0,mul_nonneg hV.le hH.le]
  have hK_VH : V*J.H ≤ K := by
    have hEM : 0 ≤ E+M := by positivity
    unfold K
    nlinarith only [hE.le,hW,hKU0,mul_nonneg hV.le hEM]
  have hK_W : W ≤ K := by unfold K; linarith only [hE,hKU0,hKV0]
  refine ⟨K,v,hK,hv,?_⟩
  have hPar : Tendsto (fun n => E*radius n) atTop (𝓝 0) := by
    simpa only [mul_zero] using smallRadius.const_mul E
  filter_upwards [hprep,eventually_ge_atTop (1:ℝ)] with b hp hb
  have hb0 := zero_lt_one.trans_le hb
  have hSize : Tendsto (fun n => radius n^4*b^3) atTop (𝓝 0) := by
    simpa using (smallRadius.pow 4).mul_const (b^3)
  filter_upwards [hp,htop,eventually_ge_atTop (2:ℕ),hPar.eventually_lt_const hε,
    hSize.eventually_lt_const zero_lt_one] with n hp' ht hn hsmall hsize
  dsimp only at hp' ⊢
  intro D hN hB hρ hs σ hf hdef
  let r := radius n
  let R := r/b^3
  have hn0 : 0 < n := by omega
  have hr := radius_pos hn0
  have hr1 := radius_le hn0
  have hR : 0 < R := by unfold R; positivity
  have hRr : R ≤ r := (div_le_iff₀ (pow_pos hb0 3)).mpr
    (le_mul_of_one_le_right hr.le (one_le_pow₀ hb))
  have hrs : r ≤ Real.sqrt r :=
    Real.le_sqrt_of_sq_le (pow_le_of_le_one hr.le hr1 (by norm_num))
  have hρ0 : 0 < D.ρ := hρ.symm ▸ sq_pos_of_pos hr
  obtain ⟨d,_,_,_,_⟩ := hp' D hN hB hρ hs
  have hδ : 0 ≤ 1/b^11 := by positivity
  have hparam : scalarParameterDistance β D ≤ E*R :=
    d.image_parameter_at_scales hβ hn0 hb hA.le hsize.le hN hs hρ0 σ hf hdef
  have hD := speedBounds D (hN.symm ▸ hn)
  rw [hB] at hD
  refine ⟨hparam.trans (mul_le_mul_of_nonneg_right hK_E hR.le),?_,?_,?_,?_⟩
  · intro q hq
    have h := (hu (scalarSpeed D) hD (imageProfile D) q hq).1
    change imageMultiplier D q ≤ 1+U*scalarParameterDistance β D at h
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hparam hU.le,
      mul_le_mul_of_nonneg_right hK_U hR.le])
  · intro z hz
    have hz1 : z ∈ Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans J.top.2.le⟩
    obtain ⟨hg0,hg1⟩ := QuantitativeFollowup.vectorMeanOverlapReal_nonneg_le_one (n := D.N)
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) z
    change 0 ≤ realMean D D.profile z at hg0
    change realMean D D.profile z ≤ 1 at hg1
    have hπ := ht b hb D hN hB hρ hs (projIcc (0:ℝ) 1 zero_le_one z)
    have hg : realMean D D.profile z ≤ J.q+T*Real.sqrt r := hπ
    have hblend := blendRange D hρ0
    have hh : clock D D.profile z = (1-blend D)*z+blend D*realMean D D.profile z := by
      unfold clock
      ring
    have hφ : clock D D.profile z ∈ Icc (0:ℝ) 1 := by
      rw [hh]
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hblend.2.le) hz.1)
        (mul_nonneg hblend.1 hg0),?_⟩
      have he := add_le_add (mul_le_mul_of_nonneg_left hz1.2 (sub_nonneg.mpr hblend.2.le))
        (mul_le_mul_of_nonneg_left hg1 hblend.1)
      linarith only [he]
    have hovershoot : max 0 (clock D D.profile z-J.q) ≤ T*Real.sqrt r := by
      refine max_le (by positivity) ?_
      have he := add_le_add (mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hblend.2.le))
        (mul_le_mul_of_nonneg_left hg hblend.1)
      have hle := mul_le_of_le_one_left (show 0 ≤ T*Real.sqrt r by positivity) hblend.2.le
      rw [hh]
      nlinarith only [he,hle]
    have h := (hu (scalarSpeed D) hD (imageProfile D) (clock D D.profile z) hφ).2
    change |imageMultiplier D (clock D D.profile z)-1| ≤
      U*(scalarParameterDistance β D+max 0 (clock D D.profile z-J.q)) at h
    refine h.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hparam.trans (mul_le_mul_of_nonneg_left (hRr.trans hrs) hE.le)) hovershoot)
      hU.le).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hK_UT (Real.sqrt_nonneg r)]
  · intro z hz hclock
    have hz' : clock D D.profile z ∈ Ico (0:ℝ) J.q :=
      ⟨(J.start.trans_le hclock.1).le,hclock.2.trans_lt J.interior⟩
    have h := hcurv (scalarSpeed D) hD (imageProfile D) (clock D D.profile z) hz'
    have hloc := d.imageCDF_core_bound hδ hρ0 σ hf hz hclock
    have hpulse' : (1/b^11)*(r*b^4) ≤ R := pulse_at_scales_le hr.le hb
    have he := mul_le_mul_of_nonneg_left hpulse' hm.pos.le
    have hloc' : |Paper.parisiCDF (imageProfile D) (clock D D.profile z)-
        equilibrium β (clock D D.profile z)| ≤ M*R+J.H*|realMean D D.profile z-z| := by
      change |Paper.parisiCDF (imageProfile D) (clock D D.profile z)-
        equilibrium β (clock D D.profile z)| ≤ M*(1/b^11)*(r*b^4)+J.H*|realMean D D.profile z-z| at hloc
      nlinarith only [hloc,he]
    change _ ≤ V*(scalarParameterDistance β D+
      |Paper.parisiCDF (imageProfile D) (clock D D.profile z)-equilibrium β (clock D D.profile z)|) at h
    refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add hparam hloc') hV.le).trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hK_VM hR.le,
      mul_le_mul_of_nonneg_right hK_VH (abs_nonneg (realMean D D.profile z-z))]
  · intro q hq
    have hclose : scalarParameterDistance β D ≤ ε :=
      (hparam.trans (mul_le_mul_of_nonneg_left hRr hE.le)).trans hsmall.le
    exact ⟨hweight (scalarSpeed D) hD (imageProfile D) hclose q hq,
      (hw (scalarSpeed D) hD (imageProfile D) q hq).trans hK_W⟩

end
end SKSharp
