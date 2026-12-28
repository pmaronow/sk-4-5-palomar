module
public import EnergyThermalLowerRates
public import EnergySignedTrace
public import LowerGlobalFourth
public import KTrialStability
public import WeakClockSignedControl

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Energy
open scoped NNReal ENNReal Topology
namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false

theorem thermalRankTest_unit (D : Trial) : RankTest D (fun _ => 1) (fun _ => 0) 1 2 := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  refine ⟨continuous_const,fun _ => by norm_num,fun _ => le_rfl,rfl,integrable_const _,zero_le_one,?_,?_⟩
  · intro q
    norm_num
  · rw [integral_zero]
    norm_num

theorem signedThermalTail {β M₀ A₀ : ℝ} (hβ : 1 < β) (J : Core β) (hm : ShapeBound M₀) (hA₀ : 0 < A₀)
    {v : ℝ} (hv : 0 < v) (hv₁ : 2*v ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
      ∀ σ : Fin (countTiles J L) → Bool,
      Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) σ →
      defect D ≤ A₀*R^2 →
      (∫ p in cutoffBand (2*v), physicalThermalSquare D p ∂freeMeasure D) ≤
        K/clockMass D.N D.β D.ρ := by
  have hβ₀ := zero_lt_one.trans hβ
  have hv' : v ≤ 1 := by linarith only [hv₁,hv.le]
  obtain ⟨B,_,hPrep⟩ := prepare hβ J hm hA₀
  obtain ⟨a,_,ha,_,hCDF⟩ := LowerDensity.signed_bounds hβ J
  obtain ⟨KTrace,hKt,hTrace⟩ := signed_integrated_trace hβ J
  obtain ⟨KFour,hKf,hFour⟩ := signed_replica_fourth hβ J
  obtain ⟨H,hH,hUniform⟩ := WeakClock.signed_uniform hβ J
  obtain ⟨S,_,hS,_,hScl⟩ := trialScalarControl_eventually hβ J hm hA₀
  let A := a/2
  let T := KTrace+A₀
  let C := max (1/v) (T/(32*v))
  let G := 1/v
  let Z : ℝ := 2
  have hA : 0 < A := half_pos ha
  have hT : 0 < T := add_pos hKt hA₀
  have hC : 0 ≤ C := (by positivity : 0 ≤ 1/v).trans (le_max_left _ _)
  have hG : 0 ≤ G := by unfold G; positivity
  have hZ : 0 ≤ Z := by unfold Z; norm_num
  obtain ⟨d,hd,hGap⟩ := thermalCutoff_gap_of_multiplier (κ:=A) (c:=1/2) hβ₀ hA (by norm_num)
  let E := thermalRankEConstant β A C
  let F := thermalRankLConstant β
  let K := max 1 (lowerThermalConstant β A C G v Z T d E F)
  have hF : 0 ≤ F := by
    unfold F thermalRankLConstant thermalRankHeatConstant jointRemainderFactor SKSharp.Heat.SKRow.Schedule.partitionLoss
    positivity
  let εN := fun n => H*√(radius n)
  have hεN : Tendsto εN atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using smallRadius.sqrt.const_mul H
  have hRS : Tendsto (fun n => S*radius n) atTop (𝓝 0) := by simpa only [mul_zero] using smallRadius.const_mul S
  have hρN : Tendsto (fun n => radius n^2) atTop (𝓝 0) := by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using smallRadius.pow 2
  have hMor : Tendsto (fun n => β^2*radius n^2) atTop (𝓝 0) := by
    simpa only [mul_zero] using hρN.const_mul (β^2)
  have hiN := smallRadius.pow 5
  have hPow : Tendsto (fun n => KFour*β^2*radius n^17) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (17:ℕ) ≠ 0),mul_zero] using (smallRadius.pow 17).const_mul (KFour*β^2)
  let Q := β^2*(4*β^2*(v^2)⁻¹+16*β^2*(C^2/v^2))
  have hQE : Tendsto (fun n => Q*εN n) atTop (𝓝 0) := by simpa only [mul_zero] using hεN.const_mul Q
  have hBfour : Tendsto (fun b : ℝ => KFour*β^2*A₀/b^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0))
  refine ⟨K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hPrep,hScl,eventually_ge_atTop (1:ℝ),
    hBfour.eventually_le_const (by positivity : 0 < v^3/2)] with b hbPrep hbScl hb hbFour
  filter_upwards [hbPrep,hbScl,hUniform A₀,hFour A₀,eventually_ge_atTop (2:ℕ),
    hRS.eventually_le_const (show 0 < d*v^2 by positivity),
    hρN.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hMor.eventually_le_const hv,hiN.eventually_le_const (by simpa using hv : (0:ℝ)^5 < v),
    hPow.eventually_le_const (by positivity : 0 < v^3/2),
    hεN.eventually_le_const (half_pos hv),hQE.eventually_le_const (half_pos hd)]
    with n hnPrep hnScl hnUniform hnFour hn hnRS hnρ hnMor hnInv hnPow hnε hnQE
  dsimp only at hnPrep hnScl ⊢
  intro D hN hDB hDρ hFloor σ hs hDef
  let r := radius n
  let R := r/b^3
  let M := clockMass D.N D.β D.ρ
  have hn₀ : 0 < n := by omega
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have hr := radius_pos hn₀
  have ht : 0 < D.ρ := hDρ.symm ▸ sq_pos_of_pos hr
  have ht₁ : D.ρ ≤ 1/2 := hDρ.symm ▸ hnρ
  have hb₀ := zero_lt_one.trans_le hb
  have hRr : R ≤ r := div_le_self hr.le (one_le_pow₀ hb)
  obtain ⟨dsg,_,_,_,_⟩ := hnPrep D hN hDB hDρ hFloor
  have hDef' : defect D ≤ A₀*r^2 := hDef.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dsg.spread.le hRr 2) hA₀.le)
  obtain ⟨hClock,hAtom,_,hφ⟩ := hnUniform b hb dsg hs hN hDρ hFloor hRr hDef'
  have hCdf (x : ℝ) (hx : x ∈ Icc (v/2) 1) : A*x ≤ cdf D x :=
    (hCDF dsg σ hs).1 x ⟨(by positivity : 0 ≤ v/2).trans hx.1,hx.2⟩
  have hCdf' (p : Level) (hp : p ∈ cutoffBand v) : A*(p:ℝ) ≤ cdf D p :=
    hCdf p ⟨(by linarith only [hv.le] : v/2 ≤ v).trans hp,p.property.2⟩
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hν : CutoffMassBound (freeMeasure D) v C := by
    intro t ht
    calc
      _ ≤ 1 := (measureReal_mono (subset_univ _)).trans (freeReal_mass D le_rfl)
      _ = (1/v)*v := by field_simp [hv.ne']
      _ ≤ C*t := mul_le_mul (le_max_left _ _) ht.1 hv.le hC
  have hMean (p : Level) : expectedSelfOverlap D p ≤ G*max (p:ℝ) v := by
    refine (expectedSelfOverlap_bounds_of_deps D p).2.trans ?_
    unfold G
    exact (le_of_eq (by field_simp [hv.ne'] : (1:ℝ)=(1/v)*v)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hε₀ : 0 ≤ εN n := by unfold εN; positivity
  have hφ' (p : Level) : |(varianceMap D p:ℝ)-(p:ℝ)| ≤ εN n := hφ p
  have hSize (p : Level) : (varianceMap D p:ℝ) ≤ Z*max (p:ℝ) v := by
    unfold Z
    have h := le_max_left (p:ℝ) v
    have h' := le_max_right (p:ℝ) v
    linarith only [(abs_le.mp (hφ' p)).2,hnε,h,h',hv.le]
  have hSpan (p u : Level) (hpu : p ≤ u) :
      (varianceMap D u:ℝ)-(varianceMap D p:ℝ) ≤ 4*((u:ℝ)-(p:ℝ)+εN n) := by
    have hpu' : (p:ℝ) ≤ (u:ℝ) := hpu
    linarith only [(abs_le.mp (hφ' p)).1,(abs_le.mp (hφ' u)).2,hpu',hε₀]
  have hGP (p : Level) (hp : p ∈ cutoffBand v) :
      d*(p:ℝ)^2 ≤ 1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D)
        (varianceMap D p) (cdf D p) := by
    have hpv : v ≤ (p:ℝ) := hp
    have hsc := hnScl D hN hDB hDρ hFloor σ hs hDef
    refine hGap D hDB hN₀ ht₁ v hv p hpv (hCdf' p hp) ?_ ?_
    · linarith only [(abs_le.mp (hφ' p)).1,hnε,hpv]
    · exact (hsc.multiplier_upper _ (varianceMap D p).property).trans
        (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hRr hS.le).trans hnRS))
  have hGPae : ∀ᵐ p ∂(freeMeasure D).restrict (cutoffBand v), _ :=
    (ae_restrict_mem (μ:=freeMeasure D) (cutoffBand_measurable v)).mono hGP
  have hBnd := thermalSpeed_bounds D hDB hN₀ ht₁
  have hSpeed : scalarSpeed D ≤ β^2 := hBnd.2.1.2
  have hα := hBnd.2.2.trans hSpeed
  have hα' : incidentVariance D ∈ Icc 0 (β^2) := ⟨hClock.2.1.le,hα⟩
  have hBeta : (thermalBeta D)^2 ≤ β^2 := by
    rw [thermalBeta,Real.sq_sqrt hClock.2.2.1.le]
    exact hSpeed
  have hNv : (D.N:ℝ)⁻¹ ≤ v := by rw [hN,← radius_five]; exact hnInv
  have hMv : M ≤ (D.N:ℝ)*v := by
    unfold M clockMass fieldSpeed
    rw [hDB,hDρ]
    exact mul_le_mul_of_nonneg_left hnMor (Nat.cast_nonneg _)
  have hQr : M*r^3=β^2 := by
    have hPow : (n:ℝ)*r^5=1 := by
      unfold r
      rw [radius_five,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn₀.ne')]
    unfold M clockMass fieldSpeed
    rw [hDB,hDρ,hN]
    change (n:ℝ)*(β^2*r^2)*r^3 = β^2
    calc
      _ = ((n:ℝ)*r^5)*β^2 := by ring
      _ = _ := by rw [hPow,one_mul]
  have hM₀ := clockMass_pos D ht
  have hTrace' : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ T/M :=
    hTrace dsg hs hN₀ ht hDef
  have hTraceRank : (∫ p, meanHessianSquare D p ∂freeMeasure D) ≤ (32*C*v)/M := by
    refine hTrace'.trans (div_le_div_of_nonneg_right ?_ hM₀.le)
    have hh := mul_le_mul_of_nonneg_right (le_max_right (1/v) (T/(32*v))) (show 0 ≤ 32*v by positivity)
    exact (le_of_eq (by field_simp [hv.ne'] : T=(T/(32*v))*(32*v))).trans (hh.trans_eq (by ring))
  have hRank : rankFourthIntegral D (fun _ => 1) ≤ v^3/M := by
    have h := hnFour b hb dsg hs hN hDρ hFloor hRr hDef'
    unfold rankFourthIntegral fourthReplica
    simp only [inv_one,one_mul]
    refine h.trans ?_
    apply (le_div_iff₀ hM₀).mpr
    calc
      _ ≤ (KFour*(r*(A₀*R^2)+r^20))*M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hDef hr.le) le_rfl) hKf.le) hM₀.le
      _ = (KFour*(M*r^3)*A₀)/b^6+KFour*(M*r^3)*r^17 := by unfold R; ring
      _ = _ := by rw [hQr]
      _ ≤ v^3 := by linarith only [hnPow,hbFour]
  have hResid := actualRankCutoffResidual_span_le_thermalCost D (n:=n-1) (by omega)
    (by rw [hN]; omega) ⟨ht,ht₁.trans_lt (by norm_num)⟩ hClock hAtom hv hv' hA hC hCdf' hNv hMv
    hα' hSpeed (by rw [hDB]) (thermalRankTest_unit D) (fun _ _ => rfl) hTraceRank hRank
  have hSmall : β^2*(4*β^2*(εN n)*(v^2)⁻¹+16*β^2*(εN n)*(C^2/v^2)) ≤ d/2 :=
    (le_of_eq (by unfold Q; ring)).trans hnQE
  have hRate := actualThermalTail_rate_of_span D hN₀ ht hClock hAtom hv hv₁ hd hA hC hG hZ hε₀ hT.le
    hα hBeta hν hMean hCdf hGPae hSize hSpan hTrace' hSmall hF hResid
  exact hRate.trans (div_le_div_of_nonneg_right (le_max_right _ _) hM₀.le)

end
end SKSharp.Thermal
