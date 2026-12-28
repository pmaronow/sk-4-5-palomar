module
public import EnergyThermalLowerApply
public import EnergyThermalWeightedNumbers
public import EnergyThermalImageVariation
public import EnergyThermalUpperGeometry

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Heat.Spine
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 1030000
set_option backward.isDefEq.respectTransparency false

structure SignedThermalData (D : Trial) (β v A C d Q S K ε : ℝ) : Prop where
  clock : WeakClock D
  atomless : ∀ p, freeMeasure D {p} = 0
  time : D.ρ ∈ Ioo (0:ℝ) 1
  alpha : incidentVariance D ≤ β^2
  speed : (thermalBeta D)^2 ≤ β^2
  cdf : ∀ x ∈ Icc (v/2) 1, A*x ≤ SKUpper.cdf D x
  mass : CutoffMassBound (freeMeasure D) v C
  gap : ∀ p : Level, v ≤ (p:ℝ) → d*(p:ℝ)^2 ≤ 1-incidentVariance D*
    scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D p) (SKUpper.cdf D p)
  span : ∀ p q : Level, p ≤ q → (varianceMap D q:ℝ)-(varianceMap D p:ℝ) ≤ 4*((q:ℝ)-(p:ℝ)+ε)
  absorb : incidentVariance D*(4*(thermalBeta D)^2*ε) ≤ d*v^2/4
  transverse : (∫ p in cutoffBand v, meanCovarianceSquare D p ∂freeMeasure D) ≤ Q/clockMass D.N D.β D.ρ
  longitudinal : (∫ p in cutoffBand v, SKUpper.longitudinal D p ∂freeMeasure D) ≤ Q/clockMass D.N D.β D.ρ
  score : (∫ p in cutoffBand v, Moving.scoreRate D p ∂freeMeasure D) ≤ S/clockMass D.N D.β D.ρ
  variation : ∃ F : StieltjesFunction Level, F.measure.real univ ≤ 1 ∧
    (∀ p : Level, Moving.Change F K (fun q => laterScalarWeight D (thermalBeta D) p (max p q))) ∧
    (∀ p q : Level, p ≤ q → Moving.Change F K (fun r => twigScalarWeight D (thermalBeta D) p q (max q r)))

theorem signedThermalData_eventually {β M₀ A₀ : ℝ} (hβ : 1 < β) (J : Core β)
    (hm : ShapeBound M₀) (hA₀ : 0 < A₀) {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) :
    ∃ A C d Q S K H : ℝ, 0 < A ∧ 0 ≤ C ∧ 0 < d ∧ 0 < Q ∧ 0 < S ∧ 0 < K ∧ 0 < H ∧
    ∀ᶠ b : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      let r := radius n
      let L := r*b^4
      let R := r/b^3
      ∀ D : Trial, D.N = n → D.β = β → D.ρ = r^2 → D.s = (r^4/b^10)/β →
      ∀ σ : Fin (countTiles J L) → Bool,
      Formula D.profile (J.spreadCDF D.s R) (tileLeft J L) L (1/b^11) σ →
      defect D ≤ A₀*R^2 → SignedThermalData D β v A C d Q S K (H*√r) := by
  have hβ₀ := zero_lt_one.trans hβ
  obtain ⟨B,_,hPrep⟩ := prepare hβ J hm hA₀
  obtain ⟨a,_,ha,_,hCDF⟩ := LowerDensity.signed_bounds hβ J
  obtain ⟨KTr,hKTr,hTrace⟩ := signed_integrated_trace hβ J
  obtain ⟨Q,hQ,hThermal⟩ := signedThermalTail hβ J hm hA₀ (half_pos hv) (by linarith only [hv₁] : 2*(v/2)≤1)
  obtain ⟨W,_,hW,_,hScl⟩ := trialScalarControl_eventually hβ J hm hA₀
  obtain ⟨H,hH,hUniform⟩ := WeakClock.signed_uniform hβ J
  obtain ⟨K,hK,hVar⟩ := thermalImageVariation_uniform β hβ₀
  let A := a/2
  let C := 1/v
  let S := 8*(KTr+A₀)/(A*v)
  have hA : 0 < A := half_pos ha
  have hC : 0 ≤ C := by unfold C; positivity
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨d,hd,hGap⟩ := thermalCutoff_gap_of_multiplier (κ:=A) (c:=1/2) hβ₀ hA (by norm_num)
  let εN := fun n => H*√(radius n)
  have hεN : Tendsto εN atTop (𝓝 0) := by simpa only [Real.sqrt_zero,mul_zero] using smallRadius.sqrt.const_mul H
  have hRS : Tendsto (fun n => W*radius n) atTop (𝓝 0) := by simpa only [mul_zero] using smallRadius.const_mul W
  have hρN : Tendsto (fun n => radius n^2) atTop (𝓝 0) := by simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using smallRadius.pow 2
  have hAbsN : Tendsto (fun n => (4*β^4)*εN n) atTop (𝓝 0) := by simpa only [mul_zero] using hεN.const_mul (4*β^4)
  refine ⟨A,C,d,Q,S,K,H,hA,hC,hd,hQ,hS,hK,hH,?_⟩
  filter_upwards [hPrep,hScl,hThermal,eventually_ge_atTop (1:ℝ)] with b hbPrep hbScl hbTherm hb
  filter_upwards [hbPrep,hbScl,hbTherm,hUniform A₀,eventually_ge_atTop (2:ℕ),
    hρN.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    hεN.eventually_le_const (half_pos hv),hRS.eventually_le_const (by positivity : 0 < d*v^2),
    hAbsN.eventually_le_const (by positivity : 0 < d*v^2/4)]
    with n hnPrep hnScl hnTherm hnUniform hn hnρ hnε hnR hnAbs
  dsimp only at hnPrep hnScl hnTherm ⊢
  intro D hN hDB hDρ hFloor σ hf hDef
  let r := radius n
  let R := r/b^3
  let M := clockMass D.N D.β D.ρ
  have hr := radius_pos (by omega : 0 < n)
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have ht : 0 < D.ρ := hDρ.symm ▸ sq_pos_of_pos hr
  have ht₁ : D.ρ ≤ 1/2 := hDρ.symm ▸ hnρ
  obtain ⟨dsg,_,_,_,_⟩ := hnPrep D hN hDB hDρ hFloor
  have hRr : R ≤ r := div_le_self hr.le (one_le_pow₀ hb)
  have hDef' : defect D ≤ A₀*r^2 := hDef.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dsg.spread.le hRr 2) hA₀.le)
  obtain ⟨clock,hAtom,hTransport,hφ⟩ := hnUniform b hb dsg hf hN hDρ hFloor hRr hDef'
  have hφ' (p : Level) : |(varianceMap D p:ℝ)-(p:ℝ)| ≤ εN n := hφ p
  have hε₀ : 0 ≤ εN n := by unfold εN; positivity
  have hCdf (x : ℝ) (hx : x ∈ Icc (v/2) 1) : A*x ≤ cdf D x :=
    (hCDF dsg σ hf).1 x ⟨(by positivity : 0 ≤ v/2).trans hx.1,hx.2⟩
  have hCdf' (p : Level) (hp : p ∈ cutoffBand v) : A*(p:ℝ) ≤ cdf D p :=
    hCdf p ⟨(by linarith only [hv.le] : v/2 ≤ v).trans hp,p.property.2⟩
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hν : CutoffMassBound (freeMeasure D) v C := by
    intro t ht
    calc
      _ ≤ 1 := (measureReal_mono (subset_univ _)).trans (freeReal_mass D le_rfl)
      _ = C*v := by unfold C; field_simp [hv.ne']
      _ ≤ C*t := mul_le_mul_of_nonneg_left ht.1 hC
  have hSpan (p q : Level) (h : p ≤ q) :
      (varianceMap D q:ℝ)-(varianceMap D p:ℝ) ≤ 4*((q:ℝ)-(p:ℝ)+εN n) := by
    have hpq : (p:ℝ) ≤ (q:ℝ) := h
    linarith only [(abs_le.mp (hφ' p)).1,(abs_le.mp (hφ' q)).2,hpq,hε₀]
  have hGap' (p : Level) (hp : v ≤ (p:ℝ)) :
      d*(p:ℝ)^2 ≤ 1-incidentVariance D*scalarDiagonalCoefficient (thermalBeta D) (imageProfile D)
        (varianceMap D p) (cdf D p) := by
    have hsc := hnScl D hN hDB hDρ hFloor σ hf hDef
    refine hGap D hDB hN₀ ht₁ v hv p hp (hCdf' p hp) ?_ ?_
    · linarith only [(abs_le.mp (hφ' p)).1,hnε,hp]
    · exact (hsc.multiplier_upper _ (varianceMap D p).property).trans
        (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hRr hW.le).trans hnR))
  have hBnd := thermalSpeed_bounds D hDB hN₀ ht₁
  have hSpeed : scalarSpeed D ≤ β^2 := hBnd.2.1.2
  have hα : incidentVariance D ≤ β^2 := hBnd.2.2.trans hSpeed
  have hbβ : (thermalBeta D)^2 ≤ β^2 := by rw [thermalBeta,Real.sq_sqrt clock.2.2.1.le]; exact hSpeed
  have hBfloor : β^2/2 ≤ (thermalBeta D)^2 := by
    rw [thermalBeta,Real.sq_sqrt clock.2.2.1.le,← hDB]
    exact thermalSpeed_half_le D hN₀
  have hAbs : incidentVariance D*(4*(thermalBeta D)^2*(εN n)) ≤ d*v^2/4 := by
    refine (show incidentVariance D*(4*(thermalBeta D)^2*(εN n)) ≤ β^2*(4*β^2*(εN n)) by gcongr).trans ?_
    exact (le_of_eq (by ring : β^2*(4*β^2*εN n) = 4*β^4*εN n)).trans hnAbs
  have hTherm := hnTherm D hN hDB hDρ hFloor σ hf hDef
  rw [show 2*(v/2)=v by ring] at hTherm
  have hUni (p : Level) : physicalThermalSquare D p = meanCovarianceSquare D p+2*SKUpper.longitudinal D p :=
    (native.thermal.1 D hN₀ ht).2 p
  have hj : Integrable (SKUpper.longitudinal D) (freeMeasure D) :=
    Integrable.of_bound (native_longitudinal_continuous D hN₀ ht).measurable.aestronglyMeasurable 4
      (.of_forall fun p => (Real.norm_of_nonneg (native_longitudinal_nonneg D p)).trans_le (native_longitudinal_le_four D p))
  have hThermI : IntegrableOn (physicalThermalSquare D) (cutoffBand v) (freeMeasure D) := by
    rw [show (physicalThermalSquare D) = (fun p => meanCovarianceSquare D p+2*SKUpper.longitudinal D p) from funext hUni]
    exact ((meanCovarianceSquare_integrable D hN₀ ht).add (hj.const_mul 2)).integrableOn
  have hTr : (∫ p in cutoffBand v, meanCovarianceSquare D p ∂freeMeasure D) ≤ Q/M := by
    refine (setIntegral_mono_of_nonneg (fun p _ => (traceChain D hN₀ ht p).2.1) ?_ hThermI).trans hTherm
    intro p _
    rw [hUni]
    linarith only [native_longitudinal_nonneg D p]
  have hJ : (∫ p in cutoffBand v, SKUpper.longitudinal D p ∂freeMeasure D) ≤ Q/M := by
    refine (setIntegral_mono_of_nonneg (fun p _ => native_longitudinal_nonneg D p) ?_ hThermI).trans hTherm
    intro p _
    rw [hUni]
    linarith only [native_longitudinal_nonneg D p,(traceChain D hN₀ ht p).2.1]
  have hTr' := hTrace dsg hf hN₀ ht hDef
  have hSB := bandScoreEnergy_of_integratedTrace D hN₀ ht hv hA hCdf' hTr'
  have hScore : (∫ p in cutoffBand v, Moving.scoreRate D p ∂freeMeasure D) ≤ S/M :=
    (thermalScoreRate_le_bandEnergy D hN₀ ht v).trans
    ((mul_le_mul_of_nonneg_left hSB (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by unfold S; ring))
  have hCont := hTransport.2.2.2.1
  obtain ⟨ha,hb⟩ := hVar D clock hCont ⟨hBfloor,hbβ⟩
  exact ⟨clock,hAtom,⟨ht,ht₁.trans_lt (by norm_num)⟩,hα,hbβ,hCdf,hν,hGap',hSpan,hAbs,
    hTr,hJ,hScore,⟨_,thermalImageVariation_mass D clock hCont,ha,hb⟩⟩

end
end SKSharp.Energy
