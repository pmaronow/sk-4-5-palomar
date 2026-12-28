module
public import EnergyThermalSignedReceiver
public import EnergyThermalUpperConstants

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal UpperFlank
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

theorem upperWeighted_apply (D : Trial) {n d k : ℕ} (hn : 2 ≤ n)
    (s : UpperWeightedScales) (h : s.Positive) {A : ℝ} (hA : 1 ≤ A)
    (hN : D.N=n) (hβ : D.β=s.β) (hρ : D.ρ≤radius n) (hr : radius n≤1/2)
    (geom : SignedThermalData D s.β (s.cutoff A) s.cdfLower s.cdfUpper s.gap (s.tail A) (s.scoreTail A) s.variation 0)
    {c g : Level → ℝ} {K : ℝ} (rank : RankTest D c g K 2)
    {p t : X → Level} {b b₂ : Budget} (d₁ : b.Valid D χ t) (d₂ : b₂.Valid D χ t)
    (hw : radius n ≤ b.w) (hk : b.j+1=k) (hw₂ : b₂.w=b.w) (hk₂ : b₂.j+1=2*k)
    {u : ℝ} (hu : 0 < u) (hp : Measurable p) (hχ : χ.real univ≤1)
    (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z) ∧ Moving.eligible b₂ (t z) 0 (p z))
    (hBase : ∀ᵐ z ∂χ, g (t z)=0 ∧ g (p z)=0)
    (hpv : ∀ᵐ z ∂χ, s.cutoff A ≤ (p z:ℝ) ∧ p z < 1)
    (hEnd : Endpoint χ p (fineDensity A 1)) (hDom : χ.map p ≤ freeMeasure D)
    (hdata : ∀ᵐ z ∂χ, t z ∈ freeSupport D ∧ p z ∈ freeSupport D ∧
      replicaMoment D (t z) b.w (2*k) ≤ s.side k ∧
      ∀ q ∈ ({t z,p z} : Finset Level),
        replicaMoment D q 1 8 ≤ s.eighth A/(clockMass D.N D.β D.ρ)^2)
    (hPaid : primary b u ≤ Sides.price d s.budgetOrder ∧ primary b₂ u ≤ Sides.price d s.budgetOrder ∧
      secondary b u ≤ s.β^2/clockMass D.N D.β D.ρ ∧ secondary b₂ u ≤ s.β^2/clockMass D.N D.β D.ρ)
    (hFour : rankFourthIntegral D c ≤ 1/clockMass D.N D.β D.ρ)
    (hTrace : let M := clockMass D.N D.β D.ρ
      let F := fun z => (Path.law D)[Path.sidePair D (t z) b.w (2*k)|Path.past D (min (p z) (t z))]
      Majorant χ (fun z => ∫ ω, pairProjection D (p z) (t z) b.w k ω*V D (p z) ω ∂Path.law D) (s.trace d A/M) ∧
      Majorant χ (fun z => ∫ ω, F z ω*V D (p z) ω ∂Path.law D) (s.trace d A/M) ∧
      Majorant χ (fun z => ∫ ω, F z ω*V D (min (p z) (t z)) ω ∂Path.law D) (2*(s.trace d A/M)))
    (hStem : ∀ᵐ z ∂χ, StemBudget D (p z) (t z) b.w k
      (√(weightedJ D (p z) (t z) b.w k)*(s.stemPrice k A/√(clockMass D.N D.β D.ρ)))) :
    Majorant χ (fun z => weightedJ D (p z) (t z) b.w k) (s.total d k A/clockMass D.N D.β D.ρ) := by
  classical
  let M := clockMass D.N D.β D.ρ
  let T := s.tail A
  let P := s.side k
  let G := s.eighth A/M^2
  let U := s.trace d A
  let R := √P
  let Y := rankedThermalCharge D b u P G c (χ.real univ)
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have hn₀ : 0 < n := by omega
  have hn₁ : 0 < n-1 := by omega
  have hN₁ : D.N=n-1+1 := by omega
  have hM : 0 < M := clockMass_pos D geom.time.1
  have hW : 0 < b.w := (radius_pos hn₀).trans_le hw
  have hP : 0 ≤ P := by unfold P UpperWeightedScales.side; positivity [h.moments]
  have hU : 0 ≤ U := by unfold U UpperWeightedScales.trace; positivity [Sides.price_pos d s.traceOrder]
  have hT : 0 ≤ T := s.tail_nonneg h A
  have hG : 0 ≤ s.eighth A := by unfold UpperWeightedScales.eighth; positivity [h.moments,Sides.price_pos d 16]
  have hSite := restoration_prices_of_time D hn hN hβ geom.time.1 geom.time.2.le (hρ.trans hw) hr hw hP k
  have hm : χ.real univ ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,hχ⟩
  have hp' : ∀ᵐ z ∂χ, p z ∈ cutoffBand (s.cutoff A) := hpv.mono fun _ hz => hz.1
  have hDom' : χ.map p ≤ ENNReal.ofReal 1 • freeMeasure D := by
    simpa only [ENNReal.ofReal_one,one_smul] using hDom
  obtain ⟨ht,hj⟩ := signedThermal_unary_mark_price D hN₀ geom p hp hp' zero_le_one hDom'
  have hTV : Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) (T/M) := by simpa only [one_mul] using ht
  have hTJ : Majorant χ (fun z => SKUpper.longitudinal D (p z)) (T/M) := by simpa only [one_mul] using hj
  have hAD := detachedPrice_majorant D hN₀ geom.time.1 (fun z => min (p z) (t z)) t p b.w k
    hTJ hTrace.2.2 hTrace.2.1
  have hDet : Majorant χ (fun z => detachedPrice D (min (p z) (t z)) (t z) (p z) b.w k) (s.detached d A/M) := by
    refine hAD.enlarge (le_of_eq ?_)
    have hU' : 0 ≤ (2*U+U)/2 := by positivity
    change √(T/M)*√((2*(U/M)+U/M)/2) = √T*√((2*U+U)/2)/M
    rw [show (2*(U/M)+U/M)/2 = ((2*U+U)/2)/M by ring,Real.sqrt_div hT,Real.sqrt_div hU']
    rw [show (√T/√M)*(√((2*U+U)/2)/√M) = √T*√((2*U+U)/2)/(√M)^2 by ring,Real.sq_sqrt hM.le]
  have hR : Majorant χ (fun z => replicaMoment D (t z) b.w k) R := by
    have hBnd := hdata.mono fun z hz => (replicaMoment_jensen D (t z) b.w k).trans (Real.sqrt_le_sqrt hz.2.2.1)
    refine ⟨fun _ => R,integrable_const _,?_,hBnd.mono fun _ hz => ⟨Real.sqrt_nonneg _,hz⟩⟩
    rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hχ
  have hSpeed : scalarSpeed D ≤ s.β^2 := by
    have hs := geom.speed
    rw [thermalBeta,Real.sq_sqrt geom.clock.2.2.1.le] at hs
    exact hs
  have hHeat : jointRemainderFactor (scalarSpeed D) 1 6*√(rankMassBudget 2) ≤ s.jointHeat := by
    unfold UpperWeightedScales.jointHeat
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    unfold jointRemainderFactor SKRow.Schedule.partitionLoss
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hSpeed (sq_nonneg _))) (by positivity)
  have hRest : restMultiplier D (b.j+1) ≤ (2:ℝ)^(k+1)*s.β^8 := by
    rw [hk,show s.β^8=(s.β^2)^4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ geom.clock.2.1.le geom.alpha _) (by positivity)
  have hLoc : 0 ≤ localBirthBudget D b.w (b.j+1) P G := by
    have hOld := oldRestOffset_nonneg D b.w hW (b.j+1)
    unfold localBirthBudget weightRestError
    positivity
  have hFour₀ : 0 ≤ rankFourthIntegral D c := by
    unfold rankFourthIntegral fourthReplica
    refine integral_nonneg fun v => mul_nonneg (inv_nonneg.mpr ?_) (integral_nonneg fun _ => by positivity)
    rw [rank.eqn]
    exact add_nonneg zero_le_one (rank.nonneg _)
  have hY₀ : 0 ≤ Y := by
    have ha := weightedSite_primary_nonneg d₁ hu
    have hb := weightedSite_secondary_nonneg d₁ hu
    unfold Y rankedThermalCharge
    positivity
  have hY : Y ≤ s.ranked d k A/M := rankedThermalCharge_rate D b u P G c
    hM hP hm hG le_rfl (hk.symm ▸ hSite.2.2.2.1) hRest hPaid.1
    (Sides.price_pos _ _).le (weightedSite_primary_nonneg d₁ hu) hFour hFour₀
    (weightedSite_secondary_nonneg d₁ hu) hPaid.2.2.1 hLoc
  have hD : 0 ≤ s.detached d A := by unfold UpperWeightedScales.detached; positivity
  have hS : 0 ≤ s.stemPrice k A := by
    have hV := s.cutoff_pos h hA
    unfold UpperWeightedScales.stemPrice upperStemConstant
    positivity [h.stemWidth,h.stemDensity,h.β,h.cdfLower]
  obtain ⟨hErr,hSl⟩ := rankPairCost_rates D (n-1) b hW hM (by norm_num : (0:ℝ) ≤ 2) hm
    (Real.sqrt_nonneg P) hY₀ (div_nonneg hT hM.le) (div_nonneg hT hM.le) (div_nonneg hU hM.le)
    (div_nonneg hD hM.le) (div_nonneg hS (Real.sqrt_nonneg _)) hHeat (hk.symm ▸ hSite.2.1)
    le_rfl le_rfl le_rfl hSite.2.2.1 hY le_rfl le_rfl ⟨geom.clock.2.1.le,geom.alpha⟩ (hk.symm ▸ hSite.2.2.2.2)
  have hE : 0 ≤ s.error d k A := by
    unfold UpperWeightedScales.error weightedRankErrorConstant UpperWeightedScales.jointHeat
      jointRemainderFactor SKRow.Schedule.partitionLoss signedRestoreConstant restorationFactor
    positivity
  have hL : 0 ≤ s.slope d k A := by
    unfold UpperWeightedScales.slope weightedRankSlopeConstant UpperWeightedScales.jointHeat
      jointRemainderFactor SKRow.Schedule.partitionLoss
    positivity
  obtain ⟨F,hF,ha,hb⟩ := geom.variation
  have hGap : ∀ᵐ z ∂χ, s.cutoff A ≤ (p z:ℝ) ∧ s.gap*(p z:ℝ)^2 ≤ 1-incidentVariance D*
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D (p z)) (cdf D (p z)) :=
    hpv.mono fun z hz => ⟨hz.1,geom.gap (p z) hz.1⟩
  have hSpan : ∀ᵐ z ∂χ, ∀ q : Level, p z ≤ q →
      (varianceMap D q:ℝ)-(varianceMap D (p z):ℝ) ≤ 4*((q:ℝ)-(p z:ℝ)+0) :=
    .of_forall fun z => geom.span (p z)
  have hData' : ∀ᵐ z ∂χ, t z ∈ freeSupport D ∧ p z ∈ freeSupport D ∧
      replicaMoment D (t z) b.w (2*(b.j+1)) ≤ P ∧
      ∀ q ∈ ({t z,p z} : Finset Level), replicaMoment D q 1 8 ≤ G := by rwa [hk]
  have hK : b₂.j+1=2*(b.j+1) := hk₂.trans (congrArg (fun i : ℕ => 2*i) hk.symm)
  rw [hk] at hErr hSl
  have hResult := actual_ranked_weighted_thermal D hn₁ hN₁ geom.time geom.clock geom.atomless
    rank d₁ d₂ hW hSite.1 hw₂ hK hu hp hχ hCut hBase
    (s.cutoff_pos h hA) h.gap h.cdfLower h.cdfUpper hP hT hT hU (Real.sqrt_nonneg P) hS
    (Sides.price_pos _ _).le (sq_nonneg _) h.variation.le (by
      unfold fineDensity
      rw [Real.sqrt_one,mul_one]
      exact one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_rpow hA (by norm_num)))
    hT (div_nonneg h.score.le (s.cutoff_pos h hA).le) (by norm_num : (0:ℝ) < 1) hE hL le_rfl
    geom.alpha geom.speed hF hEnd (hpv.mono fun _ hz => hz.2) hGap hSpan geom.absorb geom.mass geom.cdf ha hb hData'
    ⟨geom.longitudinal,geom.score,hPaid.2.1,hPaid.2.2.2,hTV,hTJ,hk.symm ▸ hTrace.1,hk.symm ▸ hR,
      hk.symm ▸ hDet,hk.symm ▸ hStem,hErr,hSl⟩
  simpa only [hk,P,U,T,UpperWeightedScales.scoreTail,UpperWeightedScales.total] using hResult

end
end SKSharp.Energy
