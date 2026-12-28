module
public import EnergyThermalSignedConstants
public import EnergyThermalSignedTraces
public import EnergyThermalSignedMoments

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

omit [IsFiniteMeasure χ] in
theorem weightedSite_primary_nonneg {D : Trial} {t : X → Level} {b : Budget}
    (d : b.Valid D χ t) {u : ℝ} (hu : 0 < u) : 0 ≤ primary b u := by
  have hR : 0 ≤ b.R := (integral_nonneg fun _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans d.mean
  have he := d.error_pos
  have hd := d.localEstimates.penalty_pos d.dual
  unfold primary
  positivity

omit [IsFiniteMeasure χ] in
theorem weightedSite_secondary_nonneg {D : Trial} {t : X → Level} {b : Budget}
    (d : b.Valid D χ t) {u : ℝ} (hu : 0 < u) : 0 ≤ secondary b u := by
  have he := d.error_pos
  have hd := d.localEstimates.penalty_pos d.dual
  unfold secondary
  positivity

omit [IsFiniteMeasure χ] in
theorem rankedCharge_unit_nonneg (D : Trial) (b : Budget) (u P G : ℝ)
    {t : X → Level} (valid : b.Valid D χ t) (hu : 0 < u) (hw : 0 < b.w) (hP : 0 ≤ P) :
    0 ≤ rankedThermalCharge D b u P G (fun _ => 1) (χ.real univ) := by
  have hA := weightedSite_primary_nonneg valid hu
  have hB := weightedSite_secondary_nonneg valid hu
  have hLoc := oldRestOffset_nonneg D b.w hw (b.j+1)
  have hFourth : 0 ≤ rankFourthIntegral D (fun _ => 1) := by
    unfold rankFourthIntegral fourthReplica
    simp only [inv_one,one_mul]
    exact integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  unfold rankedThermalCharge localBirthBudget weightRestError
  positivity

theorem signedWeighted_apply (D : Trial) {n d k : ℕ} (hn : 2 ≤ n)
    (s : SignedWeightedScales) (h : s.Positive)
    (hN : D.N=n) (hβ : D.β=s.β) (hρ : D.ρ=radius n^2) (hr : radius n≤1/2)
    {ε : ℝ} (hε : 0 ≤ ε)
    (geom : SignedThermalData D s.β s.cutoff s.cdfLower s.cdfUpper s.gap s.longitudinal s.score s.variation ε)
    {p t : X → Level} {b b₂ : Budget} (d₁ : b.Valid D χ t) (d₂ : b₂.Valid D χ t)
    (hw : radius n ≤ b.w) (hk : b.j+1=k) (hw₂ : b₂.w=b.w) (hk₂ : b₂.j+1=2*k)
    {u : ℝ} (hu : 0 < u) (hp : Measurable p) (hχ : χ.real univ≤1)
    (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (p z) ∧ Moving.eligible b₂ (t z) 0 (p z))
    (hpv : ∀ᵐ z ∂χ, s.cutoff ≤ (p z:ℝ) ∧ p z < 1)
    (hEnd : Endpoint χ p 1) (hDom : χ.map p ≤ ENNReal.ofReal s.marginal • freeMeasure D)
    (hdata : ∀ᵐ z ∂χ, t z ∈ freeSupport D ∧ p z ∈ freeSupport D ∧
      replicaMoment D (t z) b.w (2*k) ≤ s.side k ∧
      ∀ q ∈ ({t z,p z} : Finset Level),
        replicaMoment D q 1 8 ≤ s.eighth d/(clockMass D.N D.β D.ρ)^2)
    (hPaid : primary b u ≤ Sides.price d s.budgetOrder ∧ primary b₂ u ≤ Sides.price d s.budgetOrder ∧
      secondary b u ≤ s.β^2/clockMass D.N D.β D.ρ ∧ secondary b₂ u ≤ s.β^2/clockMass D.N D.β D.ρ)
    (hFour : rankFourthIntegral D (fun _ => 1) ≤ s.fourth/clockMass D.N D.β D.ρ)
    (hTrace : let M := clockMass D.N D.β D.ρ
      let F := fun z => (Path.law D)[Path.sidePair D (t z) b.w (2*k)|Path.past D (min (p z) (t z))]
      Majorant χ (fun z => ∫ ω, pairProjection D (p z) (t z) b.w k ω*V D (p z) ω ∂Path.law D) (s.trace d/M) ∧
      Majorant χ (fun z => ∫ ω, F z ω*V D (p z) ω ∂Path.law D) (s.trace d/M) ∧
      Majorant χ (fun z => ∫ ω, F z ω*V D (min (p z) (t z)) ω ∂Path.law D) (2*(s.trace d/M)))
    (hStem : ∀ᵐ z ∂χ, StemBudget D (p z) (t z) b.w k
      (√(weightedJ D (p z) (t z) b.w k)*(s.stemPrice k/√(clockMass D.N D.β D.ρ)))) :
    Majorant χ (fun z => weightedJ D (p z) (t z) b.w k) (s.total d k/clockMass D.N D.β D.ρ) := by
  classical
  let M := clockMass D.N D.β D.ρ
  let T := s.marginal*s.longitudinal
  let P := s.side k
  let G := s.eighth d/M^2
  let U := s.trace d
  let R := √P
  let B := Sides.price d s.budgetOrder
  let Y := rankedThermalCharge D b u P G (fun _ => 1) (χ.real univ)
  have hN₀ : 2 ≤ D.N := hN.symm ▸ hn
  have hn₀ : 0 < n := by omega
  have hn₁ : 0 < n-1 := by omega
  have hN₁ : D.N=n-1+1 := by omega
  have hM : 0 < M := clockMass_pos D geom.time.1
  have hW : 0 < b.w := (radius_pos hn₀).trans_le hw
  have hP : 0 ≤ P := by unfold P SignedWeightedScales.side; positivity [h.moments]
  have hU : 0 ≤ U := by unfold U SignedWeightedScales.trace; positivity [Sides.price_pos d s.traceOrder]
  have hT : 0 ≤ T := mul_nonneg h.marginal.le h.longitudinal.le
  have hG : 0 ≤ s.eighth d := by unfold SignedWeightedScales.eighth; positivity [h.moments,Sides.price_pos d 16]
  have hSite := signed_restoration_prices D hn hN hβ hρ hr hw hP k
  have hm : χ.real univ ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,hχ⟩
  have hp' : ∀ᵐ z ∂χ, p z ∈ cutoffBand s.cutoff := hpv.mono fun _ hz => hz.1
  obtain ⟨ht,hj⟩ := signedThermal_unary_mark_price D hN₀ geom p hp hp' h.marginal.le hDom
  have hTV : Majorant χ (fun z => ∫ ω, V D (p z) ω ∂Path.law D) (T/M) := ht.enlarge (le_of_eq (by unfold M T; ring))
  have hTJ : Majorant χ (fun z => SKUpper.longitudinal D (p z)) (T/M) := hj.enlarge (le_of_eq (by unfold M T; ring))
  have hAD := detachedPrice_majorant D hN₀ geom.time.1 (fun z => min (p z) (t z)) t p b.w k
    hTJ hTrace.2.2 hTrace.2.1
  have hDet : Majorant χ (fun z => detachedPrice D (min (p z) (t z)) (t z) (p z) b.w k) (s.detached d/M) := by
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
    unfold SignedWeightedScales.jointHeat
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
  have hFour₀ : 0 ≤ rankFourthIntegral D (fun _ => 1) := by
    unfold rankFourthIntegral fourthReplica
    simp only [inv_one,one_mul]
    exact integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  have hY₀ : 0 ≤ Y := rankedCharge_unit_nonneg D b u P G d₁ hu hW hP
  have hY : Y ≤ s.ranked d k/M := rankedThermalCharge_rate D b u P G (fun _ => 1)
    hM hP hm hG le_rfl (hk.symm ▸ hSite.2.2.2.1) hRest hPaid.1
    (Sides.price_pos _ _).le (weightedSite_primary_nonneg d₁ hu) hFour hFour₀
    (weightedSite_secondary_nonneg d₁ hu) hPaid.2.2.1 hLoc
  have hD : 0 ≤ s.detached d := by unfold SignedWeightedScales.detached; positivity
  have hS : 0 ≤ s.stemPrice k := by unfold SignedWeightedScales.stemPrice; positivity [h.stem]
  obtain ⟨hErr,hSl⟩ := rankPairCost_rates D (n-1) b hW hM (by norm_num : (0:ℝ) ≤ 2) hm
    (Real.sqrt_nonneg P) hY₀ (div_nonneg hT hM.le) (div_nonneg hT hM.le) (div_nonneg hU hM.le)
    (div_nonneg hD hM.le) (div_nonneg hS (Real.sqrt_nonneg _)) hHeat (hk.symm ▸ hSite.2.1)
    le_rfl le_rfl le_rfl hSite.2.2.1 hY le_rfl le_rfl ⟨geom.clock.2.1.le,geom.alpha⟩ (hk.symm ▸ hSite.2.2.2.2)
  have hE : 0 ≤ s.error d k := by
    unfold SignedWeightedScales.error weightedRankErrorConstant SignedWeightedScales.jointHeat
      jointRemainderFactor SKRow.Schedule.partitionLoss signedRestoreConstant restorationFactor
    positivity
  have hL : 0 ≤ s.slope d k := by
    unfold SignedWeightedScales.slope weightedRankSlopeConstant SignedWeightedScales.jointHeat
      jointRemainderFactor SKRow.Schedule.partitionLoss
    positivity
  obtain ⟨F,hF,ha,hb⟩ := geom.variation
  have hGap : ∀ᵐ z ∂χ, s.cutoff ≤ (p z:ℝ) ∧ s.gap*(p z:ℝ)^2 ≤ 1-incidentVariance D*
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D (p z)) (cdf D (p z)) :=
    hpv.mono fun z hz => ⟨hz.1,geom.gap (p z) hz.1⟩
  have hSpan : ∀ᵐ z ∂χ, ∀ q : Level, p z ≤ q →
      (varianceMap D q:ℝ)-(varianceMap D (p z):ℝ) ≤ 4*((q:ℝ)-(p z:ℝ)+ε) :=
    .of_forall fun z => geom.span (p z)
  have hData' : ∀ᵐ z ∂χ, t z ∈ freeSupport D ∧ p z ∈ freeSupport D ∧
      replicaMoment D (t z) b.w (2*(b.j+1)) ≤ P ∧
      ∀ q ∈ ({t z,p z} : Finset Level), replicaMoment D q 1 8 ≤ G := by rwa [hk]
  have hK : b₂.j+1=2*(b.j+1) := hk₂.trans (congrArg (fun i : ℕ => 2*i) hk.symm)
  rw [hk] at hErr hSl
  have hResult := actual_ranked_weighted_thermal D hn₁ hN₁ geom.time geom.clock geom.atomless
    (thermalRankTest_unit D) d₁ d₂ hW hSite.1 hw₂ hK hu hp hχ hCut (.of_forall fun _ => ⟨rfl,rfl⟩)
    h.cutoff h.gap h.cdfLower h.cdfUpper hP hT hT hU (Real.sqrt_nonneg P) hS
    (Sides.price_pos _ _).le (sq_nonneg _) h.variation.le le_rfl
    h.longitudinal.le h.score.le (by norm_num : (0:ℝ) < 1) hE hL hε
    geom.alpha geom.speed hF hEnd (hpv.mono fun _ hz => hz.2) hGap hSpan geom.absorb geom.mass geom.cdf ha hb hData'
    ⟨geom.longitudinal,geom.score,hPaid.2.1,hPaid.2.2.2,hTV,hTJ,hk.symm ▸ hTrace.1,hk.symm ▸ hR,
      hk.symm ▸ hDet,hk.symm ▸ hStem,hErr,hSl⟩
  simpa only [hk,SignedWeightedScales.total] using hResult

end
end SKSharp.Energy
