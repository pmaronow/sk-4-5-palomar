module
public import EnergyThermalWeightedNumbers
public import EnergyThermalSideInput
public import EnergyThermalImageVariation

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [MeasurableSpace X] {χ : Measure X} [IsFiniteMeasure χ]

omit [IsFiniteMeasure χ] in
theorem sideWeight_enlarge {D : Trial} {H : X → Path.Point D → ℝ} {C E C' E' : ℝ}
    (h : Weight (Path.law D) χ H C E) (hc : C ≤ C') (he : E ≤ E') :
    Weight (Path.law D) χ H C' E' := by
  refine ⟨h.main.trans hc,h.error.trans he,h.bounded,fun hz => (h.fixed hz).enlarge ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right hc hz.nonneg) (mul_le_mul_of_nonneg_right he hz.pos.le)

def weightedThermalConstant (β v d A C P T Cw Ew K R Q S e E L : ℝ) : ℝ :=
  2*((E+β^2*weightedThermalEConstant β v A C (√P) T)/(d*v^2)+
    ((L+β^2*weightedThermalLConstant β Cw Ew K R Q S e)/(d*v^2))^2)+1

theorem actual_ranked_weighted_thermal (D : Trial) {n : ℕ}
    (hn : 0 < n) (hN : D.N=n+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hAtom : ∀ q, freeMeasure D {q} = 0)
    {s t : X → Level} {c g : Level → ℝ} {K₀ L₀ : ℝ} (rank : RankTest D c g K₀ L₀)
    {b b₂ : Budget} (d₁ : b.Valid D χ t) (d₂ : b₂.Valid D χ t)
    (hw : 0 < b.w) (he : siteStep n b.w ≤ 1) (hw₂ : b₂.w = b.w) (hj₂ : b₂.j+1=2*(b.j+1))
    {u : ℝ} (hu : 0 < u) (hs : Measurable s) (hχ : χ.real univ ≤ 1)
    (hCut : ∀ᵐ z ∂χ, Moving.eligible b (t z) 0 (s z) ∧ Moving.eligible b₂ (t z) 0 (s z))
    (hBase : ∀ᵐ z ∂χ, g (t z)=0 ∧ g (s z)=0)
    {β v d A C P G T J V₁ R₀ A₀ S₀ Cw Ew K R Q S e E L ε : ℝ} {F : StieltjesFunction Level}
    (hv : 0 < v) (hd : 0 < d) (hA : 0 < A) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hT₀ : 0 ≤ T) (hJ₀ : 0 ≤ J) (hV₀ : 0 ≤ V₁) (hR₀ : 0 ≤ R₀) (hS₀ : 0 ≤ S₀)
    (hCw : 0 ≤ Cw) (hEw : 0 ≤ Ew) (hK : 0 ≤ K) (hR : 1 ≤ R)
    (hQ₀ : 0 ≤ Q) (hS : 0 ≤ S) (he₀ : 0 < e) (hE : 0 ≤ E) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hα : incidentVariance D ≤ β^2) (hβ : (thermalBeta D)^2 ≤ β^2)
    (hF : F.measure.real univ ≤ 1) (hEnd : Endpoint χ s R)
    (hp : ∀ᵐ z ∂χ, s z < 1)
    (hGap : ∀ᵐ z ∂χ, v ≤ (s z:ℝ) ∧ d*(s z:ℝ)^2 ≤ 1-incidentVariance D*
      scalarDiagonalCoefficient (thermalBeta D) (imageProfile D) (varianceMap D (s z)) (cdf D (s z)))
    (hSpan : ∀ᵐ z ∂χ, ∀ q : Level, s z ≤ q →
      (varianceMap D q:ℝ)-(varianceMap D (s z):ℝ) ≤ 4*((q:ℝ)-(s z:ℝ)+ε))
    (hAbs : incidentVariance D*(4*(thermalBeta D)^2*ε) ≤ d*v^2/4)
    (hν : CutoffMassBound (freeMeasure D) v C)
    (hCDF : ∀ q ∈ Icc (v/2) 1, A*q ≤ cdf D q)
    (ha : ∀ p : Level, Moving.Change F K (fun q => laterScalarWeight D (thermalBeta D) p (max p q)))
    (hb : ∀ p q : Level, p ≤ q →
      Moving.Change F K (fun r => twigScalarWeight D (thermalBeta D) p q (max q r)))
    (hdata : ∀ᵐ z ∂χ, t z ∈ freeSupport D ∧ s z ∈ freeSupport D ∧
      replicaMoment D (t z) b.w (2*(b.j+1)) ≤ P ∧
      ∀ v ∈ ({t z,s z} : Finset Level), replicaMoment D v 1 8 ≤ G)
    (paid : let M := clockMass D.N D.β D.ρ
      (∫ q in cutoffBand v, SKUpper.longitudinal D q ∂freeMeasure D) ≤ Q/M ∧
      (∫ q in cutoffBand v, Moving.scoreRate D q ∂freeMeasure D) ≤ S/M ∧
      primary b₂ u ≤ Cw ∧ secondary b₂ u ≤ Ew/M ∧
      Majorant χ (fun z => ∫ ω, V D (s z) ω ∂Path.law D) (T/M) ∧
      Majorant χ (fun z => SKUpper.longitudinal D (s z)) (J/M) ∧
      Majorant χ (fun z => ∫ ω, pairProjection D (s z) (t z) b.w (b.j+1) ω*V D (s z) ω ∂Path.law D) (V₁/M) ∧
      Majorant χ (fun z => replicaMoment D (t z) b.w (b.j+1)) R₀ ∧
      Majorant χ (fun z => detachedPrice D (min (s z) (t z)) (t z) (s z) b.w (b.j+1)) (A₀/M) ∧
      (∀ᵐ z ∂χ, StemBudget D (s z) (t z) b.w (b.j+1)
        (√(weightedJ D (s z) (t z) b.w (b.j+1))*(S₀/√M))) ∧
      let m := χ.real univ
      let Y := rankedThermalCharge D b u P G c m
      rankPairError D n b L₀ m (T/M) (J/M) (V₁/M) R₀ Y (A₀/M) ≤ E/M ∧
      rankPairSlope D n b L₀ m Y (S₀/√M) ≤ L/√M) :
    Moving.Majorant χ (fun z => weightedJ D (s z) (t z) b.w (b.j+1))
      (weightedThermalConstant β v d A C P V₁ Cw Ew K R Q S e E L/clockMass D.N D.β D.ρ) := by
  let M := clockMass D.N D.β D.ρ
  let α := incidentVariance D
  let β' := thermalBeta D
  let U := thermalWeightedInteriorE D v A C (√P) (V₁/M)
  let W := thermalWeightedInteriorL D v Cw (Ew/M) K R (Q/M) (e/M)
  let U₀ := weightedThermalEConstant β v A C (√P) V₁
  let W₀ := weightedThermalLConstant β Cw Ew K R Q S e
  have hN₀ : 2 ≤ D.N := by rw [hN]; omega
  have hM := clockMass_pos D ht.1
  have hα₀ : 0 ≤ α := clock.2.1.le
  have hQ := paid.1
  have hScore := paid.2.1
  have hWeight := sideWeight_enlarge (projectedSidePair_weight D hN₀ ht.1 t s b.w (b.j+1) d₂ hw₂ hj₂ hu
    (hCut.mono fun _ h => h.2)) paid.2.2.1 paid.2.2.2.1
  have htr := paid.2.2.2.2.1
  have hj := paid.2.2.2.2.2.1
  have hvw := paid.2.2.2.2.2.2.1
  have hRr := paid.2.2.2.2.2.2.2.1
  have hAd := paid.2.2.2.2.2.2.2.2.1
  have hStem := paid.2.2.2.2.2.2.2.2.2.1
  have hErr := paid.2.2.2.2.2.2.2.2.2.2.1
  have hSl := paid.2.2.2.2.2.2.2.2.2.2.2
  have hB₂ : ∀ᵐ z ∂χ, (∫ ω, Path.sidePair D (t z) b.w (2*(b.j+1)) ω ∂Path.law D) ≤ (√P)^2 := by
    filter_upwards [hdata] with z hz
    rw [sidePair_integral_eq_replicaMoment D hN₀ ht.1,Real.sq_sqrt hP]
    exact hz.2.2.1
  have hComp (I : ℝ) (hI : 0 ≤ I) (h : Majorant χ (fun z => weightedJ D (s z) (t z) b.w (b.j+1)) I) :
      Majorant χ (fun z => |weightedJ D (s z) (t z) b.w (b.j+1) -
        α/2*prefixRun D clock ht.1 (s z) (t z) b.w (b.j+1)|) (E/M+(L/√M)*√I) := by
    have hh := actualWeightedRankResponse D hn hN ht clock hAtom rank hBase d₁ hw he hu hs
      (hCut.mono fun _ h => h.1) hP (div_nonneg hT₀ hM.le) (div_nonneg hJ₀ hM.le)
      (div_nonneg hV₀ hM.le) hR₀ (div_nonneg hS₀ (Real.sqrt_nonneg _)) hI hdata htr hj hvw h hRr hAd hStem
    exact hh.enlarge (add_le_add hErr (mul_le_mul_of_nonneg_right hSl (Real.sqrt_nonneg _)))
  have hf := actual_weighted_thermal_of_span D hN₀ ht.1 clock hAtom s t b.w (b.j+1)
    hv hd hA hC (Real.sqrt_nonneg _) (div_nonneg hV₀ hM.le) hχ hF hK hR (div_pos he₀ hM)
    (one_div_pos.mpr hM) hEnd (div_nonneg hE hM.le) hp hGap hε hSpan hAbs hν hCDF hQ hB₂
    hvw hWeight (.of_forall fun z => ha (s z)) (.of_forall fun z => hb (s z)) hComp
  obtain ⟨hU,hW⟩ := weightedThermalInterior_rates D ht.1 hβ hv hA hC (Real.sqrt_nonneg _) hV₀
    hCw hEw hK (zero_le_one.trans hR) hQ₀ hS he₀.le hScore
  have hU' : 0 ≤ U := by unfold U thermalWeightedInteriorE scalarFieldSquareConstant; positivity
  have hW' : 0 ≤ W := by unfold W thermalWeightedInteriorL weightedResidualCoeff; positivity [signedTripleConstant_nonneg β']
  have hW₀ : 0 ≤ W₀ := by unfold W₀ weightedThermalLConstant; positivity [signedTripleConstant_nonneg β]
  have h1 := mul_le_mul hα hU hU' (sq_nonneg β)
  have h2 := mul_le_mul hα hW hW' (sq_nonneg β)
  have hD : 0 ≤ d*v^2 := by positivity
  refine hf.enlarge ?_
  change 2*((E/M+α*U)/(d*v^2)+((L/√M+α*W)/(d*v^2))^2)+1/M ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (add_le_add le_rfl h1) hD)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (add_le_add le_rfl h2) hD) 2))
    (by norm_num)) le_rfl).trans ?_
  exact weightedThermalAbsorption_rates hM hv hd (sq_nonneg β) le_rfl le_rfl hW₀
    (div_nonneg hL (Real.sqrt_nonneg _))

end
end SKSharp.Energy
