module
public import EnergyThermalSignedReceiver
public import EnergyThermalSignedMark
public import EnergyStemSigned
public import LowerGlobalFourth

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Spine SKSharp.Path SKSharp.Moving SKSharp.LowerFork
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

lemma signedStage_good {r u W : ℝ} {d : ℕ} {Good : ℝ → ℝ → Prop}
    (hStage : Sides.Stage r d u W) (h₀ : Good 0 r)
    (h₁ : ∀ i ≤ d, ∀ a ∈ Icc (0:ℝ) (2*shift r i), Good a (LowerFork.width r i)) :
    Good u W := by
  rcases hStage with ⟨rfl,rfl⟩|⟨i,hi,hu,rfl⟩
  · exact h₀
  · exact h₁ i hi u hu

lemma signedStage_shift_le {r u W : ℝ} {d : ℕ} (hr : 0 ≤ r)
    (h : Sides.Stage r d u W) : u ≤ 2*shift r d := by
  rcases h with ⟨rfl,_⟩|⟨i,hi,hu,_⟩
  · exact mul_nonneg (by norm_num) (shift_nonneg hr d)
  · exact hu.2.trans (mul_le_mul_of_nonneg_left (shift_mono_public hr hi) (by norm_num))

lemma signedStage_secondary_rate {n : ℕ} (hn : 0 < n)
    {D : Trial} {β : ℝ} (hN : D.N=n) (hβ : D.β=β) (hρ : D.ρ=radius n^2)
    (d : ℕ) {E : ℝ} (hE : E ≤ radius n^(4*((d:ℝ)+1))) :
    E ≤ β^2/clockMass D.N D.β D.ρ := by
  have hr := radius_pos hn
  have hβ₀ : 0 < β := hβ ▸ D.positiveBeta
  rw [signed_clockMass_eq hn hN hβ hρ,show β^2/(β^2/radius n^3)=radius n^3 by
    field_simp [hβ₀.ne',hr.ne']]
  refine hE.trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hr (radius_le hn) (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) d])

lemma signedStage_eighth_rate {D : Trial} {n d : ℕ} (hn : 0 < n) (s : SignedWeightedScales)
    (hN : D.N=n) (hβ : D.β=s.β) (hρ : D.ρ=radius n^2) (p : Level)
    (h : replicaMoment D p 1 8 ≤ (s.moments*(8:ℝ)^7*Sides.price d 16)^8*radius n^8) :
    replicaMoment D p 1 8 ≤ s.eighth d/(clockMass D.N D.β D.ρ)^2 := by
  let r := radius n
  have hr := radius_pos hn
  have hβ₀ : 0 < s.β := hβ ▸ D.positiveBeta
  have he : s.eighth d/(clockMass D.N D.β D.ρ)^2 =
      (s.moments*(8:ℝ)^7*Sides.price d 16)^8*r^6 := by
    rw [signed_clockMass_eq hn hN hβ hρ]
    unfold SignedWeightedScales.eighth
    change (s.moments*(8:ℝ)^7*Sides.price d 16)^8*s.β^4/(s.β^2/r^3)^2 = _
    field_simp [hβ₀.ne',hr.ne']
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le (radius_le hn) (by norm_num)) (by positivity))

lemma signedStage_fourth_rate {D : Trial} {n : ℕ} (hn : 0 < n) {β C A : ℝ}
    (hN : D.N=n) (hβ : D.β=β) (hρ : D.ρ=radius n^2) (hC : 0 ≤ C)
    (hDef : defect D ≤ A*(radius n)^2)
    (h : (∫ q, ∫ z, centeredOverlap D q z^4 ∂replicaLaw D q ∂freeMeasure D) ≤
      C*(radius n*defect D+radius n^20)) :
    rankFourthIntegral D (fun _ => 1) ≤ C*(A+1)*β^2/clockMass D.N D.β D.ρ := by
  let r := radius n
  have hr := radius_pos hn
  have hβ₀ : 0 < β := hβ ▸ D.positiveBeta
  have he : C*(A+1)*β^2/clockMass D.N D.β D.ρ = C*(A+1)*r^3 := by
    rw [signed_clockMass_eq hn hN hβ hρ]
    change C*(A+1)*β^2/(β^2/r^3) = _
    field_simp [hβ₀.ne',hr.ne']
  unfold rankFourthIntegral fourthReplica
  simp only [inv_one,one_mul]
  rw [he]
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hDef hr.le)
    (pow_le_pow_of_le_one hr.le (radius_le hn) (by norm_num : 3 ≤ (20:ℕ)))) hC).trans_eq ?_)
  unfold r
  ring

lemma signedStage_stem_rate (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (s : SignedWeightedScales) (h : s.Positive) (p q : Level) (w : ℝ) (k : ℕ)
    (hR : replicaMoment D q w k ≤ √(s.side k))
    (hs : let M := clockMass D.N D.β D.ρ
      let H := (Path.law D)[Path.sidePair D q w k|Path.past D (min p q)]
      let Jp := ∫ ω, H ω*Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D
      let R₀ := ∫ ω, Path.sidePair D q w k ω ∂Path.law D
      StemBudget D p q w k
        (√Jp/√M*(s.stem*√(4+4*R₀)+2*s.stem*√(4320*√(s.side k)/s.stemCdf^2)))) :
    StemBudget D p q w k
      (√(weightedJ D p q w k)*(s.stemPrice k/√(clockMass D.N D.β D.ρ))) := by
  dsimp only at hs
  have hJ : weightedJ D p q w k =
      ∫ ω, (Path.law D)[Path.sidePair D q w k|Path.past D (min p q)] ω*
        Path.covarianceForm D p (Path.x D p ω) ω ∂Path.law D :=
    integral_congr_ae ((pairProjection_eq_cut D hN ht p q w k).mono fun ω hω =>
      congrArg (fun z : ℝ => z*Path.covarianceForm D p (Path.x D p ω) ω) hω)
  rw [← hJ,sidePair_integral_eq_replicaMoment D hN ht] at hs
  obtain ⟨B,hi,hB,hz⟩ := hs
  refine ⟨B,hi,hB.trans ?_,hz⟩
  unfold SignedWeightedScales.stemPrice
  have hFirst : s.stem*√(4+4*replicaMoment D q w k) ≤ s.stem*√(4+4*√(s.side k)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR (by norm_num)))) h.stem.le
  exact (mul_le_mul_of_nonneg_left (add_le_add hFirst le_rfl) (by positivity)).trans_eq (by ring)

end
end SKSharp.Energy
