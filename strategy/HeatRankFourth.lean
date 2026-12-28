module
public import WeakClock
public import HeatRankPaid
public import HeatUnweightedBirth

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree ChoiceChart MarkedNames Cavity
open SKSharp.Heat.CompactRow

variable (D : Trial) {n : ℕ} {O : Type} [Fintype O]

set_option maxHeartbeats 1200000 in
theorem jointThermal_ranked_price (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) (T : CompactTree (Name O))
    (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    (hSize : T.size≤8) (hLeaf : T.leafCount≤6)
    {a b : O} (hab : a≠b) (hO : ¬T.shareLeaf (Sum.inl a) (Sum.inl b))
    {t p : Level} (ht : T.sharedLevel (Sum.inl a) (Sum.inl b)=t) (hLevels : T.forkNodes⊆({t,p}:Finset Level))
    (hFt : t∈freeSupport D) (hFp : p∈freeSupport D)
    {c : Level → ℝ} (hc : Continuous c) (hc₀ : ∀ q,1≤c q)
    {w : ℝ} (hw : 0<w) (m : ℕ) {P J : ℝ} (hP : replicaMoment D t w (2*m)≤P)
    (hJ : ∀ v∈({t,p}:Finset Level), prescribedCharge D m v J) :
    let Q := ofTrial D hn hρ clock
    let H := localOldRestPower Q t w m a b
    Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) H c T≤
      20480000*rankedPaid D hρ.1 t p w m P J (fun q => (c q)⁻¹) := by
  intro Q H
  let v := CompactWeights.ofFree D.s (freeMeasure D)
  let C := ∑ z : O → Configuration n, |H z|
  have hC (z : O → Configuration n) : |H z|≤C := Finset.single_le_sum (fun x _ => abs_nonneg (H x)) (Finset.mem_univ z)
  have hC₀ : 0≤C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hH (z : O → Configuration n) : 0≤H z := by unfold H localOldRestPower; positivity
  have hD : 2≤D.N := by rw [hN]; omega
  have hP₀ : 0≤P := (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _).trans hP
  let r (q : Level) := (c q)⁻¹
  have hr : Measurable r := hc.measurable.inv
  have hr₀ (q : Level) : 0≤r q := inv_nonneg.mpr (zero_le_one.trans (hc₀ q))
  have hr₁ (q : Level) : r q≤1 := inv_le_one_of_one_le₀ (hc₀ q)
  let E := rankedPaid D hρ.1 t p w m P J r
  have hE : 0≤E := rankedPaid_nonneg D hD hρ.1 t p hw m hP₀ J hr hr₀ hr₁
  have hp := paidSingletonEnvelope_price_data D hD hρ.1 t p w m P J hr hr₀ hr₁
  have hNsize : (T.size:ℝ)≤8 := by exact_mod_cast hSize
  have hTsize : 4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2≤25600 := by
    have hA := pow_le_pow_left₀ (show (0:ℝ)≤T.size by positivity) hNsize 2
    have hB := pow_le_pow_left₀ (show (0:ℝ)≤(T.size:ℝ)+2 by positivity) (add_le_add_left hNsize 2) 2
    nlinarith only [mul_le_mul hA hB (sq_nonneg _) (by positivity)]
  have hPrice (i : ℕ) : Q.singleRankFourth D.profile.val v H r T i≤25600*E := by
    have h := trialRanked_birth_price D hn hN hρ clock hν T hT ho hLive hab hO ht hLevels hFt hFp i r hr₀ hr₁ hw m hP hJ hp.1 hp.2.1
    rw [hp.2.2] at h
    exact h.trans (mul_le_mul_of_nonneg_right hTsize hE)
  have hDummy := Q.rankedFourth_single_retain D.profile.val D.profile.property hν H hH hC₀ hC hc hc₀ T hT ho hLive hLeaf
  refine hDummy.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hPrice i) (by norm_num : (0:ℝ)≤400)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
  ring

def unweightedRankPaid (J : ℝ) (r : Level → ℝ) : ℝ :=
  let ν := freeMeasure D
  restMultiplier D 0*((1+ν.real univ)^2*localBirthBudget D 1 0 1 J+
    10*(1+ν.real univ)*paidFourthIntegral D r)

theorem rankedPaid_zero (hD : 2≤D.N) (hρ : 0<D.ρ) (t p : Level) (J : ℝ) (r : Level → ℝ) :
    rankedPaid D hρ t p 1 0 1 J r=unweightedRankPaid D J r := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  unfold rankedPaid unweightedRankPaid
  dsimp only
  simp_rw [farEnvelope_zero D hD hρ t p _ _ 1]
  have hNorm (q : Level) : r q*(5*fourthReplica D q)=5*(r q*fourthReplica D q) := by ring
  simp_rw [hNorm]
  rw [show (∫ q,∫ _s : Level, 5*(r q*fourthReplica D q) ∂ν ∂ν)
      =ν.real univ*5*(∫ q,r q*fourthReplica D q ∂ν) from by
        simp_rw [integral_const,smul_eq_mul,←mul_assoc]
        simpa only [mul_assoc] using (integral_const_mul (μ := ν) (ν.real univ*5) (fun q : Level => r q*fourthReplica D q)),integral_const_mul]
  unfold paidFourthIntegral ν
  ring

end
end SKSharp.Heat.Spine
