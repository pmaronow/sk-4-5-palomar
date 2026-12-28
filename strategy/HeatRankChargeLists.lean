module
public import WeakClock
public import HeatRankFourth
public import HeatRankThermalLists

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree ChoiceChart MarkedNames Cavity Spine
open SKSharp.Heat.CompactRow

variable (D : Trial) {n : ℕ} {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]

def rankedThermalCharge (b : Budget) (u P J : ℝ) (c : Level → ℝ) (mass : ℝ) : ℝ :=
  20480000*(restMultiplier D (b.j+1)*((1+(freeMeasure D).real univ)^2*localBirthBudget D b.w (b.j+1) P J*mass+
    20*(primary b u*rankFourthIntegral D c+16*secondary b u)))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem six_rank_heat_charge (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    {q p : Y → Level} {b : Budget} (d : b.Valid D χ q) (hw : 0<b.w)
    {u : ℝ} (hu : 0<u) (hp : Measurable p) (hCut : ∀ᵐ z ∂χ, Moving.eligible b (q z) 0 (p z))
    {P : ℝ} (hP₀ : 0≤P) (J : ℝ)
    {c : Level → ℝ} (hc : Continuous c) (hc₀ : ∀ z,1≤c z)
    (hdata : ∀ᵐ z ∂χ, q z∈freeSupport D ∧ p z∈freeSupport D ∧
      replicaMoment D (q z) b.w (2*(b.j+1))≤P ∧
      ∀ v∈({q z,p z}:Finset Level), replicaMoment D v 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D))
      (sideHeatWeight D (q z) b.w (b.j+1)) c (sideTree firstFour 4 5 (p z) (q z)))
      (rankedThermalCharge D b u P J c (χ.real univ)) := by
  intro Q
  let r (q : Level) := (c q)⁻¹
  have hr : Measurable r := hc.measurable.inv
  have hr₀ (q : Level) : 0≤r q := inv_nonneg.mpr (zero_le_one.trans (hc₀ q))
  have hr₁ (q : Level) : r q≤1 := inv_le_one_of_one_le₀ (hc₀ q)
  refine ((rankedPaid_majorant D hρ.1 d hw hu d.localEstimates.hh d.localEstimates.hm hp hCut hP₀ J hr hr₀ hr₁).scale
     (show (0:ℝ)≤20480000 by norm_num)).mono ?_
  filter_upwards [hdata] with z hz
  rw [sideHeatWeight_eq D hn hN hρ clock (q z) hz.1]
  obtain ⟨hs,ht,hL⟩ := nativeSideGeometry (p z) (q z)
  exact jointThermal_ranked_price D hn hN hρ clock hν _ (six_names (p z) (q z))
    (chart_ordered ..) (chart_occupied ..) (side_size ..) ((chart_size ..).le)
    (by decide : (4:Fin 6)≠5) hs ht hL hz.1 hz.2.1 hc hc₀ hw (b.j+1) hz.2.2.1 (J := J) (fun x hx => Or.inl (hz.2.2.2 x hx))

set_option maxHeartbeats 1300000 in
theorem four_rank_heat_charge (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    {p : Y → Level} (J : ℝ) {c : Level → ℝ} (hc : Continuous c) (hc₀ : ∀ z,1≤c z)
    (hdata : ∀ᵐ z ∂χ, p z∈freeSupport D ∧ replicaMoment D (p z) 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) (fun _ => 1) c
      (starTree (id : Fin 4 → Fin 4) (p z)))
      (20480000*unweightedRankPaid D J (fun q => (c q)⁻¹)*χ.real univ) := by
  intro Q
  have hD : 2≤D.N := by rw [hN]; omega
  let r (q : Level) := (c q)⁻¹
  have hr : Measurable r := hc.measurable.inv
  have hr₀ (q : Level) : 0≤r q := inv_nonneg.mpr (zero_le_one.trans (hc₀ q))
  have hr₁ (q : Level) : r q≤1 := inv_le_one_of_one_le₀ (hc₀ q)
  let P := 20480000*unweightedRankPaid D J r
  have hP : 0≤P := by
    have h := rankedPaid_nonneg D hD hρ.1 (0:Level) 0 (show 0<(1:ℝ) by norm_num) 0 zero_le_one J hr hr₀ hr₁
    rw [rankedPaid_zero D hD hρ.1] at h
    exact mul_nonneg (by norm_num) h
  refine ⟨fun _ => P,integrable_const P,by rw [integral_const,smul_eq_mul,mul_comm],?_⟩
  filter_upwards [hdata] with z hz
  refine ⟨hP,?_⟩
  obtain ⟨hs,ht,hL,hLive⟩ := nativeStarGeometry (p z)
  let _ : IsProbabilityMeasure (replicaLaw D (p z)) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have H := jointThermal_ranked_price D hn hN hρ clock hν _ (four_names (p z)) (star_ordered id (p z)) hLive
    (by decide : 5≤8) (by decide : 4≤6) (by decide : (0:Fin 4)≠1) hs ht hL hz.1 hz.1 hc hc₀ (show 0<(1:ℝ) by norm_num)
      0 (show replicaMoment D (p z) 1 (2*0)≤1 by
        unfold replicaMoment
        simp only [mul_zero,pow_zero,integral_const,probReal_univ,one_smul,le_refl])
      (J := J) (by
        intro x hx
        have hx' : x=p z := by simpa using hx
        exact Or.inl (hx'.symm ▸ hz.2))
  rw [rankedPaid_zero D hD hρ.1] at H
  have he : localOldRestPower Q (p z) 1 0 (0:Fin 4) 1=(fun _ => 1) := funext fun _ => pow_zero _
  change Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) (localOldRestPower Q (p z) 1 0 (0:Fin 4) 1) c
    (starTree id (p z))≤P at H
  rw [he] at H
  exact H

end
end SKSharp.Heat.Sites
