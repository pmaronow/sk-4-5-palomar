module
public import WeakClock
public import HeatJointBirthPrice
public import HeatUnweightedBirth
public import HeatThermalGeometry
public import HeatIntegratedThermal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree ChoiceChart MarkedNames Cavity Spine
open SKSharp.Heat.CompactRow SpinGlass.Targets

variable (D : Trial) {n : ℕ} {Y : Type*} [MeasurableSpace Y]

def sideHeatWeight (q : Level) (w : ℝ) (m : ℕ) (σ : Fin 6 → Configuration n) : ℝ :=
  overlapPower (expectedSelfOverlap D q) w m (σ 4,σ 5)

theorem sideHeatWeight_nonneg (q : Level) (w : ℝ) (m : ℕ) (σ : Fin 6 → Configuration n) :
    0 ≤ sideHeatWeight D q w m σ := by unfold sideHeatWeight overlapPower; positivity

theorem sideHeatWeight_bound (hn : 0<n) (q : Level) (w : ℝ) (m : ℕ) (σ : Fin 6 → Configuration n) :
    |sideHeatWeight D q w m σ|≤(2/|w|)^m := by
  rw [abs_of_nonneg (sideHeatWeight_nonneg D q w m σ)]
  unfold sideHeatWeight overlapPower
  rw [abs_div]
  apply pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (abs_nonneg w)) _
  have h := abs_sub (overlap n (σ 4) (σ 5)) (expectedSelfOverlap D q)
  exact h.trans ((add_le_add (abs_overlap_le_one hn _ _)
    ((abs_of_nonneg (mean01 D q).1).trans_le (mean01 D q).2)).trans_eq (by norm_num))

theorem sideHeatWeight_eq (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (q : Level) (hq : q∈freeSupport D) (w : ℝ) (m : ℕ) :
    sideHeatWeight (n := n) D q w m=localOldRestPower (ofTrial D hn hρ clock) q w m (4:Fin 6) 5 := by
  have hc := (clock.2.2.2.2.2.2.2.2.2.2.1 q hq).1
  have hCenter : (ofTrial D hn hρ clock).center (q:ℝ)=expectedSelfOverlap D q :=
    (ofTrial_center D hn hN hρ clock q).trans hc
  funext σ
  unfold sideHeatWeight overlapPower localOldRestPower
  rw [hCenter]

variable {χ : Measure Y} [IsFiniteMeasure χ]

def weightedThermalCharge (b : Budget) (u P J : ℝ) (mass : ℝ) : ℝ :=
  20480000*(restMultiplier D (b.j+1)*((1+(freeMeasure D).real univ)^2*localBirthBudget D b.w (b.j+1) P J*mass+
    20*(primary b u*(∫ q,fourthReplica D q ∂freeMeasure D)+16*secondary b u)))

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in

theorem six_heat_charge (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    {q p : Y → Level} {b : Budget} (d : b.Valid D χ q) (hw : 0<b.w)
    {u : ℝ} (hu : 0<u) (hp : Measurable p) (hCut : ∀ᵐ z ∂χ, Moving.eligible b (q z) 0 (p z))
    {P : ℝ} (hP₀ : 0≤P) (J : ℝ)
    (hdata : ∀ᵐ z ∂χ, q z∈freeSupport D ∧ p z∈freeSupport D ∧
      replicaMoment D (q z) b.w (2*(b.j+1))≤P ∧
      ∀ v∈({q z,p z}:Finset Level), replicaMoment D v 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => ∑ i ∈ Finset.range 2,
      Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) (sideHeatWeight D (q z) b.w (b.j+1))
        (Finset.range 2) (singlePower i 4) (sideTree firstFour 4 5 (p z) (q z)))
      (weightedThermalCharge D b u P J (χ.real univ)) := by
  intro Q
  refine ((singletonPaid_majorant D hρ.1 d hw hu d.localEstimates.hh d.localEstimates.hm hp hCut hP₀ J).scale
     (show (0:ℝ)≤20480000 by norm_num)).mono ?_
  filter_upwards [hdata] with z hz
  rw [sideHeatWeight_eq D hn hN hρ clock (q z) hz.1]
  obtain ⟨hs,ht,hL⟩ := nativeSideGeometry (p z) (q z)
  exact jointThermal_birth_price D hn hN hρ clock hν _ (six_names (p z) (q z))
    (chart_ordered ..) (chart_occupied ..) (side_size ..) ((chart_size ..).le)
    (by decide : (4:Fin 6)≠5) hs ht hL hz.1 hz.2.1 hw (b.j+1) hz.2.2.1 hz.2.2.2

theorem six_heat_error (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    {q p : Y → Level} {b : Budget} (d : b.Valid D χ q) (hw : 0<b.w)
    {u : ℝ} (hu : 0<u) (hp : Measurable p) (hCut : ∀ᵐ z ∂χ, Moving.eligible b (q z) 0 (p z))
    {P : ℝ} (hP₀ : 0≤P) (J : ℝ)
    (hdata : ∀ᵐ z ∂χ, q z∈freeSupport D ∧ p z∈freeSupport D ∧
      replicaMoment D (q z) b.w (2*(b.j+1))≤P ∧
      ∀ v∈({q z,p z}:Finset Level), replicaMoment D v 1 8≤J)
    {A : ℝ} (hA : let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.originalThermal D.profile.val
        (sideHeatWeight D (q z) b.w (b.j+1)) (delta firstFour) (sideTree firstFour 4 5 (p z) (q z))) A) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => heatError D Q firstFour
      (weightedDelta firstFour 4 5 (expectedSelfOverlap D (q z)) b.w (b.j+1)) (sideTree firstFour 4 5 (p z) (q z)))
      (jointRemainderFactor (scalarSpeed D) 1 6*(Real.sqrt (jointRowMass 1 6*A)*
        Real.sqrt (weightedThermalCharge D b u P J (χ.real univ)))) := by
  intro Q
  have hB := six_heat_charge D hn hN hρ clock hν d hw hu hp hCut hP₀ J hdata
  have hH (z : Y) (σ : Fin 6 → Configuration n) := sideHeatWeight_nonneg D (q z) b.w (b.j+1) σ
  have hBound (z : Y) (σ : Fin 6 → Configuration n) := sideHeatWeight_bound D hn (q z) b.w (b.j+1) σ
  have hTrees : ∀ᵐ z ∂χ, (sideTree firstFour 4 5 (p z) (q z)).labels=(active (O := Fin 6) ∅).val ∧
      (sideTree firstFour 4 5 (p z) (q z)).orderedForks ∧ (sideTree firstFour 4 5 (p z) (q z)).occupied ∧
      (sideTree firstFour 4 5 (p z) (q z)).leafCount=6 :=
    .of_forall fun z => ⟨six_names ..,chart_ordered ..,chart_occupied ..,chart_size ..⟩
  exact firstOrderThermal_majorant D hn hN hρ clock hν
    (fun z => sideHeatWeight D (q z) b.w (b.j+1)) (fun _ => delta firstFour) (fun _ => pair (firstFour 0) (firstFour 1))
      hH (by positivity) (by norm_num : (0:ℝ)≤2) hBound (fun _ z => abs_delta hn firstFour z)
      (fun _ z => (pair_abs _ _ z).le) (fun z => sideTree firstFour 4 5 (p z) (q z)) 6 hTrees hA hB

set_option maxHeartbeats 1000000 in
theorem four_heat_charge (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    {p : Y → Level} (J : ℝ)
    (hdata : ∀ᵐ z ∂χ, p z∈freeSupport D ∧ replicaMoment D (p z) 1 8≤J) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => ∑ i ∈ Finset.range 2,
      Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) (fun _ => 1)
        (Finset.range 2) (singlePower i 4) (starTree (id : Fin 4 → Fin 4) (p z)))
      (20480000*unweightedPaid D J * χ.real univ) := by
  intro Q
  have hD : 2≤D.N := by rw [hN]; omega
  let P := 20480000*unweightedPaid D J
  have hP : 0≤P := by
    have h := singletonPaid_nonneg D hD hρ.1 (0:Level) 0 (show 0<(1:ℝ) by norm_num) 0 zero_le_one J
    rw [singletonPaid_zero D hD hρ.1] at h
    exact mul_nonneg (by norm_num) h
  refine ⟨fun _ => P,integrable_const P,by rw [integral_const,smul_eq_mul,mul_comm],?_⟩
  filter_upwards [hdata] with z hz
  refine ⟨hP,?_⟩
  obtain ⟨hs,ht,hL,hLive⟩ := nativeStarGeometry (p z)
  let _ : IsProbabilityMeasure (replicaLaw D (p z)) := vectorConditionalReplicaLaw_probability _ _ _ _ _ _
  have H := jointThermal_birth_price D hn hN hρ clock hν _ (four_names (p z)) (star_ordered id (p z)) hLive
    (by decide : 5≤8) (by decide : 4≤6) (by decide : (0:Fin 4)≠1) hs ht hL hz.1 hz.1 (show 0<(1:ℝ) by norm_num)
      0 (show replicaMoment D (p z) 1 (2*0)≤1 by
        unfold replicaMoment
        simp only [mul_zero,pow_zero,integral_const,probReal_univ,one_smul,le_refl])
      (J := J) (by
        intro x hx
        have hx' : x=p z := by simpa using hx
        exact hx'.symm ▸ hz.2)
  rw [singletonPaid_zero D hD hρ.1] at H
  have he : localOldRestPower Q (p z) 1 0 (0:Fin 4) 1=(fun _ => 1) := funext fun _ => pow_zero _
  change (∑ i ∈ Finset.range 2,
    Q.jointWeight D.profile.val (.ofFree D.s (freeMeasure D)) (localOldRestPower Q (p z) 1 0 (0:Fin 4) 1)
      (Finset.range 2) (singlePower i 4) (starTree id (p z))) ≤ P at H
  rw [he] at H
  exact H

theorem four_heat_error (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0) {p : Y → Level} (J : ℝ)
    (hdata : ∀ᵐ z ∂χ, p z∈freeSupport D ∧ replicaMoment D (p z) 1 8≤J)
    {A : ℝ} (hA : let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.originalThermal D.profile.val (fun _ => 1) (delta (id : Fin 4 → Fin 4)) (starTree id (p z))) A) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => heatError D Q (id : Fin 4 → Fin 4) (delta id) (starTree id (p z)))
      (jointRemainderFactor (scalarSpeed D) 1 4*(Real.sqrt (jointRowMass 1 4*A)*
        Real.sqrt (20480000*unweightedPaid D J * χ.real univ))) := by
  intro Q
  have hB := four_heat_charge D hn hN hρ clock hν J hdata
  have hTrees : ∀ᵐ z ∂χ, (starTree (id : Fin 4 → Fin 4) (p z)).labels=(active (O := Fin 4) ∅).val ∧
      (starTree id (p z)).orderedForks ∧ (starTree id (p z)).occupied ∧ (starTree id (p z)).leafCount=4 :=
    .of_forall fun z => ⟨four_names ..,star_ordered ..,(nativeStarGeometry _).2.2.2,rfl⟩
  have h := firstOrderThermal_majorant D hn hN hρ clock hν (fun _ (_ : Fin 4 → Configuration n) => (1:ℝ))
    (fun _ => delta id) (fun _ => pair (0:Fin 4) 1) (fun _ _ => zero_le_one) zero_le_one (by norm_num : (0:ℝ)≤2)
    (fun _ _ => abs_one.le) (fun _ z => abs_delta hn id z) (fun _ z => (pair_abs _ _ z).le)
    (fun z => starTree id (p z)) 4 hTrees hA hB
  simpa only [heatError,id_eq,one_mul] using h

end
end SKSharp.Heat.Sites
