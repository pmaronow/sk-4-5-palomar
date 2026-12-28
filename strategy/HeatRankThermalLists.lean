module
public import WeakClock
public import HeatRankThermal

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat.Sites
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity
open SKSharp.Heat.CompactRow SKSharp.Path SKSharp.Moving CompactTree Spine

variable (D : Trial) {n : ℕ} {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} {O : Type} [Fintype O]

set_option maxHeartbeats 1500000 in
theorem rankFirstOrderThermal_majorant
    (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (H R : Y → (O → Configuration n) → ℝ) (L : Y → (O → Bool) → ℝ)
    (hH₀ : ∀ x w, 0≤ H x w) {C E : ℝ} (hC : 0≤ C) (hE : 0≤ E)
    (hH : ∀ x w, |H x w|≤ C) (hR : ∀ x w, |R x w|≤ E) (hL : ∀ x w, |L x w|≤1)
    {c g : ClockLevel → ℝ} (hc : Continuous c) (he : ∀ q,c q=1+g q) (hg : ∀ q,0≤ g q)
    (h1 : g 1=0) (hG : Integrable g (freeMeasure D)) {K B₀ : ℝ} (hK : 0≤ K) (hcK : ∀ q,‖c q‖≤ K)
    (hB₀ : (∫ q,g q ∂freeMeasure D)≤ B₀) (T : Y → CompactTree (Name O)) (ℓ : ℕ)
    (hT : ∀ᵐ x ∂χ, (T x).labels=(active (O := O) ∅).val ∧ (T x).orderedForks ∧ (T x).occupied ∧
      (T x).leafCount=ℓ ∧ (T x).size≤8 ∧ ∀ p∈(T x).forkNodes,g p=0)
    {A B : ℝ}
    (hA : Majorant χ (fun x => (ofTrial D hn hρ clock).originalThermal D.profile.val (H x) (R x) (T x)) A)
    (hB : Majorant χ (fun x => (ofTrial D hn hρ clock).rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) (H x) c (T x)) B) :
    Majorant χ (fun x => (ofTrial D hn hρ clock).firstOrderError D.profile.val (.ofFree D.s (freeMeasure D))
      (fun w => H x w*R x w) (L x) (T x))
      (jointRemainderFactor (scalarSpeed D) 1 ℓ*(Real.sqrt (rankMassBudget B₀*A)*Real.sqrt B)) := by
  let Q := ofTrial D hn hρ clock
  have hB₀' : 0≤ B₀ := (integral_nonneg hg).trans hB₀
  have hMass : 0≤ rankMassBudget B₀ := by unfold rankMassBudget; positivity
  have hK₀ : 0≤ jointRemainderFactor (scalarSpeed D) 1 ℓ := by unfold jointRemainderFactor partitionLoss; positivity
  have hc₀ (p : ClockLevel) : 1≤ c p := he p ▸ le_add_of_nonneg_right (hg p)
  refine ((SKSharp.Energy.sqrtProduct_majorant (hA.scale hMass) hB).scale hK₀).mono ?_
  filter_upwards [hT] with x hx
  obtain ⟨hv,ho,hl,hℓ,hsize,hBase⟩ := hx
  have h := Q.rankThermalCompactExpansion D.profile.val D.profile.property hν (H x) (R x) (L x)
    (hH₀ x) hC hE (hH x) (hR x) (hL x) (T x) hv ho hl hc hc₀ hK hcK (trialFree_right_range D)
  have hA₀ : 0≤ Q.originalThermal D.profile.val (H x) (R x) (T x) :=
    Q.originalThermal_nonneg D.profile.val (H x) (R x) (hH₀ x) (T x)
  have hBound := trial_rankedMass_le D Q hν (T x) ho hl hsize he hg h1 hBase hG hB₀
  simp only [hℓ,show Q.scalarRate=scalarSpeed D from ofTrial_scalarRate D hn hN hρ clock] at h
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hBound hA₀)) (Real.sqrt_nonneg _)) hK₀)

set_option maxHeartbeats 1200000 in
theorem six_rank_heat_error (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    {q p : Y → Level} {w : ℝ} (j : ℕ) {c g : ClockLevel → ℝ} (hc : Continuous c)
    (he : ∀ u,c u=1+g u) (hg : ∀ u,0≤ g u) (h1 : g 1=0) (hG : Integrable g (freeMeasure D))
    {K B₀ : ℝ} (hK : 0≤ K) (hcK : ∀ q,‖c q‖≤ K) (hB₀ : (∫ q,g q ∂freeMeasure D)≤ B₀)
    (hBase : ∀ᵐ z ∂χ, g (q z)=0 ∧ g (p z)=0) {A B : ℝ}
    (hA : let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.originalThermal D.profile.val (sideHeatWeight D (q z) w j) (delta firstFour)
        (sideTree firstFour 4 5 (p z) (q z))) A)
    (hB : let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) (sideHeatWeight D (q z) w j) c
        (sideTree firstFour 4 5 (p z) (q z))) B) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => heatError D Q firstFour (weightedDelta firstFour 4 5 (expectedSelfOverlap D (q z)) w j)
      (sideTree firstFour 4 5 (p z) (q z))) (jointRemainderFactor (scalarSpeed D) 1 6*
      (Real.sqrt (rankMassBudget B₀*A)*Real.sqrt B)) := by
  intro Q
  have hTree : ∀ᵐ z ∂χ, (sideTree firstFour 4 5 (p z) (q z)).labels=(active (O := Fin 6) ∅).val ∧
      (sideTree firstFour 4 5 (p z) (q z)).orderedForks ∧ (sideTree firstFour 4 5 (p z) (q z)).occupied ∧
      (sideTree firstFour 4 5 (p z) (q z)).leafCount=6 ∧ (sideTree firstFour 4 5 (p z) (q z)).size≤8 ∧
      ∀ u∈(sideTree firstFour 4 5 (p z) (q z)).forkNodes,g u=0 := by
    filter_upwards [hBase] with z hz
    refine ⟨six_names ..,chart_ordered ..,chart_occupied ..,chart_size ..,side_size ..,?_⟩
    intro u hu
    rcases Finset.mem_insert.mp ((nativeSideGeometry ..).2.2 hu) with rfl|hu
    · exact hz.1
    · exact (Finset.mem_singleton.mp hu).symm ▸ hz.2
  exact rankFirstOrderThermal_majorant D hn hN hρ clock hν (fun z => sideHeatWeight D (q z) w j)
    (fun _ => delta firstFour) (fun _ => pair (firstFour 0) (firstFour 1))
    (fun z σ => sideHeatWeight_nonneg D (q z) w j σ) (by positivity) (by norm_num : (0:ℝ)≤2)
    (fun z σ => sideHeatWeight_bound D hn (q z) w j σ) (fun _ σ => abs_delta hn firstFour σ) (fun _ σ => (pair_abs _ _ σ).le)
    hc he hg h1 hG hK hcK hB₀ (fun z => sideTree firstFour 4 5 (p z) (q z)) 6 hTree hA hB

set_option maxHeartbeats 1400000 in
theorem four_rank_heat_error (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    {p : Y → Level} {c g : ClockLevel → ℝ} (hc : Continuous c)
    (he : ∀ u,c u=1+g u) (hg : ∀ u,0≤ g u) (h1 : g 1=0) (hG : Integrable g (freeMeasure D))
    {K B₀ : ℝ} (hK : 0≤ K) (hcK : ∀ q,‖c q‖≤ K) (hB₀ : (∫ q,g q ∂freeMeasure D)≤ B₀)
    (hBase : ∀ᵐ z ∂χ, g (p z)=0) {A B : ℝ}
    (hA : let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.originalThermal D.profile.val (fun _ => 1) (delta (id : Fin 4 → Fin 4)) (starTree id (p z))) A)
    (hB : let Q := ofTrial D hn hρ clock
      Majorant χ (fun z => Q.rankedFourth D.profile.val (.ofFree D.s (freeMeasure D)) (fun _ => 1) c
        (starTree (id : Fin 4 → Fin 4) (p z))) B) :
    let Q := ofTrial D hn hρ clock
    Majorant χ (fun z => heatError D Q (id : Fin 4 → Fin 4) (delta id) (starTree id (p z)))
      (jointRemainderFactor (scalarSpeed D) 1 4*(Real.sqrt (rankMassBudget B₀*A)*Real.sqrt B)) := by
  intro Q
  have hTree : ∀ᵐ z ∂χ, (starTree (id : Fin 4 → Fin 4) (p z)).labels=(active (O := Fin 4) ∅).val ∧
      (starTree id (p z)).orderedForks ∧ (starTree id (p z)).occupied ∧ (starTree id (p z)).leafCount=4 ∧
      (starTree id (p z)).size≤8 ∧ ∀ u∈(starTree id (p z)).forkNodes,g u=0 := by
    filter_upwards [hBase] with z hz
    refine ⟨four_names ..,star_ordered ..,(nativeStarGeometry _).2.2.2,rfl,by change 5≤8; decide,?_⟩
    intro u hu
    have he : u=p z := by simpa using ((nativeStarGeometry (p z)).2.2.1 hu)
    exact he.symm ▸ hz
  have h := rankFirstOrderThermal_majorant D hn hN hρ clock hν (fun _ (_ : Fin 4 → Configuration n) => (1:ℝ))
    (fun _ => delta id) (fun _ => pair (0:Fin 4) 1) (fun _ _ => zero_le_one) zero_le_one (by norm_num : (0:ℝ)≤2)
    (fun _ _ => abs_one.le) (fun _ σ => abs_delta hn id σ) (fun _ σ => (pair_abs _ _ σ).le) hc he hg h1 hG hK hcK hB₀
    (fun z => starTree id (p z)) 4 hTree hA hB
  simpa only [heatError,id_eq,one_mul] using h

end
end SKSharp.Heat.Sites
