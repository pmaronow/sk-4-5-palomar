module
public import HeatRankTaylor
public import HeatRankMass
public import HeatThermalPrices

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat
noncomputable section
namespace CompactRow

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity
open SKSharp.Moving

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

omit [Fintype O] in
theorem rankedVariation_nonneg (μ : Paper.ParisiMeasure) (v : CompactWeights) (hν : v.left=v.right)
    (hw : ∀ q,v.right q∈Icc (0:ℝ) 1) (H : (O → Configuration n) → ℝ) (hH : ∀ w,0≤ H w)
    (A : Labels) (e : ℕ → ℕ → ℕ) (c : ClockLevel → ℝ) (hc : ∀ q,0≤ c q)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hl : T.occupied) :
    0 ≤ Q.rankedVariation μ v H A e c T := by
  unfold rankedVariation
  rw [CompactTree.variation_eq_runPositive v hν]
  exact CompactTree.runPositive_nonneg v hw 0 _ T ho hl _ (Q.rankedMoment_nonneg μ c hc H hH A e)

set_option maxHeartbeats 1000000 in
theorem rankThermalCompactExpansion (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0)
    (H R : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (hH₀ : ∀ w, 0≤ H w) {C D : ℝ} (hC : 0≤ C) (hD : 0≤ D)
    (hH : ∀ w, |H w|≤ C) (hR : ∀ w, |R w|≤ D) (hL : ∀ w, |L w|≤1)
    (T : CompactTree (Name O)) (hT : T.labels=(active (O := O) ∅).val) (ho : T.orderedForks) (hLive : T.occupied)
    {c : ClockLevel → ℝ} (hc : Continuous c) (hc₀ : ∀ q,1≤ c q) {K : ℝ} (hK : 0≤ K) (hcK : ∀ q,‖c q‖≤ K)
    (hw : ∀ q,(CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)).right q∈Icc (0:ℝ) 1) :
    let v := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
    Q.firstOrderError μ v (fun w => H w*R w) L T ≤ jointRemainderFactor Q.scalarRate 1 T.leafCount*
      (Real.sqrt (Q.rankedMass μ v c T*Q.originalThermal μ H R T)*Real.sqrt (Q.rankedFourth μ v H c T)) := by
  dsimp only
  let v := CompactWeights.ofFree Q.floor (parisiFreeMeasure μ Q.floor)
  have hWeights := CompactWeights.ofFree_agree Q.floor (parisiFreeMeasure μ Q.floor) hν
  have hA : 0≤ Q.rankedMass μ v c T :=
    Q.rankedVariation_nonneg μ v hWeights hw (fun _ => 1) (fun _ => zero_le_one) _ _ c (fun q => zero_le_one.trans (hc₀ q)) T ho hLive
  have hB : 0≤ Q.rankedFourth μ v H c T :=
    Q.rankedVariation_nonneg μ v hWeights hw H hH₀ _ _ (fun q => (c q)⁻¹)
      (fun q => inv_nonneg.mpr (zero_le_one.trans (hc₀ q))) T ho hLive
  exact optimize_young (by unfold jointRemainderFactor partitionLoss; positivity)
    (mul_nonneg hA (Q.originalThermal_nonneg μ H R hH₀ T)) hB
    (fun u hu => Q.rankYoungCompactExpansion μ hμ hν H R L hH₀ hC hD hH hR hL T hT ho hLive hc hc₀ hK hcK hu)

end CompactRow

namespace Sites

open SKSharp.Heat.CompactRow SKSharp.Path SKSharp.Moving CompactTree Spine
open QuantitativeFollowup MarkedNames Cavity Signed

variable (D : Trial) {n : ℕ}

theorem trialFree_right_range (q : Level) :
    (CompactWeights.ofFree D.s (freeMeasure D)).right q∈Icc (0:ℝ) 1 := by
  change D.s+(freeMeasure D).real (Iic q)∈Icc (0:ℝ) 1
  refine ⟨add_nonneg D.floorRange.1.le measureReal_nonneg,?_⟩
  have hm : (freeMeasure D).real univ=1-D.s := by
    unfold freeMeasure
    rw [measureReal_def,parisiFreeMeasure_univ,ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have h := measureReal_mono (μ := freeMeasure D) (subset_univ (Iic q)) (measure_ne_top _ _)
  rw [hm] at h
  linarith

def rankMassBudget (B : ℝ) : ℝ := (4*(16:ℝ)^2)^4*(2+8*B)

set_option maxHeartbeats 1300000 in
theorem trial_rankedMass_le (Q : CompactRow n) (hν : ∀ q, freeMeasure D {q}=0)
    {O : Type} [Fintype O] (T : CompactTree (Name O)) (ho : T.orderedForks) (hl : T.occupied) (hs : T.size≤8)
    {c g : ClockLevel → ℝ} (hc : ∀ q,c q=1+g q) (hg : ∀ q,0≤ g q) (h1 : g 1=0)
    (h0 : ∀ q∈T.forkNodes,g q=0) (hG : Integrable g (freeMeasure D))
    {B : ℝ} (hB : (∫ q,g q ∂freeMeasure D)≤ B) :
    Q.rankedMass D.profile.val (.ofFree D.s (freeMeasure D)) c T≤ rankMassBudget B := by
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let A := Finset.range 2
  let F : CompactTree (Name O) → ℝ := Q.rankedMoment D.profile.val c (fun _ => 1) A (fun _ _ => 0)
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  let G (q : ClockLevel) := 2*g q
  have hG₀ (q : ClockLevel) : 0≤ G q := mul_nonneg (by norm_num) (hg q)
  have ht : (tags (marks (O := O)) A).length=4 := by rw [tags_card,Finset.card_range]
  have hC : ∀ q,0≤ c q := fun q => by rw [hc]; positivity [hg q]
  have hF : ∀ U,0≤ F U := Q.rankedMoment_nonneg D.profile.val c hC _ (fun _ => zero_le_one) A _
  have hP (U : CompactTree (Name O)) : F U≤ forkPotential G 2 U := by
    have H (i : ℕ) : c (chargedLevel U i)≤1+∑ z ∈ U.forkNodes,g z := by
      rw [hc]
      apply add_le_add_right
      rcases sharedLevel_one_or_node (mark i false) (mark i true) U with h|h
      · rw [show chargedLevel U i=1 from h,h1]
        exact Finset.sum_nonneg fun q _ => hg q
      · exact Finset.single_le_sum (fun q _ => hg q) h
    unfold F forkPotential
    rw [Q.rankedMoment_sum]
    simp only [Q.powerMoment_one,mul_one]
    calc
      _ ≤ ∑ i ∈ A,(1+∑ z ∈ U.forkNodes,g z) := Finset.sum_le_sum fun i _ => H i
      _ = _ := by
        rw [Finset.sum_const,show A.card=2 from Finset.card_range _,nsmul_eq_mul,Nat.cast_ofNat]
        unfold G
        rw [←Finset.mul_sum]
        ring
  have hSize : T.size+2*(tags (marks (O := O)) A).length≤16 := by rw [ht]; omega
  have hPot : forkPotential G 2 T=2 := by
    unfold forkPotential
    rw [Finset.sum_eq_zero (fun q hq => by unfold G; rw [h0 q hq,mul_zero]),add_zero]
  change T.variation w (tags marks A) F≤ _
  rw [CompactTree.variation_eq_runPositive w (CompactWeights.ofFree_agree _ _ hν)]
  have h := runPositive_forkPotential_price w (freeReal_mass D le_rfl) (trialFree_right_range D) 0 (tags marks A)
    T ho hl 16 hSize G hG₀ (hG.const_mul 2) (by norm_num : (0:ℝ)≤2) F hF hP
  rw [ht,hPot] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change 2+4*(∫ q,2*g q ∂ν)≤2+8*B
  rw [integral_const_mul]
  linarith only [hB]

end Sites
end
end SKSharp.Heat
