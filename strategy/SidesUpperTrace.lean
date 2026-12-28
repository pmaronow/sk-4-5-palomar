module
public import SidesSingle
public import EnergyThermalWeight
public import MovingPay

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

open UpperFlank

theorem upper_trace {H : ℝ} (hH : 0 < H) (J K L : ℕ) :
    ∃ P : ℕ, ∀ {D : Trial} {χ : Measure T} [IsFiniteMeasure χ]
      {p : T → Level} {F : T → Point D → ℝ} {d k : ℕ} {A W v c : ℝ},
      2 ≤ k → 2*k ≤ J*(d+1) →
      2 ≤ D.N → 0 < D.ρ → 0 < W → W ≤ 1 → 1 ≤ A → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      Delay.Marginal χ (fun z => (p z:ℝ)) (fineDensity A v) →
      TwoBands D χ p p (2*k) (windowPrice k H*W) v (price d K*(1+v/W)) →
      ∀ {ι : Type} {s : Finset ι} {u : ι → T → Level} {Y : ι → T → Point D → ℝ},
      s.card ≤ J*(d+1) →
      (∀ i ∈ s, TwoBands D χ p (u i) (2*k) (windowPrice k H*W) v (price d K*(1+v/W))) →
      (∀ i ∈ s, ∀ᵐ z ∂χ, projected D (u i z) W (2*k) (Y i z)) →
      Small d L c → (∀ᵐ z ∂χ, 0 ≤ᵐ[law D] F z) →
      (∀ᵐ z ∂χ, ∀ᵐ ω ∂law D, F z ω ≤ c*(1+∑ i ∈ s, Y i z ω)) →
      Majorant χ (fun z => ∫ ω, F z ω * V D (p z) ω ∂law D)
        (price d P*A^6/clockMass D.N D.β D.ρ) := by
  obtain ⟨R,hR⟩ := upper_single (T := T) hH J K
  refine ⟨L+(1+(0+J))+R,?_⟩
  intro D χ _ p F d k A W v c hk hj hN hρ hw hw' ha hv hv' hm hpp ι s u Y hs ht hy hc hn hf
  let Z := fun z => V D (p z)
  let C := price d R*A^6/clockMass D.N D.β D.ρ
  have hZ (z : T) : MemLp (Z z) ⊤ (law D) := V_memLp_top D hN hρ (p z)
  have hp : Pay (law D) χ (fun _ _ => 1) Z C := by
    refine ⟨.of_forall fun z => ((show MemLp (fun _ => (1:ℝ)) ⊤ (law D) from memLp_const _).fun_mul (hZ z)).integrable le_top,?_⟩
    refine hR (G := fun z => sidePair D (p z) W (2*k)) hk hj hρ hw hw' ha hv hv'
      hm hpp (.of_forall fun z => .inl .rfl) (.of_forall fun _ =>
        .of_forall fun _ => zero_le_one) ?_
    exact .of_forall fun _ => .of_forall fun _ => le_add_of_nonneg_right (sidePair_nonneg _ _ _ _ _)
  have hY (i) (hi : i ∈ s) : Pay (law D) χ (Y i) Z C := by
    have hb := (hy i hi).mono fun _ hz => hz.bounded
    refine ⟨hb.mono fun z hz => (hz.1.fun_mul (hZ z)).integrable le_top,?_⟩
    exact hR hk hj hρ hw hw' ha hv hv' hm (ht i hi) (hy i hi) (hb.mono fun _ hz => hz.2)
      (.of_forall fun _ => .of_forall fun _ => le_add_of_nonneg_left zero_le_one)
  have hz : ∀ᵐ z ∂χ, 0 ≤ᵐ[law D] Z z := .of_forall fun _ => .of_forall (V_nonneg _ _)
  have hE := (hc.mul ((Small.unit d).add (Small.of_nat hs))).mul (Small.paid d R)
  refine (hp.list hY hz hn hc.1 hf).enlarge ?_
  have hM := clockMass_pos D hρ
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE.2
    (pow_nonneg (zero_le_one.trans ha) 6)) hM.le)
  unfold C
  exact le_of_eq (by ring)

end
end SKSharp.Sides
