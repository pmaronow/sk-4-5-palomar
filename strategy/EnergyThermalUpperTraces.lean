module
public import SidesUpperTrace
public import EnergyThermalSignedTraces

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving SKSharp.UpperFlank
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 960000
set_option backward.isDefEq.respectTransparency false

theorem upperStageTrace {X : Type*} [MeasurableSpace X] {H : ℝ} (hH : 0 < H) (J K : ℕ) :
    ∃ P : ℕ, ∀ {D : Trial} {χ : Measure X} [IsFiniteMeasure χ] {p t : X → Level}
      {d k : ℕ} {A W v : ℝ}, 2 ≤ k → 2*k ≤ J*(d+1) →
      2 ≤ D.N → 0 < D.ρ → 0 < W → W ≤ 1 → 1 ≤ A → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      (∀ (a : X → Level), a = p ∨ a = t → Delay.Marginal χ (fun z => (a z:ℝ)) (fineDensity A v)) →
      (∀ (a : X → Level), a = p ∨ a = t → ∀ (b : X → Level), b = p ∨ b = t →
        Sides.TwoBands D χ a b (2*k) (Sides.windowPrice k H*W) v (Sides.price d K*(1+v/W))) →
      let M := clockMass D.N D.β D.ρ
      let F := fun z => (Path.law D)[Path.sidePair D (t z) W (2*k)|Path.past D (min (p z) (t z))]
      let ρ := Sides.price d P*A^6/M
      Majorant χ (fun z => ∫ ω, pairProjection D (p z) (t z) W k ω*V D (p z) ω ∂Path.law D) ρ ∧
      Majorant χ (fun z => ∫ ω, F z ω*V D (p z) ω ∂Path.law D) ρ ∧
      Majorant χ (fun z => ∫ ω, F z ω*V D (min (p z) (t z)) ω ∂Path.law D) (2*ρ) := by
  classical
  obtain ⟨P,hUpper⟩ := Sides.upper_trace (T:=X) hH J K 0
  refine ⟨P,?_⟩
  intro D χ _ p t d k A W v hk hkJ hN ht hw hw₁ hA hv hv₁ hMarg hBand
  dsimp only
  let F := fun z => (Path.law D)[Path.sidePair D (t z) W (2*k)|Path.past D (min (p z) (t z))]
  let G := fun z => (Path.law D)[Path.sidePair D (t z) W k|Path.past D (min (p z) (t z))]
  let Z := Sides.price d P*A^6/clockMass D.N D.β D.ρ
  let S := (Finset.univ : Finset Unit)
  let b := fun _ : Unit => t
  let Y := fun _ : Unit => F
  have hm : S.card ≤ J*(d+1) := by
    change 1 ≤ J*(d+1)
    omega
  have hy : ∀ i ∈ S, ∀ᵐ z ∂χ, Sides.projected D (b i z) W (2*k) (Y i z) :=
    fun _ _ => .of_forall fun z => Or.inr ⟨min (p z) (t z),.rfl⟩
  have hF : ∀ᵐ z ∂χ, 0 ≤ᵐ[Path.law D] F z :=
    .of_forall fun z => condExp_nonneg (.of_forall (Path.sidePair_nonneg D (t z) W (2*k)))
  have hG : ∀ᵐ z ∂χ, 0 ≤ᵐ[Path.law D] G z :=
    .of_forall fun z => condExp_nonneg (.of_forall (Path.sidePair_nonneg D (t z) W k))
  have hFG : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, (G z ω)^2 ≤ F z ω :=
    .of_forall fun z => projectedSidePair_sq_le D (t z) (min (p z) (t z)) W k
  have hG₁ : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, G z ω ≤ (1:ℝ)*(1+∑ i ∈ S,Y i z ω) := by
    filter_upwards [hFG] with z hz
    filter_upwards [hz] with ω hw
    simp only [S,Y,Finset.univ_unique,Finset.sum_singleton,one_mul]
    linarith only [hw,sq_nonneg (G z ω-1/2)]
  have hF₁ : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, F z ω ≤ (1:ℝ)*(1+∑ i ∈ S,Y i z ω) :=
    .of_forall fun _ => .of_forall fun _ => by
      simp only [S,Y,Finset.univ_unique,Finset.sum_singleton,one_mul]
      exact le_add_of_nonneg_left zero_le_one
  have hT₀ : t = p ∨ t = t := Or.inr rfl
  have hPay (a : X → Level) (ha : a = p ∨ a = t) (f : X → Point D → ℝ)
      (hf : ∀ᵐ z ∂χ, 0 ≤ᵐ[Path.law D] f z)
      (hSum : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, f z ω ≤ (1:ℝ)*(1+∑ i ∈ S,Y i z ω)) :
      Majorant χ (fun z => ∫ ω, f z ω*V D (a z) ω ∂Path.law D) Z :=
    hUpper hk hkJ hN ht hw hw₁ hA hv hv₁ (hMarg a ha) (hBand a ha a ha)
      hm (fun _ _ => hBand a ha t hT₀) hy (Sides.Small.unit d) hf hSum
  have hpF := hPay p (Or.inl rfl) F hF hF₁
  have htF := hPay t hT₀ F hF hF₁
  have hpG : Majorant χ (fun z => ∫ ω, pairProjection D (p z) (t z) W k ω*V D (p z) ω ∂Path.law D) Z := by
    apply (hPay p (Or.inl rfl) G hG hG₁).mono
    exact .of_forall fun z => le_of_eq (integral_congr_ae
      ((pairProjection_eq_cut D hN ht (p z) (t z) W k).mono fun ω hω =>
        congrArg (fun a : ℝ => a*V D (p z) ω) hω))
  refine ⟨hpG,hpF,((hpF.add htF).mono ?_).enlarge (le_of_eq (by ring))⟩
  refine .of_forall fun z => ?_
  change (∫ ω, F z ω*V D (min (p z) (t z)) ω ∂Path.law D) ≤
    (∫ ω, F z ω*V D (p z) ω ∂Path.law D)+(∫ ω, F z ω*V D (t z) ω ∂Path.law D)
  have hNon (u : Level) : 0 ≤ ∫ ω, F z ω*V D u ω ∂Path.law D :=
    integral_nonneg_of_ae ((condExp_nonneg (m:=past D (min (p z) (t z)))
      (.of_forall (Path.sidePair_nonneg D (t z) W (2*k)))).mono fun ω hw => mul_nonneg hw (V_nonneg D u ω))
  rcases le_total (p z) (t z) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (hNon (t z))
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (hNon (p z))

end
end SKSharp.Energy
