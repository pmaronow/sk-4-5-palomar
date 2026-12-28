module
public import SidesTwo
public import SidesFactor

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

lemma projected.bounded (h : projected D a w n H) :
    MemLp H ⊤ (law D) ∧ 0 ≤ᵐ[law D] H := by
  have hs : MemLp (sidePair D a w n) ⊤ (law D) := by
    let Y := fun z : Level × Point D => sidePair D z.1 w n z.2
    let f := fun ω : Point D => (a,ω)
    have hY : Measurable Y := sidePair_meas D w n
    have hf : Measurable f := measurable_const.prodMk measurable_id
    have hm : Measurable (Y ∘ f) := hY.comp hf
    refine MemLp.of_bound hm.aestronglyMeasurable ((2/|w|)^n) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sidePair_nonneg D a w n ω)]
    exact sidePair_bound D a w n ω
  have hn : 0 ≤ᵐ[law D] sidePair D a w n := .of_forall (sidePair_nonneg _ _ _ _)
  rcases h with h|⟨u,h⟩
  · exact ⟨hs.ae_eq h.symm,hn.trans h.symm.le⟩
  exact ⟨(hs.condExp le_top).ae_eq h.symm,(condExp_nonneg hn).trans h.symm.le⟩

variable {zeta : T → Level} {G : T → Point D → ℝ}

theorem upper_single {H : ℝ} (hH : 0 < H) (J K : ℕ) :
    ∃ P : ℕ, ∀ {D : Trial} {χ : Measure T} [IsFiniteMeasure χ]
      {p zeta : T → Level} {F G : T → Point D → ℝ} {d k : ℕ} {A W v : ℝ}, 2 ≤ k → 2*k ≤ J*(d+1) →
      0 < D.ρ → 0 < W → W ≤ 1 → 1 ≤ A → A^(-(501/500:ℝ)) ≤ v → v ≤ 1 →
      Delay.Marginal χ (fun z => (p z:ℝ)) (fineDensity A v) →
      TwoBands D χ p zeta (2*k) (windowPrice k H*W) v (price d K*(1+v/W)) →
      (∀ᵐ z ∂χ, projected D (zeta z) W (2*k) (G z)) →
      (∀ᵐ z ∂χ, 0 ≤ᵐ[law D] F z) → (∀ᵐ z ∂χ, F z ≤ᵐ[law D] fun ω => 1+G z ω) →
      Majorant χ (fun z => ∫ ω, F z ω * V D (p z) ω ∂law D)
        (price d P*A^6/clockMass D.N D.β D.ρ) := by
  obtain ⟨R,hR⟩ := two_prices hH J
  refine ⟨⌈(64:ℝ)⌉₊+K+(1+(0+(⌈(84:ℝ)⌉₊+R)))+R,?_⟩
  intro D χ _ p zeta F G d k A W v hk hj hρ hw hw' ha hv hv' hm hband hg hn hf
  obtain ⟨hc,hb⟩ := hR k d hk hj
  have ht := clockMass_pos D hρ
  have hp := (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha) _).trans_le hv
  have hB := (Small.unit d).add hb
  have hK := Small.paid d K
  have hE := (((Small.fixed d (by norm_num : (0:ℝ) ≤ 64)).mul hK).mul hB).mul hc
  refine (hband.trace hρ hm hw hp hc.1 hb.1 hg hn hf).enlarge
    ((upper_factor ht hK.1 hB.1 hc.1 hw hw' ha hv hv').trans ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hE.2 (by positivity)) ht.le

end
end SKSharp.Sides
