module
public import SidesCover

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

lemma zero_price {f : T → ℝ} (h : 0 ≤ B) : Majorant (0 : Measure T) f B :=
  ⟨fun _ => 0,integrable_const _,by simp [h],by simp⟩

theorem by_bins {f : T → ℝ} {x : T → ℝ} {S : Set T}
    (hw : 0 < w) (hw' : w ≤ 1) (hx : Measurable x)
    (hs : ∀ᵐ z ∂χ, z ∈ S ∧ x z ∈ Icc (0:ℝ) 1) (hB : 0 ≤ B)
    (h : ∀ y ∈ S, ∀ μ : Measure T, ∀ [IsFiniteMeasure μ], μ ≤ χ →
      (∀ᵐ z ∂μ, z ∈ S ∧ |x z-x y| ≤ w) → Majorant μ f B) :
    Majorant χ f ((2/w)*B) := by
  let ι := Fin (⌊1/w⌋₊+1)
  let E (i : ι) := x ⁻¹' bin w i.val
  have hm (i) : MeasurableSet (E i) := hx measurableSet_Ico
  have hu : ∀ᵐ z ∂χ, ∃ i, z ∈ E i := hs.mono fun _ h => mem_bin hw h.2
  refine (finite_cover hm (B := B) ?_ hu).enlarge
    (mul_le_mul_of_nonneg_right (bin_card hw hw') hB)
  intro i
  by_cases h₀ : χ.restrict (E i) = 0
  · rw [h₀]
    exact zero_price hB
  have h₁ : ∀ᵐ z ∂χ.restrict (E i), z ∈ S ∧ x z ∈ bin w i.val :=
    (ae_restrict_of_ae (hs.mono fun _ hz => hz.1)).and (ae_restrict_mem (hm i))
  have : (ae (χ.restrict (E i))).NeBot := ae_neBot.mpr h₀
  obtain ⟨y,hy,hy'⟩ := h₁.exists
  exact h y hy _ Measure.restrict_le_self
    (h₁.mono fun _ hz => ⟨hz.1,bin_diam hz.2 hy'⟩)

lemma marginal_restrict (h : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    {μ : Measure T} (hμ : μ ≤ χ) :
    Delay.Marginal μ (fun z => (p z:ℝ)) L := by
  refine ⟨h.measurable.mono_measure hμ,
    (ENNReal.toReal_mono (measure_ne_top χ _) (hμ univ)).trans h.mass,h.bound,
    le_trans ?_ h.dominates⟩
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply_of_aemeasurable (h.measurable.mono_measure hμ) hs,
    Measure.map_apply_of_aemeasurable h.measurable hs]
  exact hμ _

end
end SKSharp.Sides
