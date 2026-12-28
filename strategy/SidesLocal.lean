module
public import SidesBins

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

variable {x : T → ℝ} {S : Set T} {r₀ : ℝ} {ι : Type*}

def Local (D : Trial) (S : Set T) (x : T → ℝ) (r₀ : ℝ) (p : T → Level)
    (n : ℕ) (B W v : ℝ) :=
  ∀ y ∈ S, ∃ I, Band D I n (B*W) v ∧
    ∀ z ∈ S, |x z-x y| ≤ r₀ → p z ∈ I

omit [IsFiniteMeasure χ] in
theorem Local.dominate (h : Local D S x r₀ p n B W v)
    (hf : ∀ᵐ z ∂χ, projected D (p z) W n (F z)) (hw : 0 < W)
    {y : T} (hy : y ∈ S) (hs : ∀ᵐ z ∂χ, z ∈ S ∧ |x z-x y| ≤ r₀) :
    Dominated D χ F (pairPrice n B) := by
  obtain ⟨I,hd,hI⟩ := h y hy
  refine hd.dominate hw ?_
  filter_upwards [hf,hs] with z hz h'
  exact ⟨p z,hI z h'.1 h'.2,hz⟩

theorem Local.trace (h : Local D S x r₀ p n C W v)
    (hw : 0 < r₀) (hw' : r₀ ≤ 1) (hx : Measurable x)
    (hs : ∀ᵐ z ∂χ, z ∈ S ∧ x z ∈ Icc (0:ℝ) 1)
    (hm : Delay.Marginal χ (fun z => (p z:ℝ)) L)
    (hv : 0 < v) (hc : 0 ≤ C*W) (hb : 0 ≤ B)
    (hn : ∀ᵐ z ∂χ, 0 ≤ᵐ[law D] F z)
    (hf : ∀ y ∈ S, ∀ μ : Measure T, ∀ [IsFiniteMeasure μ], μ ≤ χ →
      (∀ᵐ z ∂μ, z ∈ S ∧ |x z-x y| ≤ r₀) → Dominated D μ F B) :
    Majorant χ (fun z => ∫ ω, F z ω * V D (p z) ω ∂law D)
      ((2/r₀)*((clockMass D.N D.β D.ρ*v^2)⁻¹ * (L*(B*(8*(C*W)))))) := by
  have hM : 0 ≤ clockMass D.N D.β D.ρ :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) D.timeRange.1)
  have hL := hm.bound
  refine by_bins hw hw' hx hs (mul_nonneg (by positivity) (mul_nonneg hL
    (mul_nonneg hb (mul_nonneg (by norm_num) hc)))) ?_
  intro y hy μ _ hμ ht
  obtain ⟨I,hd,hI⟩ := h y hy
  exact hd.trace (marginal_restrict hm hμ) (ht.mono fun z h' => hI z h'.1 h'.2) hv
    (hf y hy μ hμ ht) (hn.filter_mono (ae_mono hμ))

variable {s : Finset ι} {Y : ι → T → Point D → ℝ} {t : ι → T → Level} {σ₀ : ι → ℝ}

omit [IsFiniteMeasure χ] in
theorem earlier (ht : ∀ i ∈ s, Local D S x r₀ (t i) n B (σ₀ i) v)
    (hw : ∀ i ∈ s, 0 < σ₀ i)
    (hf : ∀ i ∈ s, ∀ᵐ z ∂χ, projected D (t i z) (σ₀ i) n (Y i z))
    (hC : 0 ≤ C)
    (hh : ∀ᵐ z ∂χ, ∀ᵐ ω ∂law D, F z ω ≤ C * (1 + ∑ i ∈ s, Y i z ω))
    {y : T} (hy : y ∈ S) {μ : Measure T} (hμ : μ ≤ χ)
    (hs : ∀ᵐ z ∂μ, z ∈ S ∧ |x z-x y| ≤ r₀) :
    Dominated D μ F (C*(1+s.card*pairPrice n B)) := by
  have h := Dominated.sum (s := s) (f := Y) fun i hi =>
    (ht i hi).dominate ((hf i hi).filter_mono (ae_mono hμ)) (hw i hi) hy hs
  exact (((Dominated.const zero_le_one).add h).scale hC).mono (hh.filter_mono (ae_mono hμ))

end
end SKSharp.Sides
