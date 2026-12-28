module
public import MovingReadout
public import MovingAverage

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T} [IsFiniteMeasure χ]
  {t : T → Level} {b : Budget} {u : ℝ} {G : T → Point D → ℝ}

variable {ι : Type*} {s : Finset ι} {B C E : ℝ} {H : T → Point D → ℝ}

theorem list_weight (hχ : χ.real univ ≤ 1) {p : Level} {a : ι → Budget}
    {r : ι → T → Level} {W : ι → T → Point D → ℝ} (hB : 0 ≤ B) (hu : 0 < u)
    (hd : ∀ i ∈ s, (a i).Valid D χ (r i))
    (hc : ∀ i ∈ s, primary (a i) u ≤ C)
    (he : ∀ i ∈ s, secondary (a i) u ≤ E)
    (hw : ∀ i ∈ s, ∀ᵐ z ∂χ, Readout D (a i) (r i z) p (W i z))
    (hh : ∀ᵐ z ∂χ, MemLp (H z) ⊤ (law D) ∧ 0 ≤ᵐ[law D] H z ∧
      ∀ᵐ ω ∂law D, H z ω^2 ≤ B * (1 + ∑ i ∈ s, W i z ω)) :
    Weight (law D) χ H (B * (1 + s.card*C)) (B*(s.card*E)) := by
  have h (i) (hi : i ∈ s) : Cost (law D) χ (W i) C E :=
    (cost_cut (hd i hi) hu p ((hw i hi).mono fun _ h' => h'.atCut)).enlarge
      (hc i hi) (he i hi)
  have hs := (Cost.one (P := law D) hχ).add (Cost.sum_uniform h)
  rw [zero_add] at hs
  exact (hs.scale hB).toWeight hh

end
end SKSharp.Moving
