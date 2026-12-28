module
public import WeakClock
public import ShortThermalJetBounds

@[expose] public section

open Set MeasureTheory Filter Paper FRSB FourPapersCommon QuantitativeFollowup SKUpper MvPolynomial
open scoped NNReal Topology Classical

namespace SKSharp.Thermal
noncomputable section

open SKSharp.Scalar

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem thermalWeight_uniform_clock (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ, 0<K ∧ ∀ D : Trial, WeakClock D →
      ∀ β : ℝ, 0<β → β^2 ∈ Icc (B^2/2) (B^2) →
      (∀ p q y : Level, p≤q → q≤y →
        |laterScalarWeight D β p y - laterScalarWeight D β p q| ≤ K*((varianceMap D y:ℝ)-varianceMap D q+(cdf D y-cdf D q))) ∧
      ∀ p t q y : Level, p≤t → t≤q → q≤y →
        |twigScalarWeight D β p t y - twigScalarWeight D β p t q| ≤ K*((varianceMap D y:ℝ)-varianceMap D q) := by
  obtain ⟨R,hR,hr⟩ := windowJetCaps B hB
  refine ⟨thermalRate B R,thermalRate_pos B hR,fun D clock β hβ hb => ?_⟩
  have h := hr β hβ hb
  have hm := clock.2.2.2.2.1.monotone
  have hδ {q y : Level} (h : q≤y) : 0 ≤ (varianceMap D y:ℝ)-varianceMap D q :=
    sub_nonneg.mpr (hm h)
  exact ⟨fun _ _ _ h₁ h₂ => h.later_span D hβ.ne' hR hb.2 h₁ h₂ hm (hδ h₂)
    (by linarith only [hδ h₂]),fun _ _ _ _ h₁ h₂ h₃ => h.twig_span D hβ.ne' hR hb.2 h₁ h₂ h₃ hm
    (hδ h₃) (by linarith only [hδ h₃])⟩

end
end SKSharp.Thermal
