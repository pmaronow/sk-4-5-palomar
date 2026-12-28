module
public import ShortThermalJetBounds

@[expose] public section

open Set MeasureTheory Filter Paper FRSB FourPapersCommon QuantitativeFollowup SKUpper MvPolynomial
open scoped NNReal Topology Classical

namespace SKSharp.Thermal
noncomputable section

open SKSharp.Scalar

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem laterScalarWeight_increment (D : Trial) (clock : VarianceClockGeometry D)
    (β : ℝ) (hβ : β≠0) {p q y : Level} (hpq : p≤q) (hqy : q≤y) :
    |laterScalarWeight D β p y - laterScalarWeight D β p q| ≤
      thermalRate β (uniformSpatialConstant β) * ((y:ℝ)-q+(cdf D y-cdf D q)) :=
  (singleJetCaps β).later D clock hβ (fun j => (uniformSpatialConstant_pos _ j).le) le_rfl hpq hqy

theorem twigScalarWeight_increment (D : Trial) (clock : VarianceClockGeometry D)
    (β : ℝ) (hβ : β≠0) {p t q y : Level} (hpt : p≤t) (htq : t≤q) (hqy : q≤y) :
    |twigScalarWeight D β p t y - twigScalarWeight D β p t q| ≤
      thermalRate β (uniformSpatialConstant β) * ((y:ℝ)-q) :=
  (singleJetCaps β).twig D clock hβ (fun j => (uniformSpatialConstant_pos _ j).le) le_rfl hpt htq hqy

theorem thermalWeight_uniform (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ, 0<K ∧ ∀ D : Trial, VarianceClockGeometry D →
      ∀ β : ℝ, 0<β → β^2 ∈ Icc (B^2/2) (B^2) →
      (∀ p q y : Level, p≤q → q≤y →
        |laterScalarWeight D β p y - laterScalarWeight D β p q| ≤ K*((y:ℝ)-q+(cdf D y-cdf D q))) ∧
      ∀ p t q y : Level, p≤t → t≤q → q≤y →
        |twigScalarWeight D β p t y - twigScalarWeight D β p t q| ≤ K*((y:ℝ)-q) := by
  obtain ⟨R,hR,hr⟩ := windowJetCaps B hB
  refine ⟨thermalRate B R,thermalRate_pos B hR,fun D clock β hβ hb => ?_⟩
  have h := hr β hβ hb
  exact ⟨fun _ _ _ => h.later D clock hβ.ne' hR hb.2,fun _ _ _ _ => h.twig D clock hβ.ne' hR hb.2⟩

end
end SKSharp.Thermal
