module
public import ShortThermalPrefixMomentIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

inductive ThermalLayout where
  | oldNew
  | parallel
  | twig

def ThermalLayout.terminal : ThermalLayout → Multiset FourNames
  | .oldNew => 0 ::ₘ 4 ::ₘ 0
  | .parallel => 0 ::ₘ 0
  | .twig => 4 ::ₘ 0

def ThermalLayout.middle : ThermalLayout → List FourNames
  | .oldNew => [5]
  | .parallel => [4]
  | .twig => [0]

def ThermalLayout.last : ThermalLayout → List FourNames
  | .oldNew => []
  | .parallel | .twig => [5]

def ThermalLayout.first : List FourNames := [1,2,3]

def ThermalLayout.forest (a : ThermalLayout) : CompactForestShape FourNames :=
  prefixLeafForest a.terminal a.last a.middle ThermalLayout.first

def ThermalLayout.clocks (a : ThermalLayout) (q u : Level) : forestClocks a.forest :=
  prefixLeafClocks a.terminal a.last a.middle ThermalLayout.first q u

def ThermalLayout.markClock (a : ThermalLayout) (p q u : Level) : FourNames → Option Level :=
  match a with
  | .oldNew => ![none,some p,some p,some p,none,some q]
  | .parallel => ![none,some p,some p,some p,some q,some u]
  | .twig => ![some q,some p,some p,some p,none,some u]

def physicalThermalComponent (D : Trial) : Option Level → Fin D.N → Sample D → ℝ
  | none, i, z => spinComponent D i z
  | some p, i, z => meanComponent D p i z

def fieldOverlap (D : Trial) (a b : Option Level) (z : Sample D) : ℝ :=
  (1/(D.N:ℝ)) * ∑ i, physicalThermalComponent D a i z * physicalThermalComponent D b i z

theorem ThermalLayout.labels (a : ThermalLayout) : forestShapeLabels a.forest = thermalTensorLabels := by
  cases a <;> decide

theorem thermalLayout_body (D : Trial) (a : ThermalLayout) (p q u : Level) (z : Sample D)
    (left : FourNames) (hl : left=0 ∨ left=3) (ins : Bool) (i j : Fin D.N) :
    prefixLeafBody D p q u a.terminal a.last a.middle ThermalLayout.first left i j ins z =
      (if ins then physicalThermalComponent D (a.markClock p q u 4) i z *
          physicalThermalComponent D (a.markClock p q u 5) i z else 1) *
      (physicalThermalComponent D (a.markClock p q u left) j z *
        physicalThermalComponent D (a.markClock p q u 2) j z) := by
  rcases hl with rfl|rfl <;> cases ins <;> cases a <;>
    simp [prefixLeafBody,ThermalLayout.terminal,ThermalLayout.first,ThermalLayout.middle,ThermalLayout.last,
      thermalSideCoordinate,physicalSideRead,physicalOptionalMean,thermalTensorFeature,ThermalLayout.markClock,
      physicalThermalComponent,spinComponent] <;> ring

theorem thermalLayout_matrix (D : Trial) (a : ThermalLayout) (p q u : Level) (z : Sample D) (g : ℝ) :
    (1/(D.N:ℝ))^2 * (∑ i, ∑ j, (
      prefixLeafBody D p q u a.terminal a.last a.middle ThermalLayout.first 0 i j true z -
      prefixLeafBody D p q u a.terminal a.last a.middle ThermalLayout.first 3 i j true z -
      g*(prefixLeafBody D p q u a.terminal a.last a.middle ThermalLayout.first 0 i j false z -
        prefixLeafBody D p q u a.terminal a.last a.middle ThermalLayout.first 3 i j false z))) =
      (fieldOverlap D (a.markClock p q u 4) (a.markClock p q u 5) z-g)*
        (fieldOverlap D (a.markClock p q u 0) (a.markClock p q u 2) z -
          fieldOverlap D (a.markClock p q u 3) (a.markClock p q u 2) z) := by
  simp_rw [thermalLayout_body D a p q u z 0 (Or.inl rfl),thermalLayout_body D a p q u z 3 (Or.inr rfl),
    Bool.false_eq_true,ite_true,ite_false,one_mul]
  unfold fieldOverlap
  have hN : (D.N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D.positiveSize.ne'
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem prefixPhysicalNamedResponse_layout (D : Trial) (ht : 0 < D.ρ) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) (a : ThermalLayout) (r : Level) :
    prefixPhysicalNamedResponse D ht p r (H ∘ standardSKMarkedCompression)
      (.fork p (realizeForest a.forest (a.clocks q u))) =
      ∫ z, H z*(
        (fieldOverlap D (a.markClock p q u 4) (a.markClock p q u 5) z-expectedSelfOverlap D r)*
        (fieldOverlap D (a.markClock p q u 0) (a.markClock p q u 2) z -
          fieldOverlap D (a.markClock p q u 3) (a.markClock p q u 2) z)) ∂physicalLaw D := by
  change prefixPhysicalNamedResponse D ht p r (H ∘ standardSKMarkedCompression)
    (.fork p (realizeForest (prefixLeafForest a.terminal a.last a.middle ThermalLayout.first)
      (prefixLeafClocks a.terminal a.last a.middle ThermalLayout.first q u))) = _
  rw [prefixLeafPayoff_integral D ht hpq hqu hH hC hHb _ _ _ _ r a.labels]
  exact integral_congr_ae (.of_forall fun z => congrArg (H z * ·) (thermalLayout_matrix D a p q u z (expectedSelfOverlap D r)))

end
end SKSharp.Thermal
