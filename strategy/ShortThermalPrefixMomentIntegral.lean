module
public import ShortThermalPrefixLeafSpine

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

def prefixLeafBody (D : Trial) (p q u : Level) (M : Multiset FourNames)
    (U Q P : List FourNames) (left : FourNames) (i j : Fin D.N) (inserted : Bool) (z : Sample D) : ℝ :=
  let σ := thermalSideCoordinate left i j inserted
  physicalSideRead D p σ P z * physicalSideRead D q σ Q z * physicalSideRead D u σ U z *
    ((M.map (fun x => thermalTensorFeature left i j inserted x z.2)).prod)

theorem physicalSideRead_bound (D : Trial) (p : Level) (σ : FourNames → Option (Fin D.N))
    (P : List FourNames) (z : Sample D) : ‖physicalSideRead D p σ P z‖ ≤ 1 := by
  induction P with
  | nil => simp [physicalSideRead]
  | cons a l ih =>
    have h : ‖physicalOptionalMean D p (σ a) z‖ ≤ 1 := by
      cases he : σ a with
      | none => simp [physicalOptionalMean]
      | some i => exact meanComponent_abs_le D p i z
    change ‖physicalOptionalMean D p (σ a) z * physicalSideRead D p σ l z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans h

theorem prefixLeafBody_bound (D : Trial) (p q u : Level) (M : Multiset FourNames)
    (U Q P : List FourNames) (left : FourNames) (i j : Fin D.N) (inserted : Bool) (z : Sample D) :
    ‖prefixLeafBody D p q u M U Q P left i j inserted z‖ ≤ 1 := by
  let σ := thermalSideCoordinate left i j inserted
  have hM : ‖((M.map (fun x => thermalTensorFeature left i j inserted x z.2)).prod)‖ ≤ 1 := by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (thermalTensorFeature_bound left i j inserted x z.2)
  unfold prefixLeafBody
  simp only [norm_mul]
  have hP := physicalSideRead_bound D p σ P z
  have hQ := physicalSideRead_bound D q σ Q z
  have hU := physicalSideRead_bound D u σ U z
  exact (mul_le_mul (mul_le_mul (mul_le_mul hP hQ (norm_nonneg _) zero_le_one) hU
    (norm_nonneg _) (by norm_num)) hM (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem prefixLeafBody_measurable (D : Trial) (p q u : Level) (M : Multiset FourNames)
    (U Q P : List FourNames) (left : FourNames) (i j : Fin D.N) (inserted : Bool) :
    Measurable (prefixLeafBody D p q u M U Q P left i j inserted) := by
  let σ := thermalSideCoordinate left i j inserted
  have hF : Measurable (fun z : Configuration D.N => (M.map (fun x => thermalTensorFeature left i j inserted x z)).prod) :=
    measurable_of_finite _
  exact (((measurable_physicalSideRead D p σ P).mul (measurable_physicalSideRead D q σ Q)).mul
    (measurable_physicalSideRead D u σ U)).mul (hF.comp measurable_snd)

theorem prefixLeafMonomial_eq_integral (D : Trial) (p q u : Level) (H : Sample D → ℝ) (M : Multiset FourNames)
    (U Q P : List FourNames) (left : FourNames) (i j : Fin D.N) (inserted : Bool) :
    prefixLeafMonomial D p q u H M U Q P left i j inserted =
      ∫ z, H z*prefixLeafBody D p q u M U Q P left i j inserted z ∂physicalLaw D := by
  unfold prefixLeafMonomial
  apply integral_congr_ae
  filter_upwards with z
  unfold prefixLeafBody
  ring

set_option maxHeartbeats 1250000 in
theorem prefixLeafPayoff_integral (D : Trial) (ht : 0 < D.ρ) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) (M : Multiset FourNames) (U Q P : List FourNames)
    (r : Level) (hNames : forestShapeLabels (prefixLeafForest M U Q P) = thermalTensorLabels) :
    prefixPhysicalNamedResponse D ht p r (H ∘ standardSKMarkedCompression)
      (.fork p (realizeForest (prefixLeafForest M U Q P) (prefixLeafClocks M U Q P q u))) =
      ∫ z, H z*((1/(D.N:ℝ))^2 * ∑ i, ∑ j, (
        prefixLeafBody D p q u M U Q P 0 i j true z - prefixLeafBody D p q u M U Q P 3 i j true z -
          expectedSelfOverlap D r*(prefixLeafBody D p q u M U Q P 0 i j false z -
            prefixLeafBody D p q u M U Q P 3 i j false z))) ∂physicalLaw D := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let g := expectedSelfOverlap D r
  let B (left : FourNames) (i j : Fin D.N) (ins : Bool) (z : Sample D) :=
    prefixLeafBody D p q u M U Q P left i j ins z
  let F (left : FourNames) (i j : Fin D.N) (ins : Bool) (z : Sample D) := H z*B left i j ins z
  have hF (left : FourNames) (i j : Fin D.N) (ins : Bool) : Integrable (F left i j ins) (physicalLaw D) := by
    have hm : Measurable (F left i j ins) :=
      (hH.mono (vectorSpinPast_le _ _) le_rfl).mul (prefixLeafBody_measurable D p q u M U Q P left i j ins)
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    filter_upwards [hHb] with z hz
    unfold F
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (prefixLeafBody_bound D p q u M U Q P left i j ins z)).trans hz
  have hE (i j : Fin D.N) : Integrable (fun z => F 0 i j true z-F 3 i j true z -
      g*(F 0 i j false z-F 3 i j false z)) (physicalLaw D) :=
    ((hF 0 i j true).sub (hF 3 i j true)).sub (((hF 0 i j false).sub (hF 3 i j false)).const_mul _)
  rw [prefixLeafMoment D ht hpq hqu hH hC hHb M U Q P r hNames]
  simp_rw [prefixLeafMonomial_eq_integral]
  have he (z : Sample D) : H z*((1/(D.N:ℝ))^2*∑ i, ∑ j, (B 0 i j true z-B 3 i j true z-g*(B 0 i j false z-B 3 i j false z))) =
    (1/(D.N:ℝ))^2*∑ i, ∑ j, (F 0 i j true z-F 3 i j true z-g*(F 0 i j false z-F 3 i j false z)) := by
    rw [mul_left_comm]
    apply congrArg ((1/(D.N:ℝ))^2 * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    ring
  calc
    _ = (1/(D.N:ℝ))^2 * ∫ z, ∑ i, ∑ j, (F 0 i j true z-F 3 i j true z-g*(F 0 i j false z-F 3 i j false z)) ∂physicalLaw D := by
      apply congrArg ((1/(D.N:ℝ))^2 * ·)
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hE i j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ (fun j _ => hE i j)]
      apply Finset.sum_congr rfl
      intro j _
      have ht : Integrable (fun z => F 0 i j true z-F 3 i j true z) (physicalLaw D) := (hF 0 i j true).sub (hF 3 i j true)
      have hf : Integrable (fun z => F 0 i j false z-F 3 i j false z) (physicalLaw D) := (hF 0 i j false).sub (hF 3 i j false)
      have hg : Integrable (fun z => g*(F 0 i j false z-F 3 i j false z)) (physicalLaw D) := hf.const_mul g
      rw [integral_sub ht hg,integral_sub (hF 0 i j true) (hF 3 i j true),integral_const_mul,
        integral_sub (hF 0 i j false) (hF 3 i j false)]
    _ = _ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => (he z).symm)

end
end SKSharp.Thermal
