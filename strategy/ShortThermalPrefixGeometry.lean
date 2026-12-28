module
public import ShortThermalPrefixLayouts
public import ShortThermalPrefixRename
public import ShortThermalPhysicalGeometry2

@[expose] public section

open MeasureTheory ProbabilityTheory Multiset QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def ThermalLayout.tree (a : ThermalLayout) (p q u : Level) : CompactTree FourNames :=
  .fork p (realizeForest a.forest (a.clocks q u))

theorem ThermalLayout.tree_nodup (a : ThermalLayout) (p q u : Level) : (a.tree p q u).labels.Nodup := by
  change (CompactTree.forestLabels (realizeForest a.forest (a.clocks q u))).Nodup
  rw [labels_realizeForest,a.labels]
  exact thermalTensorLabels_nodup

theorem parallelLayout_realize (p q u : Level) :
    ThermalLayout.parallel.tree p q u = activeArm p (laterOnOld 0 4 5 q u) := rfl

theorem twigLayout_realize (p t q : Level) :
    Rearranged (activeArm p (laterOnNew 0 4 5 t q)) (ThermalLayout.twig.tree p t q) := by
  exact activeArm_twig_realize p t q

theorem tieLayout_realize (p q : Level) :
    Rearranged (activeArm p (newAtRetainedSplit 0 4 5 q)) (ThermalLayout.parallel.tree p q q) := by
  exact activeArm_tie_realize p q

theorem oldNewLayout_realize (p q : Level) :
    Rearranged (activeArm p (oldThenNew 0 4 5 q)) (ThermalLayout.oldNew.tree p q q) := by
  change Rearranged (activeArm p (.fork q (.cons (.leaf (4 ::ₘ 0 ::ₘ 0)) (.cons (.twig 5) .nil))))
    (activeArm p (.fork q (.cons (.fork q (.cons (.leaf (0 ::ₘ 4 ::ₘ 0)) .nil)) (.cons (.twig 5) .nil))))
  rw [Multiset.cons_swap (4:FourNames) 0]
  exact activeArm_rearranged p (Rearranged.flat q .nil (.cons (.leaf (0 ::ₘ 4 ::ₘ 0)) .nil)
    (.cons (.twig 5) .nil)).symm

def prefixOldNew (D : Trial) (p q : Level) (H : Sample D → ℝ) : ℝ :=
  ∫ z, H z*((fieldOverlap D none (some q) z-expectedSelfOverlap D q)*
    (fieldOverlap D none (some p) z-fieldOverlap D (some p) (some p) z)) ∂physicalLaw D

def prefixParallel (D : Trial) (p q u : Level) (H : Sample D → ℝ) : ℝ :=
  ∫ z, H z*((fieldOverlap D (some q) (some u) z-expectedSelfOverlap D q)*
    (fieldOverlap D none (some p) z-fieldOverlap D (some p) (some p) z)) ∂physicalLaw D

def prefixTwig (D : Trial) (p t q : Level) (H : Sample D → ℝ) : ℝ :=
  ∫ z, H z*((fieldOverlap D none (some q) z-expectedSelfOverlap D q)*
    (fieldOverlap D (some t) (some p) z-fieldOverlap D (some p) (some p) z)) ∂physicalLaw D

theorem prefixPhysical_parallel_read (D : Trial) (ht : 0 < D.ρ) {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixPhysicalNamedResponse D ht p q (H ∘ standardSKMarkedCompression) (activeArm p (laterOnOld 0 4 5 q u)) =
      prefixParallel D p q u H := by
  rw [← parallelLayout_realize]
  exact prefixPhysicalNamedResponse_layout D ht hpq hqu hH hC hHb .parallel q

theorem prefixPhysical_oldNew_read (D : Trial) (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixPhysicalNamedResponse D ht p q (H ∘ standardSKMarkedCompression) (activeArm p (oldThenNew 0 4 5 q)) =
      prefixOldNew D p q H := by
  have e := oldNewLayout_realize p q
  have hn : (activeArm p (oldThenNew 0 4 5 q)).labels.Nodup := e.labels.symm ▸ ThermalLayout.oldNew.tree_nodup p q q
  refine (prefixPhysicalNamedResponse_rearranged D ht p q _ e hn).trans ?_
  exact prefixPhysicalNamedResponse_layout D ht hpq le_rfl hH hC hHb .oldNew q

theorem prefixPhysical_twig_read (D : Trial) (ht : 0 < D.ρ) {p t q : Level} (hpt : p ≤ t) (htq : t ≤ q)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixPhysicalNamedResponse D ht p q (H ∘ standardSKMarkedCompression) (activeArm p (laterOnNew 0 4 5 t q)) =
      prefixTwig D p t q H := by
  have e := twigLayout_realize p t q
  have hn : (activeArm p (laterOnNew 0 4 5 t q)).labels.Nodup := e.labels.symm ▸ ThermalLayout.twig.tree_nodup p t q
  refine (prefixPhysicalNamedResponse_rearranged D ht p q _ e hn).trans ?_
  exact prefixPhysicalNamedResponse_layout D ht hpt htq hH hC hHb .twig q

theorem prefixPhysical_tie_read (D : Trial) (ht : 0 < D.ρ) {p q : Level} (hpq : p ≤ q)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H) {C : ℝ} (hC : 0 ≤ C)
    (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    prefixPhysicalNamedResponse D ht p q (H ∘ standardSKMarkedCompression) (activeArm p (newAtRetainedSplit 0 4 5 q)) =
      prefixParallel D p q q H := by
  have e := tieLayout_realize p q
  have hn : (activeArm p (newAtRetainedSplit 0 4 5 q)).labels.Nodup := e.labels.symm ▸ ThermalLayout.parallel.tree_nodup p q q
  refine (prefixPhysicalNamedResponse_rearranged D ht p q _ e hn).trans ?_
  exact prefixPhysicalNamedResponse_layout D ht hpq le_rfl hH hC hHb .parallel q

end
end SKSharp.Thermal
