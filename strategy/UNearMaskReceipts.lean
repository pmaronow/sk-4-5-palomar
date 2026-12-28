module
public import UActualCurvatureRemoval
public import UActualHeightGeometry

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical

namespace SKSharp
noncomputable section

theorem actualFree_atomless {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  have hz := mass.2.2.2.2.2.1 (varianceMap D q)
  have hpre : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext z
    simp only [mem_preimage,mem_singleton_iff,clock.2.2.2.2.1.injective.eq_iff]
  rw [imageFreeMeasure,Measure.map_apply clock.2.2.2.2.1.monotone.measurable (measurableSet_singleton _),
    hpre] at hz
  exact hz

theorem scalarPrimitiveBV_control {P : Level → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p, ENNReal.ofReal |P p| + eVariationOn P univ ≤ ENNReal.ofReal L) :
    BddAbove (range fun p => |P p|) ∧ eVariationOn P univ < ⊤ ∧ scalarPrimitiveBV P ≤ L := by
  let V := eVariationOn P univ
  have hV : V < ⊤ := ((le_add_left (a := V) le_rfl).trans (h 0)).trans_lt
    ENNReal.ofReal_lt_top
  have hAdd (p : Level) : |P p| + V.toReal ≤ L := by
    have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h p)
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hV.ne,ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_ofReal hL] at hp
  have hSup : ∀ x ∈ range (fun p => |P p|), x ≤ L-V.toReal := by
    rintro _ ⟨p, rfl⟩
    exact le_sub_iff_add_le.mpr (hAdd p)
  refine ⟨⟨_,hSup⟩,hV,?_⟩
  unfold scalarPrimitiveBV
  exact le_sub_iff_add_le.mp (csSup_le (range_nonempty _) hSup)

theorem physicalTest_receipt {D : Trial} {i : ℕ} {far C : ℝ} {J : Set Level}
    (hNear : ScalarNearBandOn D i far C) (hJ : MeasurableSet J)
    (hSub : J ⊆ scalarNearBand D i far) :
    let E := varianceMap D ⁻¹' J ∩ physicalInterior
    MeasurableSet E ∧ E ⊆ hardNear D i far ∩ physicalInterior ∧
      scalarTestMeasure D J ≤ freeMeasure D ∧
      (scalarTestMeasure D J).real univ ≤ 2*bandValue D.s i := by
  intro E
  have hInt : MeasurableSet (physicalInterior : Set Level) := by
    change MeasurableSet ({q : Level | 0 < (q : ℝ)} ∩ {q : Level | (q : ℝ) < 1})
    exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hSub' : E ⊆ hardNear D i far ∩ physicalInterior := by
    intro q hq
    obtain ⟨p,hp,hpq⟩ := hSub hq.1
    exact ⟨hNear.2.1.injective hpq ▸ hp,hq.2⟩
  have hμ : scalarTestMeasure D J ≤ (freeMeasure D).restrict (cdfBand D i) :=
    Measure.restrict_mono (fun _ h => (hSub' h).1.1) le_rfl
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  exact ⟨(hNear.2.2.1.measurable hJ).inter hInt,hSub',Measure.restrict_le_self,
    (ENNReal.toReal_mono (measure_ne_top _ _) (hμ univ)).trans hNear.2.2.2.2.1⟩

theorem curvatureTest_receipt {D : Trial} {i : ℕ} {far C b : ℝ}
    (hC : 0 < C) (hb : 0 < b) (hNear : ScalarNearBandOn D i far C) :
    let I := scalarNearBand D i far
    let J := testedVariationUnion D I b
    MeasurableSet J ∧ J ⊆ I ∧ ∀ p ∈ J, |rightCurvature D p| ≤ 9*b/4 := by
  intro I J
  obtain ⟨C',_,mesh⟩ := curvatureCutsDyadicCurvatureLegs_of_deps
    curvatureCutsVariationThresholdMesh_of_deps C hC
  obtain ⟨_,_,_,_,_,tests⟩ := mesh D I b (bandValue D.s i) hb (Geometry.bandValue_pos D i) hNear.1
  refine ⟨(tests b hb).1,fun _ h => ?_,?_⟩
  · obtain ⟨_,h,_⟩ := h
    exact h.1
  · intro p hp
    obtain ⟨j,hp,hHit⟩ := hp
    exact ((tests b hb).2.2 j hHit).2.1 p hp

theorem curvatureSelection_receipt {D : Trial} {i : ℕ} {far C H : ℝ}
    (hC : 0 < C) (hH : 0 < H) (hNear : ScalarNearBandOn D i far C) :
    let I := scalarNearBand D i far
    MeasurableSet (curvatureSelection D I H) ∧
      ∀ p ∈ I \ curvatureSelection D I H, |rightCurvature D p| ≤ 2*H := by
  intro I
  obtain ⟨C',_,mesh⟩ := curvatureCutsDyadicCurvatureLegs_of_deps
    curvatureCutsVariationThresholdMesh_of_deps C hC
  obtain ⟨_,_,hMeas,_,hCut,_⟩ := mesh D I H (bandValue D.s i) hH
    (Geometry.bandValue_pos D i) hNear.1
  exact ⟨hMeas,hCut⟩

end
end SKSharp
