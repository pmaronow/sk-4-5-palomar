module
public import SKUpper.Route.Marked.ThirdNativeScalarParity
import all SKUpper.Route.Marked.ThirdNativeColorCut
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup FiniteTerminalGenealogy
namespace SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
open private ThirdNative.reservedSpinProduct_pairs from SKUpper.Route.Marked.ThirdNativeColorCut

private theorem root_dirac {D : Trial} (law : ScalarCutDomain D) :
    rowRoot (responseScalarRow D) = Measure.dirac 0 := by
  have zero (g : Couplings 1) : g = 0 := by
    funext e
    exact ((ne_of_lt e.property) (Subsingleton.elim _ _)).elim
  let P := rowRoot (responseScalarRow D)
  let _ : IsProbabilityMeasure P := (Marked.normalizedRowLawsV3.1 1 _ law.row).1
  apply Measure.ext
  intro V hV
  by_cases h : (0 : Couplings 1) ∈ V
  · have he : V = univ := by ext g; simpa only [zero g, mem_univ, iff_true] using h
    change P V = _
    simp [he]
  · have he : V = ∅ := by ext g; simpa only [zero g, mem_empty_iff_false, iff_false] using h
    rw [he, measure_empty, measure_empty]

set_option maxHeartbeats 600000 in

theorem pairs_eq_treeValue {D : Trial} (law : ScalarCutDomain D) {k : ℕ} (G : OriginalTree k)
    (P : List (Fin k × Fin k)) :
    colorMoment D G (pairBitProduct P) =
      reservedScalarTreeValueV5 D 0 (varianceMap D ∘ G.level) G.tree
        (pairArguments (labeledCutPairs G P)) 0 := by
  let rows := Marked.normalizedRowLawsV3.1
  let R := responseScalarRow D
  let Q := varianceMap D ∘ G.level
  let C := fun g => (treeContinuation R g Q G.tree 0).map (Prod.mk g)
  let Z := fun z : Couplings 1 × ReservedScalarRecordsV5 G.tree => pairBitProduct P (SKUpper.Route.namedTerminalBits G 0 z)
  have hZ : Measurable Z := (measurable_of_finite (pairBitProduct P)).comp
    (SKUpper.Route.measurable_namedTerminalBits G 0)
  have hR := law.row
  have hTop : Q 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1, law.one]
  have hMono : Antitone Q := law.mono.comp_antitone G.schedule.1
  have hC : Measurable C := Measure.measurable_of_measurable_coe _ fun S hS => by
    let K₀ : Kernel (Couplings 1) (ReservedScalarRecordsV5 G.tree) := ⟨
      fun g => treeContinuation R g Q G.tree 0,
      ((rows 1 R hR).2.2.2.1 G.depth Q G.tree).1.comp (measurable_id.prodMk measurable_const)⟩
    have fin (g : Couplings 1) : IsFiniteMeasure (K₀ g) := by
      let _ := ((rows 1 R hR).2.2.2.1 G.depth Q G.tree).2 hTop hMono g 0
      change IsFiniteMeasure (treeContinuation R g Q G.tree 0)
      infer_instance
    have h := Kernel.measurable_kernel_prodMk_left_of_finite (κ := K₀) hS fin
    have he (g : Couplings 1) : (C g) S = (K₀ g) (Prod.mk g ⁻¹' S) :=
      Measure.map_apply measurable_prodMk_left hS
    simp_rw [he]
    exact h
  change (∫ z, Z z ∂(rowRoot R).bind C) = _
  rw [law.root_dirac, Measure.dirac_bind hC]
  rw [show C 0 = (treeContinuation R 0 Q G.tree 0).map (Prod.mk 0) from rfl,
    integral_map measurable_prodMk_left.aemeasurable hZ.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall fun y => (ThirdNative.reservedSpinProduct_pairs G P y).symm

theorem pairs_unit {D : Trial} (law : ScalarCutDomain D) {k : ℕ} (G : OriginalTree k)
    (P : List (Fin k × Fin k)) : |colorMoment D G (pairBitProduct P)| ≤ 1 := by
  have hTop : (varianceMap D ∘ G.level) 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1, law.one]
  have hMono : Antitone (varianceMap D ∘ G.level) :=
    law.mono.comp_antitone G.schedule.1
  rw [pairs_eq_treeValue law]
  exact law.bound _ hMono G.tree _ 0

theorem pairs_cut {D : Trial} (law : ScalarCutDomain D) {k : ℕ} (G : OriginalTree k) (cut : ForkCut G.tree)
    (P : List (Fin k × Fin k)) (hSize : P.length ≤ 4)
    (located : ∀ p ∈ labeledCutPairs G P, (cut.side p.1).isSome = (cut.side p.2).isSome)
    (odd : (-1 : ℝ)^((labeledCutPairs G P).countP fun p => decide (cut.side p.1 ≠ cut.side p.2)) = -1) :
    |colorMoment D G (pairBitProduct P)| ≤ cutCost D 8 * (varianceMap D (G.level cut.index) : ℝ) := by
  let Q := varianceMap D ∘ G.level
  have hTop : Q 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1, law.one]
  have hMono : Antitone Q := law.mono.comp_antitone G.schedule.1
  have hZero : Q G.depth = 0 := by
    change varianceMap D (G.level G.depth) = 0
    rw [G.schedule.2.2, law.zero]
  obtain ⟨hl,hr⟩ := cut.pair_parity (labeledCutPairs G P) located
  have h := oddCut Marked.normalizedRowLawsV3.1 Marked.rowSemigroupV3 D law Q hTop hMono cut 8
    (pairArguments (labeledCutPairs G P))
    (by rw [pairArguments_length]; simp only [labeledCutPairs,List.length_map]; omega)
    (hl.trans odd) (hr.trans odd)
  rw [pairs_eq_treeValue law]
  unfold scalarCutReadout at h
  rw [hZero, Marked.edgeEndpoint_self, integral_dirac] at h
  exact h

theorem twoColors_cut {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (law : ScalarCutDomain D) {k : ℕ} (H : HistoryTree k) (cut : ForkCut H.original.tree)
    (P : Fin 2 → List (Fin k × Fin k)) (c : Fin 2) (hSize : (P c).length ≤ 4)
    (located : ∀ p ∈ labeledCutPairs H.original (P c),
      (cut.side p.1).isSome = (cut.side p.2).isSome)
    (odd : (-1 : ℝ)^((labeledCutPairs H.original (P c)).countP fun p =>
      decide (cut.side p.1 ≠ cut.side p.2)) = -1) :
    |originalTestValue D (sourceFace 0 0) H.original (fun σ =>
      pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
      pairBitProduct (P 1) (fun i => σ i (probeSite D 1)))| ≤
      cutCost D 8 * (varianceMap D (H.original.level cut.index) : ℝ) := by
  rw [zeroColors_product dom, abs_mul]
  have h := pairs_cut law H.original cut (P c) hSize located odd
  fin_cases c
  · exact (mul_le_of_le_one_right (abs_nonneg _)
      (pairs_unit law H.original (P 1))).trans h
  · exact (mul_le_of_le_one_left (abs_nonneg _)
      (pairs_unit law H.original (P 0))).trans h

end SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
