module
public import SKUpper.Route.Marked.ThirdNativeColorProduct
public import SKUpper.Route.Marked.ThirdNativeOddRoster
import all SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup
namespace SKUpper.Route.MarkedHeat.ThirdNative

open private root_couplingsV5 from SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

def pairBitProduct {k : ℕ} (P : List (Fin k × Fin k)) (bits : Fin k → Bool) : ℝ :=
  (P.map fun p => Paper.spinSign (bits p.1) * Paper.spinSign (bits p.2)).prod

def labeledCutPairs {k : ℕ} (G : OriginalTree k) (P : List (Fin k × Fin k)) :
    List (SpinAddress G.tree × SpinAddress G.tree) :=
  P.map fun p => (G.labels p.1, G.labels p.2)

private theorem reservedSpinProduct_pairs {k : ℕ} (G : OriginalTree k)
    (P : List (Fin k × Fin k)) (y : ReservedScalarRecordsV5 G.tree) :
    reservedScalarSpinProductV5 G.tree (pairArguments (labeledCutPairs G P)) y =
      pairBitProduct P (fun i => (spinAt (G.labels i) y : Configuration 1) 0) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change Paper.spinSign ((spinAt (G.labels p.1) y : Configuration 1) 0) *
      (Paper.spinSign ((spinAt (G.labels p.2) y : Configuration 1) 0) *
        reservedScalarSpinProductV5 G.tree (pairArguments (labeledCutPairs G P)) y) = _
    rw [ih, ← mul_assoc]
    rfl

set_option maxHeartbeats 600000 in

theorem colorMoment_pairs_eq_treeValue (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} (G : OriginalTree k)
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
  have hR := responseScalarRow_admissibleV5 D clock mass
  have hTop : Q 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1, clock.2.2.2.2.2.2.1]
  have hMono : Antitone Q := clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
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
  rw [root_couplingsV5 rows D clock mass, Measure.dirac_bind hC]
  rw [show C 0 = (treeContinuation R 0 Q G.tree 0).map (Prod.mk 0) from rfl,
    integral_map measurable_prodMk_left.aemeasurable hZ.aestronglyMeasurable]
  apply integral_congr_ae
  exact .of_forall fun y => (reservedSpinProduct_pairs G P y).symm

theorem colorMoment_pairs_abs_le_one (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} (G : OriginalTree k)
    (P : List (Fin k × Fin k)) : |colorMoment D G (pairBitProduct P)| ≤ 1 := by
  have hTop : (varianceMap D ∘ G.level) 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1, clock.2.2.2.2.2.2.1]
  have hMono : Antitone (varianceMap D ∘ G.level) :=
    clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
  rw [colorMoment_pairs_eq_treeValue D clock mass]
  exact reservedScalarTreeValue_absV5 Marked.normalizedRowLawsV3.1 D clock mass 0 _
    hTop hMono G.tree _ 0

theorem colorMoment_pairs_abs_le_cut (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} (G : OriginalTree k) (cut : ForkCut G.tree)
    (P : List (Fin k × Fin k)) (hSize : P.length ≤ 4)
    (located : ∀ p ∈ labeledCutPairs G P, (cut.side p.1).isSome = (cut.side p.2).isSome)
    (odd : (-1 : ℝ)^((labeledCutPairs G P).countP fun p => decide (cut.side p.1 ≠ cut.side p.2)) = -1) :
    |colorMoment D G (pairBitProduct P)| ≤ cutCost D 8 * (varianceMap D (G.level cut.index) : ℝ) := by
  let Q := varianceMap D ∘ G.level
  have hTop : Q 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1, clock.2.2.2.2.2.2.1]
  have hMono : Antitone Q := clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
  have hZero : Q G.depth = 0 := by
    change varianceMap D (G.level G.depth) = 0
    rw [G.schedule.2.2, clock.2.2.2.2.2.1]
  have h := cubicCut_of_oddCrossings D clock mass 0 Q hTop hMono cut (labeledCutPairs G P)
    (by simpa only [labeledCutPairs, List.length_map] using hSize) located odd
  rw [colorMoment_pairs_eq_treeValue D clock mass]
  unfold scalarCutReadout at h
  rw [hZero, Marked.edgeEndpoint_self, integral_dirac] at h
  exact h

theorem zeroColors_pairs_abs_le_cut {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} (H : HistoryTree k) (cut : ForkCut H.original.tree)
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
  have h := colorMoment_pairs_abs_le_cut D clock mass H.original cut (P c) hSize located odd
  fin_cases c
  · exact (mul_le_of_le_one_right (abs_nonneg _)
      (colorMoment_pairs_abs_le_one D clock mass H.original (P 1))).trans h
  · exact (mul_le_of_le_one_left (abs_nonneg _)
      (colorMoment_pairs_abs_le_one D clock mass H.original (P 0))).trans h

theorem cutCost_mul_time_eq_mul_variance (D : Trial) (nmax : ℕ) (q : Level) :
    cutCost D nmax * (varianceMap D q : ℝ) =
      ((nmax : ℝ) * Real.exp (scalarSpeed D)) ^ 2 * (2 + 2 * scalarSpeed D) *
        (scalarSpeed D * (varianceMap D q : ℝ)) := by
  unfold cutCost
  ring

end SKUpper.Route.MarkedHeat.ThirdNative
