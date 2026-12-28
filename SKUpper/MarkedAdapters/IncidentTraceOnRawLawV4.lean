module
public import SKUpper.MarkedAdapters.IncidentWeightedHessianV4
public import SKUpper.MarkedAdapters.IncidentRawRecordTransferV4
import all SKUpper.MarkedAdapters.IncidentWeightedHessianV4
import all SKUpper.MarkedAdapters.IncidentContinuationIntegralV4
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import SKUpper.MarkedAdapters.EuclideanParameterJetsV4
import SKUpper.MarkedAdapters.IncidentRecordSpatialJetsV4
import SKUpper.MarkedAdapters.IncidentLogSpatialJetsV4
import SKUpper.MarkedAdapters.PhysicalRowLawsV4
import SKUpper.Marked.SubdivisionObservedRecords
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped ContDiff NNReal BigOperators

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked.IncidentSpatial

open private continuationLogDensity measurable_continuationLogDensity measurable_readTreeTest
  incident_axis_admissible from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

private theorem selectedLogTrace_measurableV4 {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (p : I → Bool) (L : EuclideanSpace ℝ I → Ω → ℝ)
    (hm : Measurable (fun z : Ω × EuclideanSpace ℝ I => L z.2 z.1))
    (hL : ∀ y, ContDiff ℝ 2 (fun x => L x y)) :
    Measurable (fun z : Ω × EuclideanSpace ℝ I => selectedLogTraceV4 p L z.2 z.1) := by
  have hD := measurable_euclideanFDeriv_familyV4 _ hm (fun y => (hL y).differentiable (by norm_num))
  have hd (y : Ω) : Differentiable ℝ (fderiv ℝ (fun x => L x y)) :=
    ((hL y).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hH := measurable_euclideanFDeriv_familyV4 _ hD hd
  unfold selectedLogTraceV4
  apply Finset.measurable_sum
  intro e _
  by_cases he : p e = true
  · simp only [ite_eq_left he]
    let v := EuclideanSpace.basisFun I ℝ e
    have hm₁ := (ContinuousLinearMap.measurable_apply v).comp hD
    have hm₂ := (ContinuousLinearMap.measurable_apply v).comp ((ContinuousLinearMap.measurable_apply v).comp hH)
    exact (hm₁.pow_const 2).add hm₂
  · simpa only [ite_eq_right he] using (measurable_const (a := (0 : ℝ)))

private theorem selectedLogTrace_norm_leV4 {I Ω : Type} [Fintype I]
    (p : I → Bool) (L : EuclideanSpace ℝ I → Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ y, SpatialLogJetsV4 (fun x => L x y) C) (g : EuclideanSpace ℝ I) (y : Ω) :
    ‖selectedLogTraceV4 p L g y‖ ≤ (Fintype.card I : ℝ)*(C^2+C) := by
  let A := fderiv ℝ (fun u => L u y) g
  let B := fderiv ℝ (fderiv ℝ (fun u => L u y)) g
  have ha : ‖A‖ ≤ C := by simpa only [norm_iteratedFDeriv_one] using (hL y).2 1 le_rfl (by decide) g
  have hb : ‖B‖ ≤ C := by
    simpa only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] using (hL y).2 2 (by decide) le_rfl g
  unfold selectedLogTraceV4
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e : I, (C^2+C) := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : p e = true
      · rw [ite_eq_left he]
        let v := EuclideanSpace.basisFun I ℝ e
        have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun I ℝ).orthonormal.norm_eq_one e
        have hAv : ‖A v‖ ≤ C := (A.le_opNorm v).trans (by rw [hv,mul_one]; exact ha)
        have hBv : ‖B v‖ ≤ C := (B.le_opNorm v).trans (by rw [hv,mul_one]; exact hb)
        have hBvv : ‖B v v‖ ≤ C := ((B v).le_opNorm v).trans (by rw [hv,mul_one]; exact hBv)
        change ‖(A v)^2 + B v v‖ ≤ C^2+C
        apply (norm_add_le _ _).trans
        rw [norm_pow]
        exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hAv 2) hBvv
      · rw [ite_eq_right he,norm_zero]
        positivity
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def selectedRawTracePayoffV4 (D : Trial) (S : CascadeRow ((D.N-1)+2))
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) (p : Edge ((D.N-1)+2) → Bool) (t : ℝ)
    (z : RawSample ((D.N-1)+2) G.tree) : ℝ :=
  readTreeTest D G P z.2 * selectedLogTraceV4 p (completeContinuationLogV4 S G.level G.tree 0)
    (gaussianSelectedScale p t (WithLp.toLp 2 z.1)) z.2

private theorem completeContinuationLog_controlV4 {m d : ℕ} (S : CascadeRow m)
    (hS : AdmissibleRow S) (q : ℕ → Level) (hq : Antitone q) (T : FiniteTerminalGenealogy d) :
    let L := completeContinuationLogV4 S q T 0
    Measurable (fun z : RowRecords m T × EuclideanSpace ℝ (Edge m) => L z.2 z.1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y, SpatialLogJetsV4 (fun g => L g y) C := by
  intro L
  let U := fun g : EuclideanSpace ℝ (Edge m) => S.s * rowPotential S (WithLp.ofLp g) 0 0
  let l := fun (g : EuclideanSpace ℝ (Edge m)) y => continuationLogDensity S (WithLp.ofLp g) q T 0 y
  have hEq (g) (y) : L g y = U g + l g y := rfl
  have hc (i : Fin m) : Monotone (S.clock i) := (hS.2.2.2 i).2.1
  obtain ⟨B,hB,hBJ⟩ := rowPotential_disorderJetsV4 S hc
  have hU : SpatialLogJetsV4 U (|S.s| * B) := (hBJ 0 0).scale _
  obtain ⟨C,hC⟩ := continuationSpatialLogControlV4 m S hS d q hq T
  have hJ (y) : SpatialLogJetsV4 (fun g => L g y) (|S.s| * B + C) := by
    simp_rw [hEq]
    apply hU.add
    refine ⟨(hC 0 y).1,fun j hj h2 => ?_⟩
    interval_cases j
    · simpa only [norm_iteratedFDeriv_one] using (hC 0 y).2.1
    · simpa only [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] using (hC 0 y).2.2
  have hmL : Measurable (fun z : RowRecords m T × EuclideanSpace ℝ (Edge m) => L z.2 z.1) := by
    simp_rw [hEq]
    apply (hU.1.continuous.measurable.comp measurable_snd).add
    exact (measurable_continuationLogDensity S q T (fun i => (hc i).measurable)).comp
      ((((WithLp.measurable_ofLp 2 (Couplings m)).comp measurable_snd).prodMk measurable_const).prodMk measurable_fst)
  exact ⟨hmL, |S.s| * B + C, by positivity, hJ⟩

private theorem selectedRawTracePayoff_controlV4 (D : Trial) (S : CascadeRow ((D.N-1)+2))
    (hS : AdmissibleRow S) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (p : Edge ((D.N-1)+2) → Bool) (t : ℝ) :
    let F := selectedRawTracePayoffV4 D S G P p t
    Measurable F ∧ ∃ A : ℝ, ∀ z, ‖F z‖ ≤ A := by
  intro F
  let m := (D.N-1)+2
  let L := completeContinuationLogV4 S G.level G.tree 0
  let w := gaussianSelectedScale p t
  obtain ⟨hmL,H,hH,hJ⟩ := completeContinuationLog_controlV4 S hS G.level G.schedule.1 G.tree
  have hscale : Measurable (fun z : RawSample m G.tree => w (WithLp.toLp 2 z.1)) :=
    w.continuous.measurable.comp ((WithLp.measurable_toLp 2 (Couplings m)).comp measurable_fst)
  have hRead : Measurable (fun z : RawSample m G.tree => readTreeTest D G P z.2) :=
    (measurable_readTreeTest D G P).comp measurable_snd
  have hSelect : Measurable (fun z : RawSample m G.tree => selectedLogTraceV4 p L (w (WithLp.toLp 2 z.1)) z.2) := by
    let Z : RawSample m G.tree → RowRecords m G.tree × EuclideanSpace ℝ (Edge m) :=
      fun z => (z.2,w (WithLp.toLp 2 z.1))
    have hmZ : Measurable Z := measurable_snd.prodMk hscale
    have hmS : Measurable (fun z : RowRecords m G.tree × EuclideanSpace ℝ (Edge m) =>
        selectedLogTraceV4 p L z.2 z.1) :=
      selectedLogTrace_measurableV4 (I := Edge m) (Ω := RowRecords m G.tree) p L hmL (fun y => (hJ y).1)
    change Measurable ((fun z : RowRecords m G.tree × EuclideanSpace ℝ (Edge m) =>
      selectedLogTraceV4 p L z.2 z.1) ∘ Z)
    exact hmS.comp hmZ
  obtain ⟨A,hA⟩ := (Set.finite_range fun σ => ‖P σ‖).bddAbove
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA ⟨fun _ => fun _ => false,rfl⟩)
  refine ⟨hRead.mul hSelect,A*((Fintype.card (Edge m) : ℝ)*(H^2+H)),fun z => ?_⟩
  have hB : ‖readTreeTest D G P z.2‖ ≤ A := hA ⟨_,rfl⟩
  have hNorm : ‖selectedLogTraceV4 p L (w (WithLp.toLp 2 z.1)) z.2‖ ≤ (Fintype.card (Edge m) : ℝ)*(H^2+H) :=
    selectedLogTrace_norm_leV4 (I := Edge m) (Ω := RowRecords m G.tree) p L H hH hJ (w (WithLp.toLp 2 z.1)) z.2
  change ‖readTreeTest D G P z.2 * selectedLogTraceV4 p L (w (WithLp.toLp 2 z.1)) z.2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul hB hNorm (norm_nonneg _) hA₀

theorem gaussianHeatTrace_weightedTreeTest_eq_rawLawV4
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let S := incidentOnlyRow D ζ color 1
    let R := incidentOnlyRow D ζ color t
    let p := incidentMask D color
    gaussianHeatTrace p (weightedTreeTest D S G P) t =
      (1/2 : ℝ) * (rootNormalizer R * ∫ z, selectedRawTracePayoffV4 D S G P p t z ∂rawLaw R G.level G.tree) := by
  intro S R p
  have rows : ∀ η : SourceParameters, AdmissibleRow (twoProbeRow D η) :=
    (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1
  have hS : AdmissibleRow S := incident_axis_admissible D ζ color rows 1
  have hR : AdmissibleRow R := incident_axis_admissible D ζ color rows t
  obtain ⟨hmF,C,hF⟩ := selectedRawTracePayoff_controlV4 D S hS G P p t
  rw [gaussianHeatTrace_weightedTreeTest_eqV4 D S hS G P p t]
  have h := selectedIncidentRawRecord_integralV4 D ζ color ht hR G.level G.schedule.1 G.tree
    (selectedRawTracePayoffV4 D S G P p t) hmF C hF
  have hh := congrArg (fun x : ℝ => (1/2 : ℝ) * x) h
  simpa only [selectedRawTracePayoffV4,WithLp.toLp_ofLp] using hh

end SKUpper.Marked.IncidentSpatial
