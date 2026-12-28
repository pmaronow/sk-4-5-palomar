module
public import SKUpper.Assemblies.III.RouteSingleForkNativeScalarFactors

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy MeasureTheory ProbabilityTheory

namespace SKUpper.Route.NativeCut
open Marked

theorem labeledScalarProduct_measurable {I : Type*} (marks : List I) :
    Measurable (labeledScalarProduct marks) := by
  induction marks with
  | nil => exact measurable_const
  | cons i marks ih =>
    let f (v : I → Configuration 1) := Paper.spinSign (v i 0)
    have hf : Measurable f := (measurable_of_finite (fun σ : Configuration 1 =>
      Paper.spinSign (σ 0))).comp (measurable_pi_apply i)
    exact hf.mul ih

private theorem scalarFactor_integral_eq {d : ℕ} (U : FiniteTerminalGenealogy d)
    (R : CascadeRow 1) (hR : AdmissibleRow R) (clock : ℕ → Level) (hc : Antitone clock)
    (marks : List (SpinAddress U)) (x : RowEntrance 1) :
    (∫ z, labeledScalarProduct marks z ∂terminalKernel R clock U x) =
      ∫ z, labeledScalarProduct marks (labelTerminalSamples U z)
        ∂rowSpinKernel R clock (rowScheduleKernel R clock) U x := by
  rw [terminalKernel_eq_rowSpinKernel R hR clock hc,
    Kernel.map_apply _ (labelTerminalSamples_measurable U),
    integral_map (labelTerminalSamples_measurable U).aemeasurable
      (labeledScalarProduct_measurable marks).aestronglyMeasurable]

theorem childScalarMean_measurable {d : ℕ} {U : FiniteTerminalGenealogy d} {anchor : ℕ → Level}
    (R : CascadeRow 1) (hR : AdmissibleRow R) (clock : ℕ → Level) (hc : Antitone clock)
    (marks : List (SpinAddress U)) (C : ChildBlock anchor U) :
    Measurable (fun x => childScalarMean R clock marks x C) := by
  let _ := terminalKernel_markov R hR clock hc C.tree
  simp_rw [childScalarMean,← scalarFactor_integral_eq C.tree R hR clock hc]
  exact ((labeledScalarProduct_measurable (C.child.blockMarks marks)).stronglyMeasurable.integral_kernel
    (κ := terminalKernel R clock C.tree)).measurable

theorem childScalarMean_abs_le {d : ℕ} {U : FiniteTerminalGenealogy d} {anchor : ℕ → Level}
    (R : CascadeRow 1) (hR : AdmissibleRow R) (clock : ℕ → Level) (hc : Antitone clock)
    (marks : List (SpinAddress U)) (C : ChildBlock anchor U) (x : RowEntrance 1) :
    |childScalarMean R clock marks x C| ≤ 1 := by
  let _ := terminalKernel_markov R hR clock hc C.tree
  let _ := (terminalKernel_markov R hR clock hc C.tree).isProbabilityMeasure x
  rw [childScalarMean,← scalarFactor_integral_eq C.tree R hR clock hc]
  have H : ∀ᵐ z ∂terminalKernel R clock C.tree x,
      ‖labeledScalarProduct (C.child.blockMarks marks) z‖ ≤ 1 := .of_forall fun z => by
    rw [Real.norm_eq_abs]
    exact labeledScalarProduct_abs_le _ _
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const H

theorem childScalarMean_transport {d : ℕ} {U : FiniteTerminalGenealogy d} {anchor : ℕ → Level}
    (R : CascadeRow 1) (hR : AdmissibleRow R) (clock nextClock : ℕ → Level)
    (h0 : clock 0 = 1) (hn0 : nextClock 0 = 1) (hc : Antitone clock) (hn : Antitone nextClock)
    (marks : List (SpinAddress U)) (C : ChildBlock anchor U)
    (fixed : ForkTimesFixed clock nextClock C.tree) (hab : clock C.depth ≤ nextClock C.depth)
    (x : RowEntrance 1) :
    childScalarMean R clock marks x C =
      ∫ y, childScalarMean R nextClock marks y C ∂rowFieldEndpointV3 R (clock C.depth) (nextClock C.depth) x := by
  let f := labeledScalarProduct (C.child.blockMarks marks)
  let _ := terminalKernel_markov R hR nextClock hn C.tree
  let _ := nativeEndpoint_markov R hR _ _ hab
  rw [childScalarMean,← scalarFactor_integral_eq C.tree R hR clock hc]
  simp_rw [childScalarMean,← scalarFactor_integral_eq C.tree R hR nextClock hn]
  apply terminalKernel_transport_integral C.tree R hR clock nextClock h0 hn0 hc hn fixed hab (fun _ : Unit => f)
    (s := ())
  intro _ y
  let _ : IsMarkovKernel (terminalKernel R nextClock C.tree ∘ₖ
      rowFieldEndpointV3 R (clock C.depth) (nextClock C.depth)) := inferInstance
  let _ : IsProbabilityMeasure ((terminalKernel R nextClock C.tree ∘ₖ
      rowFieldEndpointV3 R (clock C.depth) (nextClock C.depth)) y) := inferInstance
  exact (integrable_const (1 : ℝ)).mono' (labeledScalarProduct_measurable _).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact labeledScalarProduct_abs_le _ _)

end SKUpper.Route.NativeCut
