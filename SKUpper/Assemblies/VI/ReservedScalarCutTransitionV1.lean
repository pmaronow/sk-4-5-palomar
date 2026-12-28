module
public import SKUpper.Assemblies.VI.ReservedScalarTreeRegularityV5
public import SKUpper.MarkedAdapters.NativeTerminalForkV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon

set_option maxHeartbeats 800000

namespace SKUpper.Route

def scalarCutTransition (D : Trial) (g : Couplings 1) (a b : Level)
    (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, F (y 0) ∂edgeEndpoint (responseScalarRow D) g a b (fun _ => x)

private theorem measurable_scalarCutEndpoint (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (a b : Level) : Measurable (edgeEndpoint (responseScalarRow D) g a b) :=
  (Marked.measurable_edgeEndpoint _ (fun i => (hR.2.2.2 i).2.1.measurable)).comp
    (show Measurable (fun x : Fin 1 → ℝ => (g,a,b,x)) by fun_prop)

theorem measurable_scalarCutTransition (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (a b : Level) (F : ℝ → ℝ) (hF : Measurable F) :
    Measurable (scalarCutTransition D g a b F) :=
  ((hF.comp (measurable_pi_apply 0)).stronglyMeasurable.integral_kernel
    (κ := ⟨fun x => edgeEndpoint (responseScalarRow D) g a b (fun _ => x),
      (measurable_scalarCutEndpoint D hR g a b).comp
        (Measurable.of_eval fun _ => measurable_id)⟩)).measurable

private theorem scalarCutEndpoint_probability (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (a b : Level) (hab : a ≤ b) (x : Fin 1 → ℝ) :
    IsProbabilityMeasure (edgeEndpoint (responseScalarRow D) g a b x) :=
  ((Marked.restartKernel_of_rowKernel Marked.normalizedRowLawsV3.1) 1
    (responseScalarRow D) hR).2 g a b x hab |>.1

theorem scalarCutTransition_const (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (a b : Level) (hab : a ≤ b) (c x : ℝ) :
    scalarCutTransition D g a b (fun _ => c) x = c := by
  let _ := scalarCutEndpoint_probability D hR g a b hab (fun _ => x)
  simp [scalarCutTransition]

theorem scalarCutTransition_abs_le_one (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (a b : Level) (hab : a ≤ b) (F : ℝ → ℝ) (hF : ∀ z, |F z| ≤ 1) (x : ℝ) :
    |scalarCutTransition D g a b F x| ≤ 1 := by
  let _ := scalarCutEndpoint_probability D hR g a b hab (fun _ => x)
  simpa [scalarCutTransition, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (f := fun y : Fin 1 → ℝ => F (y 0)) (C := (1 : ℝ))
      (μ := edgeEndpoint (responseScalarRow D) g a b (fun _ => x))
      (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hF (y 0))

theorem scalarCutTransition_self (D : Trial) (g : Couplings 1) (a : Level)
    (F : ℝ → ℝ) (hF : Measurable F) (x : ℝ) :
    scalarCutTransition D g a a F x = F x := by
  rw [scalarCutTransition, Marked.edgeEndpoint_self]
  exact integral_dirac' (fun y : Fin 1 → ℝ => F (y 0)) _
    (hF.comp (measurable_pi_apply 0)).stronglyMeasurable

theorem scalarCutTransition_comp (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c)
    (F : ℝ → ℝ) (hF : Measurable F) (hB : ∀ z, |F z| ≤ 1) (x : ℝ) :
    scalarCutTransition D g a b (scalarCutTransition D g b c F) x =
      scalarCutTransition D g a c F x := by
  let E := edgeEndpoint (responseScalarRow D) g
  let P := E a b (fun _ => x)
  let _ := scalarCutEndpoint_probability D hR g a b hab (fun _ => x)
  have next (y : Fin 1 → ℝ) : y = fun _ => y 0 :=
    funext fun i => congrArg y (Subsingleton.elim i 0)
  change (∫ y, (∫ z, F (z 0) ∂E b c (fun _ => y 0)) ∂P) =
    ∫ z, F (z 0) ∂E a c (fun _ => x)
  simp_rw [← next]
  rw [show E a c (fun _ => x) = P.bind (E b c) from
    (Marked.rowSemigroupV3 1 (responseScalarRow D) hR g a b c (fun _ => x) hab hbc).2.symm]
  exact (reservedScalarProbability_integral_bindV5 P (E b c)
    (measurable_scalarCutEndpoint D hR g b c) (scalarCutEndpoint_probability D hR g b c hbc)
    _ (hF.comp (measurable_pi_apply 0)) (fun y => hB (y 0))).symm

theorem scalarCutTransition_eq_expectation
    (D : Trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (a b : Level) (hab : a ≤ b) (F : ℝ → ℝ) (hF : Measurable F) (x : ℝ) :
    scalarCutTransition D g a b F x = scalarTransitionExpectation (Real.sqrt (scalarSpeed D))
      (imageProfile D) a b hab F x := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  have hβ : β ≠ 0 := Real.sqrt_ne_zero'.mpr clock.2.2.1
  rw [scalarCutTransition, ← integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
    hF.aestronglyMeasurable, responseScalarEdgeEndpoint_eq_nativeV5 D clock mass g a b hab x,
    scalarTransitionKernel, independentNoiseKernel_apply _ _
      (measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab)]
  exact integral_map
    ((measurable_parisiPhysicalRestartEndpoint β hβ μ a b hab).comp
      (measurable_const.prodMk measurable_id)).aemeasurable hF.aestronglyMeasurable

theorem reservedScalarTreeValue_tiedAdvance
    (rows : RowKernelStatement) (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (g : Couplings 1) (Q : ℕ → Level)
    (top : Q 0 = 1) (mono : Antitone Q) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (tie : Q (d+1) = Q d) (x : ℝ) :
    reservedScalarTreeValueV5 D g Q (.advance T) L x = reservedScalarTreeValueV5 D g Q T L x := by
  have hF := (reservedScalarTreeValue_regularityV5 rows D clock mass g Q top mono T L).1.continuous.measurable
  rw [reservedScalarTreeValue_advance_edgeV5 rows D clock mass g Q top mono, tie]
  exact scalarCutTransition_self D g (Q d) _ hF x

end SKUpper.Route
