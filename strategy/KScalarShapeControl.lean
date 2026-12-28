module
public import KScalarTreeMark
public import HeatCompactChooseMeasure

@[expose] public section

open MeasureTheory Set Filter Paper QuantitativeFollowup SKSharp.Heat CompactShape

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

abbrev ScalarTreeParameters := Paper.ParisiMeasure × Paper.Overlap × ℝ

mutual
  theorem continuous_scalarTreeValue_of_shape (β : ℝ) (T : CompactShape X) :
      Continuous (fun p : ScalarTreeParameters×clocks T =>
        scalarTreeValue β p.1.1 p.1.2.1 (realize T p.2) p.1.2.2) := by
    cases T with
    | leaf marks =>
      by_cases h : marks.card % 2 = 0
      · simp only [realize,scalarTreeValue,h,ite_true]
        exact continuous_const
      · simp only [realize,scalarTreeValue,h,ite_false,scalarMagnetization]
        have hc : Continuous (fun p : ScalarTreeParameters×Unit => (p.1.1,((p.1.2.1:ℝ),p.1.2.2))) := by fun_prop
        simpa only [Function.comp_def] using (continuous_parisiGradient_measure_joint β).comp hc
    | fork cs =>
      let Z := ScalarTreeParameters×(ClockLevel×forestClocks cs)
      let _ : SecondCountableTopology (forestClocks cs) := forestClockSecondCountable cs
      let M (z : Z) := z.1.1
      let a (z : Z) := z.1.2.1
      let b (z : Z) := z.2.1
      let x (z : Z) := z.1.2.2
      have hM : Continuous M := continuous_fst.comp continuous_fst
      have ha : Continuous a := continuous_fst.comp (continuous_snd.comp continuous_fst)
      have hb : Continuous b := continuous_fst.comp continuous_snd
      have hx : Continuous x := continuous_snd.comp (continuous_snd.comp continuous_fst)
      let F (z : Z) (y : ℝ) := scalarForestValue β (M z) (max (a z) (b z)) (realizeForest cs z.2.2) y
      have hF : Continuous (Function.uncurry F) := by
        have h : Continuous (fun p : Z×ℝ => ((M p.1,max (a p.1) (b p.1),p.2),p.1.2.2) :
            _ → ScalarTreeParameters×forestClocks cs) :=
          ((hM.comp continuous_fst).prodMk (((ha.max hb).comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_fst))
        simpa only [F,Function.uncurry_def,Function.comp_def] using (continuous_scalarForestValue_of_shape β cs).comp h
      have hB (z : Z) (y : ℝ) : ‖F z y‖ ≤ 1 :=
        (scalarForestValue_control β (M z) (realizeForest cs z.2.2) (max (a z) (b z))).2 y
      change Continuous (fun z : Z => compactTransition β (M z) (a z) (b z) (F z) (x z))
      exact continuous_compactTransition_family β M hM a b ha hb x hx F hF hB
  termination_by structural T

  theorem continuous_scalarForestValue_of_shape (β : ℝ) (cs : CompactForestShape X) :
      Continuous (fun p : ScalarTreeParameters×forestClocks cs =>
        scalarForestValue β p.1.1 p.1.2.1 (realizeForest cs p.2) p.1.2.2) := by
    cases cs with
    | nil =>
      simp only [realizeForest,scalarForestValue]
      exact continuous_const
    | cons T rest =>
      have hT : Continuous (fun p : ScalarTreeParameters×(clocks T×forestClocks rest) =>
          (p.1,p.2.1)) := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hr : Continuous (fun p : ScalarTreeParameters×(clocks T×forestClocks rest) =>
          (p.1,p.2.2)) := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have h₁ := (continuous_scalarTreeValue_of_shape β T).comp hT
      have h₂ := (continuous_scalarForestValue_of_shape β rest).comp hr
      simp only [realizeForest,scalarForestValue]
      exact h₁.mul h₂
  termination_by structural cs
end

theorem continuous_scalarRootValue_of_shape (β : ℝ) (μ : Paper.ParisiMeasure) (T : CompactShape X) :
    Continuous (fun q : clocks T => scalarRootValue β μ (realize T q)) := by
  have h : Continuous (fun q : clocks T => ((μ,0,0),q) : _ → ScalarTreeParameters×clocks T) :=
    continuous_const.prodMk continuous_id
  simpa only [Function.comp_def,id_eq,scalarRootValue] using (continuous_scalarTreeValue_of_shape β T).comp h

theorem scalarRootValue_testMeasurable (β : ℝ) (μ : Paper.ParisiMeasure) :
    TreeTestMeasurable (fun _ : Unit => fun T : CompactTree X => scalarRootValue β μ T) := by
  intro T
  let _ : BorelSpace (clocks T) := clockBorel T
  exact (continuous_scalarRootValue_of_shape β μ T).measurable.comp measurable_snd

theorem scalarRootValue_bound (β : ℝ) (μ : Paper.ParisiMeasure) (T : CompactTree X) :
    ‖scalarRootValue β μ T‖ ≤ 1 := (scalarTreeValue_control β μ T 0).2 0

end
end SKSharp.Scalar
