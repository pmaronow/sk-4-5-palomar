module
public import SKUpper.Statements.II.MomentWindowGoals

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper

theorem restrictedWindows_of_deps :
    RestrictedWindowRanksStatement → RestrictedWindowDensityStatement →
    ProjectedWindowEnergyStatement → FixedOrderedWindowComparisonsStatement →
    RestrictedWindowsStatement := by
  intro ranks density energy ordered D j η trial dominated a b ha hab hb
  let π := windowLaw η a b
  obtain ⟨prob, dom, mass, side⟩ := ranks D j η dominated a b ha hab hb
  refine ⟨prob, dom, ?_⟩
  obtain ⟨f, hf, density_eq, bound⟩ := density D π (b - a) (sub_pos.mpr hab) dom
  refine ⟨f, hf, density_eq, bound, ?_⟩
  intro u hu hmass
  let q := restrictedQuantile η u
  let trueWindow : ProbabilityMeasure Level := ⟨π, prob⟩
  let dummy : ProbabilityMeasure Level := Paper.diracOverlap (q : ℝ) q.property
  have dummySupport : (dummy : Measure Level).support = {q} :=
    Paper.support_diracOverlap (q : ℝ) q.property
  have le_dummy (w : Level) (hw : w ∈ (dummy : Measure Level).support) : w ≤ q := by
    rw [dummySupport, mem_singleton_iff] at hw
    exact hw.le
  have dummy_le (w : Level) (hw : w ∈ (dummy : Measure Level).support) : q ≤ w := by
    rw [dummySupport, mem_singleton_iff] at hw
    exact hw.ge
  have hv : 0 < bandValue D.s j := mul_pos (pow_pos (by norm_num) _) D.floorRange.1
  obtain ⟨mem, square⟩ := energy D trial q π (bandValue D.s j) (b - a)
    prob hv (sub_pos.mpr hab) dom mass
  refine ⟨mem, square, ?_, ?_⟩
  · intro h
    have comparison := ordered D trial.1 trial.2.1 trial.2.2.1 q dummy trueWindow
      le_dummy ((side u hu hmass).1 h)
    filter_upwards [comparison] with z hz
    exact hz.2
  · intro h
    have comparison := ordered D trial.1 trial.2.1 trial.2.2.1 q trueWindow dummy
      ((side u hu hmass).2 h) dummy_le
    filter_upwards [comparison] with z hz
    exact hz.1

end SKUpper
