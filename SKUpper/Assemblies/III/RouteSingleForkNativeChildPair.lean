module
public import SKUpper.Assemblies.III.RouteSingleForkNativeChildIndex

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route.NativeCut.ClockChild

set_option backward.isDefEq.respectTransparency false

theorem map_clockChildProduct_pair {m d c₁ c₂ : ℕ} {clock : ℕ → Level}
    {T : FiniteTerminalGenealogy d} {U : FiniteTerminalGenealogy c₁} {V : FiniteTerminalGenealogy c₂}
    (A : ClockChild clock T U) (B : ClockChild clock T V)
    (R : CascadeRow m) (hR : AdmissibleRow R) (hc : Antitone clock) (h0 : clock 0 = 1)
    (hTop : clock d < 1) (i : SpinAddress U) (j : SpinAddress V)
    (h : meetLevel clock (A.label i) (B.label j) = clock d) :
    (clockChildProduct R clock T).map (fun z => (A.project z,B.project z)) =
      rowSpinKernel R clock (rowScheduleKernel R clock) U ×ₖ
        rowSpinKernel R clock (rowScheduleKernel R clock) V := by
  induction A generalizing c₂ V with
  | terminal =>
    exact (hTop.ne h0).elim
  | @positive k W hA =>
    cases B with
    | positive hB =>
      exact (((ClockChild.positive hA : ClockChild clock (.advance W) (.advance W)).meet_gt
        hc h0 hTop i j).ne' h).elim
    | plateau hB B => exact (hA.ne hB).elim
  | @plateau k c W U hA A ih =>
    cases B with
    | positive hB => exact (hB.ne hA).elim
    | plateau hB B =>
      rw [clockChildProduct,ite_eq_left hA]
      exact ih B (hA ▸ hTop) i j (h.trans hA)
  | @left k c L M U A ih =>
    let KL := clockChildProduct R clock L
    let KM := clockChildProduct R clock M
    let _ : IsMarkovKernel KL := clockChildProduct_markov R hR clock hc L
    let _ : IsMarkovKernel KM := clockChildProduct_markov R hR clock hc M
    cases B with
    | left B =>
      change (KL ×ₖ KM).map ((fun z => (A.project z,B.project z)) ∘ Prod.fst) = _
      rw [Kernel.map_comp_right _ measurable_fst (A.project_measurable.prodMk B.project_measurable),
        ← Kernel.fst_eq,Kernel.fst_prod]
      exact ih B hTop i j h
    | right B =>
      change (KL ×ₖ KM).map (Prod.map A.project B.project) = _
      rw [← Kernel.map_prod_map _ _ A.project_measurable B.project_measurable,
        A.map_clockChildProduct R hR hc,B.map_clockChildProduct R hR hc]
  | @right k c L M U A ih =>
    let KL := clockChildProduct R clock L
    let KM := clockChildProduct R clock M
    let _ : IsMarkovKernel KL := clockChildProduct_markov R hR clock hc L
    let _ : IsMarkovKernel KM := clockChildProduct_markov R hR clock hc M
    cases B with
    | left B =>
      change (KL ×ₖ KM).map (Prod.map A.project B.project ∘ Prod.swap) = _
      rw [Kernel.map_comp_right _ measurable_swap (A.project_measurable.prodMap B.project_measurable),
        Kernel.map_prod_swap,← Kernel.map_prod_map _ _ A.project_measurable B.project_measurable,
        A.map_clockChildProduct R hR hc,B.map_clockChildProduct R hR hc]
    | right B =>
      change (KL ×ₖ KM).map ((fun z => (A.project z,B.project z)) ∘ Prod.snd) = _
      rw [Kernel.map_comp_right _ measurable_snd (A.project_measurable.prodMk B.project_measurable),
        ← Kernel.snd_eq,Kernel.snd_prod]
      exact ih B hTop i j h

end SKUpper.Route.NativeCut.ClockChild
