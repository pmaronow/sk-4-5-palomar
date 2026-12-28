module
public import HeatCompactChoiceLimit
public import HeatCompactBound
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X E : Type} [MeasurableSpace E]

def TreeTestMeasurable (F : E → CompactTree X → ℝ) : Prop :=
  ∀ t, Measurable (fun p : E × clocks t => F p.1 (realize t p.2))

def ForestTestMeasurable (F : E → CompactForest X → ℝ) : Prop :=
  ∀ ts, Measurable (fun p : E × forestClocks ts => F p.1 (realizeForest ts p.2))

theorem TreeTestMeasurable.fork {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F) :
    ForestTestMeasurable (fun p : E×ClockLevel => fun ts => F p.1 (.fork p.2 ts)) := by
  intro ts
  let A (p : (E×ClockLevel)×forestClocks ts) : E×clocks (.fork ts) := (p.1.1,(p.1.2,p.2))
  have hA : Measurable A := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact (hF (.fork ts)).comp hA

theorem ForestTestMeasurable.head {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F)
    (ts : CompactForestShape X) :
    TreeTestMeasurable (fun p : E×forestClocks ts => fun t => F p.1 (.cons t (realizeForest ts p.2))) := by
  intro t
  let A (p : (E×forestClocks ts)×clocks t) : E×forestClocks (.cons t ts) := (p.1.1,(p.2,p.1.2))
  have hA : Measurable A := measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)
  exact (hF (.cons t ts)).comp hA

theorem ForestTestMeasurable.tail {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F)
    (t : CompactShape X) :
    ForestTestMeasurable (fun p : E×clocks t => fun ts => F p.1 (.cons (realize t p.2) ts)) := by
  intro ts
  let A (p : (E×clocks t)×forestClocks ts) : E×forestClocks (.cons t ts) := (p.1.1,(p.1.2,p.2))
  have hA : Measurable A := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact (hF (.cons t ts)).comp hA

theorem birthIntegral_measurable (ν : Measure ClockLevel) [SFinite ν] {F : E → CompactTree X → ℝ}
    (hF : TreeTestMeasurable F) (t : CompactShape X) (x : X) (terminal : Bool) :
    Measurable (fun p : E×(ClockLevel×(ClockLevel×clocks t)) =>
      ∫ r in birthWindow terminal p.2.1 p.2.2.1, F p.1 (CompactTree.branchAt r x (realize t p.2.2.2)) ∂ν) := by
  let T := E×(ClockLevel×(ClockLevel×clocks t))
  let _ : MeasurableSpace T := inferInstanceAs (MeasurableSpace (E×(ClockLevel×(ClockLevel×clocks t))))
  let A (p : T×ClockLevel) : E×clocks (TreeTests.birthShape t x) :=
    (p.1.1,(p.2,(p.1.2.2.2,((),()))))
  have hA : Measurable A := measurable_fst.fst.prodMk
    (measurable_snd.prodMk (measurable_fst.snd.snd.snd.prodMk measurable_const))
  let S : Set (T×ClockLevel) := {p | p.2 ∈ birthWindow terminal p.1.2.1 p.1.2.2.1}
  have hS : MeasurableSet S := by
    have hlo : Measurable (fun p : T×ClockLevel => p.1.2.1) := measurable_fst.snd.fst
    have hup : Measurable (fun p : T×ClockLevel => p.1.2.2.1) := measurable_fst.snd.snd.fst
    have hw : Measurable (fun p : T×ClockLevel => p.2) := measurable_snd
    have hl := measurableSet_lt hlo hw
    have hlt := measurableSet_lt hw hup
    have hle := measurableSet_le hw hup
    cases terminal
    · exact hl.inter hlt
    · exact hl.inter hle
  let G (p : T×ClockLevel) := F p.1.1 (CompactTree.branchAt p.2 x (realize t p.1.2.2.2))
  have hG : Measurable G := (hF (TreeTests.birthShape t x)).comp hA
  have hi := ((hG.indicator hS).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  convert hi using 1
  funext p
  exact (integral_indicator (birthWindow_measurable terminal p.2.1 p.2.2.1)).symm

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
mutual
  theorem choose_measurable (w : CompactWeights) [SFinite w.free]
      (hleft : Measurable w.left) (hright : Measurable w.right) (x : X) (t : CompactShape X)
      {E : Type} [MeasurableSpace E] {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F) :
      Measurable (fun p : E×(ClockLevel×clocks t) => CompactTree.choose w x p.2.1 (realize t p.2.2) (F p.1)) := by
    cases t with
    | leaf A =>
      let φ (p : E×(ClockLevel×clocks (.leaf A))) : E×clocks (.leaf (x ::ₘ A)) := (p.1,())
      have hφ : Measurable φ := measurable_fst.prodMk measurable_const
      let ψ (p : E×(ClockLevel×clocks (.leaf A))) : E×(ClockLevel×(ClockLevel×clocks (.leaf A))) :=
        (p.1,(p.2.1,(1,p.2.2)))
      have hψ : Measurable ψ := measurable_fst.prodMk
        (measurable_snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd))
      exact ((hF (.leaf (x ::ₘ A))).comp hφ).sub
        ((birthIntegral_measurable w.free hF (.leaf A) x true).comp hψ)
    | fork ts =>
      let φ (p : E×(ClockLevel×clocks (.fork ts))) : (E×ClockLevel)×(ClockLevel×forestClocks ts) :=
        ((p.1,p.2.2.1),(p.2.2.1,p.2.2.2))
      have hφ : Measurable φ := (measurable_fst.prodMk measurable_snd.snd.fst).prodMk measurable_snd.snd
      let ψ (p : E×(ClockLevel×clocks (.fork ts))) : E×clocks (.fork (.cons (.leaf (x ::ₘ 0)) ts)) :=
        (p.1,(p.2.2.1,((),(p.2.2.2))))
      have hψ : Measurable ψ := measurable_fst.prodMk
        (measurable_snd.snd.fst.prodMk (measurable_const.prodMk measurable_snd.snd.snd))
      let χ (p : E×(ClockLevel×clocks (.fork ts))) : E×(ClockLevel×(ClockLevel×clocks (.fork ts))) :=
        (p.1,(p.2.1,(p.2.2.1,p.2.2)))
      have hχ : Measurable χ := measurable_fst.prodMk
        (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd))
      have hC : Measurable (fun p : E×(ClockLevel×clocks (.fork ts)) =>
          w.left p.2.2.1-(ts.length:ℝ)*w.right p.2.2.1) :=
        (hleft.comp measurable_snd.snd.fst).sub (measurable_const.mul (hright.comp measurable_snd.snd.fst))
      simp only [realize,CompactTree.choose,length_realizeForest]
      exact (((chooseForest_measurable w hleft hright x ts (E := E×ClockLevel) hF.fork).comp hφ).add
        (hC.mul ((hF (.fork (.cons (.leaf (x ::ₘ 0)) ts))).comp hψ))).sub
        ((birthIntegral_measurable w.free hF (.fork ts) x false).comp hχ)
  termination_by structural t

  theorem chooseForest_measurable (w : CompactWeights) [SFinite w.free]
      (hleft : Measurable w.left) (hright : Measurable w.right) (x : X) (ts : CompactForestShape X)
      {E : Type} [MeasurableSpace E] {F : E → CompactForest X → ℝ} (hF : ForestTestMeasurable F) :
      Measurable (fun p : E×(ClockLevel×forestClocks ts) => CompactTree.chooseChildren w x p.2.1
        (realizeForest ts p.2.2) (F p.1)) := by
    cases ts with
    | nil => exact measurable_const
    | cons t ts =>
      let φ (p : E×(ClockLevel×forestClocks (.cons t ts))) : (E×forestClocks ts)×(ClockLevel×clocks t) :=
        ((p.1,p.2.2.2),(p.2.1,p.2.2.1))
      have hφ : Measurable φ := (measurable_fst.prodMk measurable_snd.snd.snd).prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.fst)
      let ψ (p : E×(ClockLevel×forestClocks (.cons t ts))) : (E×clocks t)×(ClockLevel×forestClocks ts) :=
        ((p.1,p.2.2.1),(p.2.1,p.2.2.2))
      have hψ : Measurable ψ := (measurable_fst.prodMk measurable_snd.snd.fst).prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.snd)
      exact ((choose_measurable w hleft hright x t (E := E×forestClocks ts) (hF.head ts)).comp hφ).add
        ((chooseForest_measurable w hleft hright x ts (E := E×clocks t) (hF.tail t)).comp hψ)
  termination_by structural ts
end

theorem CompactWeights.ofFree_left_measurable (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] :
    Measurable (CompactWeights.ofFree s ν).left := by
  apply Monotone.measurable
  intro p q hpq
  exact add_le_add_right (measureReal_mono (μ := ν) (Iio_subset_Iio hpq) (measure_ne_top _ _)) _

theorem CompactWeights.ofFree_right_measurable (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν] :
    Measurable (CompactWeights.ofFree s ν).right := by
  apply Monotone.measurable
  intro p q hpq
  exact add_le_add_right (measureReal_mono (μ := ν) (Iic_subset_Iic.mpr hpq) (measure_ne_top _ _)) _

end
end SKSharp.Heat
