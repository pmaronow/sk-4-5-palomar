module
public import ShortThermalGeometry
public import ShortThermalResponseIntegrability
public import SitesLinear

@[expose] public section

open MeasureTheory Set Multiset SKSharp.Heat SKSharp.Heat.Sites
open CompactShape
open scoped Classical

namespace SKSharp.Thermal
noncomputable section

variable {X : Type}

theorem Ioc_top_eq_Ioi (q : ClockLevel) : Ioc q 1 = Ioi q :=
  Set.ext fun u => ⟨fun h => h.1,fun h => ⟨h,u.property.2⟩⟩

theorem admissible_oldNew_before {f : CompactTree X → ℝ} (hf : Admissible f) (o x y : X) :
    Measurable (fun q => f (newThenOld o x y q)) := by
  let B : CompactForestShape X := .cons (.leaf (y ::ₘ o ::ₘ 0)) (.cons (.leaf (x ::ₘ 0)) .nil)
  have h : Measurable (fun q : ClockLevel => (q,((),(),())) : _ → clocks (.fork B)) :=
    measurable_id.prodMk measurable_const
  exact (hf.meas (.fork B)).comp h

theorem admissible_newAtSplit {f : CompactTree X → ℝ} (hf : Admissible f) (o x y : X) :
    Measurable (fun q => f (newAtRetainedSplit o x y q)) := by
  let B : CompactForestShape X := .cons (.leaf (y ::ₘ 0)) (.cons (.leaf (o ::ₘ 0)) (.cons (.leaf (x ::ₘ 0)) .nil))
  have h : Measurable (fun q : ClockLevel => (q,((),(),(),())) : _ → clocks (.fork B)) :=
    measurable_id.prodMk measurable_const
  exact (hf.meas (.fork B)).comp h

theorem admissible_laterOnOld {f : CompactTree X → ℝ} (hf : Admissible f) (o x y : X) :
    Measurable (fun z : ClockLevel × ClockLevel => f (laterOnOld o x y z.1 z.2)) := by
  let A : CompactShape X := .fork (.cons (.leaf (o ::ₘ 0)) (.cons (.leaf (y ::ₘ 0)) .nil))
  let B : CompactForestShape X := .cons A (.cons (.leaf (x ::ₘ 0)) .nil)
  let g : ClockLevel × ClockLevel → clocks (.fork B) := fun z => (z.1,((z.2,((),(),())),((),())))
  have h : Measurable g := measurable_fst.prodMk ((measurable_snd.prodMk measurable_const).prodMk measurable_const)
  exact (hf.meas (.fork B)).comp h

theorem admissible_laterOnNew {f : CompactTree X → ℝ} (hf : Admissible f) (o x y : X) :
    Measurable (fun z : ClockLevel × ClockLevel => f (laterOnNew o x y z.1 z.2)) := by
  let A : CompactShape X := .fork (.cons (.leaf (x ::ₘ 0)) (.cons (.leaf (y ::ₘ 0)) .nil))
  let B : CompactForestShape X := .cons (.leaf (o ::ₘ 0)) (.cons A .nil)
  let g : ClockLevel × ClockLevel → clocks (.fork B) := fun z => (z.1,((),((z.2,((),(),())),())))
  have h : Measurable g := measurable_fst.prodMk (measurable_const.prodMk
    ((measurable_snd.prodMk measurable_const).prodMk measurable_const))
  exact (hf.meas (.fork B)).comp h

theorem admissible_earlierOnOld {f : CompactTree X → ℝ} (hf : Admissible f) (o x y : X) :
    Measurable (fun z : ClockLevel × ClockLevel => f (earlierOnOld o x y z.1 z.2)) := by
  have hs : Measurable (fun z : ClockLevel × ClockLevel => (z.2,z.1)) :=
    measurable_snd.prodMk measurable_fst
  exact (admissible_laterOnOld hf o y x).comp hs

theorem measurable_between {ν : Measure ClockLevel} [SigmaFinite ν] (p : ClockLevel)
    {g : ClockLevel × ClockLevel → ℝ} (hg : Measurable g) :
    Measurable (fun q => ∫ u in Ioo p q, g (q,u) ∂ν) := by
  let E : Set (ClockLevel × ClockLevel) := {z | p < z.2 ∧ z.2 < z.1}
  have h₁ : MeasurableSet {z : ClockLevel × ClockLevel | p < z.2} :=
    measurableSet_lt (measurable_const (a := p)) measurable_snd
  have h₂ : MeasurableSet {z : ClockLevel × ClockLevel | z.2 < z.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hE : MeasurableSet E := h₁.inter h₂
  have hF := (hg.indicator hE).stronglyMeasurable.integral_prod_right' (ν := ν)
  have he (q : ClockLevel) : (∫ u in Ioo p q, g (q,u) ∂ν) = ∫ u, E.indicator g (q,u) ∂ν := by
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  simp_rw [he]
  exact hF.measurable

theorem twoChoices_oneBranch_grouped_admissible (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (s : ℝ) (p : ClockLevel) (old x y : X) (f : CompactTree X → ℝ) (hf : Admissible f)
    (hzero : ∀ t, t.shareLeaf x y → f t = 0)
    (hOld : ∀ q ∈ Ioc p 1, f (newThenOld old x y q) = f (oldThenNew old x y q))
    (hSwap : ∀ q u, p < u → u < q → f (earlierOnOld old x y q u) = f (laterOnOld old x y u q)) :
    let w := CompactWeights.ofFree s ν
    CompactTree.run w p [x,y] (CompactTree.twig old) f =
      -2*(∫ q in Ioc p 1, f (oldThenNew old x y q) ∂ν) +
      2*(∫ q in Ioc p 1, ∫ u in Ioc q 1, f (laterOnOld old x y q u) ∂ν ∂ν) +
      (∫ q in Ioc p 1, ∫ u in Ioc q 1, f (laterOnNew old x y q u) ∂ν ∂ν) +
      ∫ q in Ioc p 1, (2*w.right q-w.left q)*f (newAtRetainedSplit old x y q) ∂ν := by
  intro w
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  obtain ⟨K,hK,hb⟩ := hf.bdd
  have hBound (I : Set ClockLevel) (g : ClockLevel → ℝ) (h : ∀ q, ‖g q‖ ≤ K) :
      ‖∫ q in I, g q ∂ν‖ ≤ K*ν.real univ := by
    refine (norm_integral_le_of_norm_le_const (.of_forall h)).trans ?_
    rw [measureReal_restrict_apply_univ]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hK
  have hM : ∀ G : ClockLevel × ClockLevel → ℝ, Measurable G →
      Measurable (fun q => ∫ u in Ioc q 1, G (q,u) ∂ν) := by
    intro G hG
    simp only [Ioc_top_eq_Ioi]
    exact measure_tail_measurable ν id measurable_id G hG
  refine twoChoices_oneBranch_grouped w p old x y f hzero hOld hSwap ?_ ?_ ?_ ?_ ?_ ?_
  · exact (Integrable.of_bound (admissible_oldNew_before hf old x y).aestronglyMeasurable K
      (.of_forall fun q => hb (newThenOld old x y q))).integrableOn
  · exact (Integrable.of_bound (hM _ (admissible_laterOnOld hf old x y)).aestronglyMeasurable (K*ν.real univ)
      (.of_forall fun q => hBound _ _ (fun _ => hb _))).integrableOn
  · exact (Integrable.of_bound (measurable_between p (admissible_earlierOnOld hf old x y)).aestronglyMeasurable
      (K*ν.real univ) (.of_forall fun q => hBound _ _ (fun _ => hb _))).integrableOn
  · exact (Integrable.of_bound (hM _ (admissible_laterOnNew hf old x y)).aestronglyMeasurable (K*ν.real univ)
      (.of_forall fun q => hBound _ _ (fun _ => hb _))).integrableOn
  · have hL : Measurable w.left := CompactWeights.ofFree_left_measurable _ _
    have hR : Measurable w.right := CompactWeights.ofFree_right_measurable _ _
    have he := (hL.sub (hR.const_mul 2)).mul (admissible_newAtSplit hf old x y)
    have hW := CompactWeights.ofFree_bounded s ν
    apply (Integrable.of_bound he.aestronglyMeasurable (3*(‖s‖+ν.real univ)*K) ?_).integrableOn
    filter_upwards with q
    change ‖(w.left q-2*w.right q)*f (newAtRetainedSplit old x y q)‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul ((norm_sub_le _ _).trans ?_) (hb _) (norm_nonneg _) (by positivity)
    rw [norm_mul,Real.norm_ofNat]
    linarith only [hW.left q,hW.right q]
  · exact triangular_integrable_of_bounded hK
      ((admissible_laterOnOld hf old x y).indicator responseTriangle_measurable)
      (fun z _ => by rw [← Real.norm_eq_abs]; exact hb _)

end
end SKSharp.Thermal
