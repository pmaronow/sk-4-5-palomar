module
public import KLaterTwigGeometry
public import KLaterTwigPrice

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Thermal CompactShape

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

theorem scalarTreeValue_testMeasurable (β : ℝ) (μ : Paper.ParisiMeasure)
    (q : Paper.Overlap) (x : ℝ) : CompactPayoffMeasurable (fun T : CompactTree X => scalarTreeValue β μ q T x) := by
  intro T
  let _ : BorelSpace (clocks T) := clockBorel T
  have harg : Continuous (fun p : clocks T => ((μ,q,x),p) : _ → ScalarTreeParameters×clocks T) :=
    continuous_const.prodMk continuous_id
  exact (((continuous_scalarTreeValue_of_shape β T).comp harg).measurable).comp measurable_snd

private theorem twig_oldThenNew_value (β : ℝ) (μ : Paper.ParisiMeasure) (q z : Paper.Overlap)
    (hqz : q ≤ z) (o x y : X) (v : ℝ) :
    scalarTreeValue β μ q (oldThenNew o x y z) v =
      compactTransition β μ q z (scalarMagnetization β μ z) v := by
  change compactTransition β μ q z (scalarForestValue β μ (max q z)
    (.cons (twoMarks x o) (.cons (.twig y) .nil))) v = _
  simp only [max_eq_right hqz,
    scalarForestValue,twoMarks,scalarTreeValue_twoMarks,scalarTreeValue_twig,mul_one,one_mul]

private theorem twig_newThenOld_value (β : ℝ) (μ : Paper.ParisiMeasure) (q z : Paper.Overlap)
    (hqz : q ≤ z) (o x y : X) (v : ℝ) :
    scalarTreeValue β μ q (newThenOld o x y z) v =
      compactTransition β μ q z (scalarMagnetization β μ z) v := by
  change compactTransition β μ q z (scalarForestValue β μ (max q z)
    (.cons (twoMarks y o) (.cons (.twig x) .nil))) v = _
  simp only [max_eq_right hqz,
    scalarForestValue,twoMarks,scalarTreeValue_twoMarks,scalarTreeValue_twig,mul_one,one_mul]

private theorem twig_laterOnOld_value (β : ℝ) (μ : Paper.ParisiMeasure) (q z u : Paper.Overlap)
    (hqz : q ≤ z) (hzu : z ≤ u) (o x y : X) (v : ℝ) :
    scalarTreeValue β μ q (laterOnOld o x y z u) v = pairMarkMoment β μ q u z v := by
  change compactTransition β μ q z (scalarForestValue β μ (max q z)
    (.cons (scalarPairTree o y u) (.cons (.twig x) .nil))) v = _
  simp only [pairMarkMoment,max_eq_right hqz,scalarForestValue,scalarTreeValue_twig,mul_one,
    scalarTreeValue_pair β μ z u hzu]
  congr 1
  funext b
  exact mul_comm _ _

private theorem twig_laterOnNew_value (β : ℝ) (μ : Paper.ParisiMeasure) (q z u : Paper.Overlap)
    (hqz : q ≤ z) (hzu : z ≤ u) (o x y : X) (v : ℝ) :
    scalarTreeValue β μ q (laterOnNew o x y z u) v = pairMarkMoment β μ q u z v := by
  change compactTransition β μ q z (scalarForestValue β μ (max q z)
    (.cons (.twig o) (.cons (scalarPairTree x y u) .nil))) v = _
  simp only [pairMarkMoment,max_eq_right hqz,scalarForestValue,scalarTreeValue_twig,mul_one,
    scalarTreeValue_pair β μ z u hzu]

private theorem twig_earlierOnOld_value (β : ℝ) (μ : Paper.ParisiMeasure) (q z u : Paper.Overlap)
    (hqu : q ≤ u) (huz : u ≤ z) (o x y : X) (v : ℝ) :
    scalarTreeValue β μ q (earlierOnOld o x y z u) v = pairMarkMoment β μ q z u v := by
  change compactTransition β μ q u (scalarForestValue β μ (max q u)
    (.cons (scalarPairTree o x z) (.cons (.twig y) .nil))) v = _
  simp only [pairMarkMoment,max_eq_right hqu,scalarForestValue,scalarTreeValue_twig,mul_one,
    scalarTreeValue_pair β μ u z huz]
  congr 1
  funext b
  exact mul_comm _ _

private theorem twig_retained_value (β : ℝ) (μ : Paper.ParisiMeasure) (q z : Paper.Overlap)
    (hqz : q ≤ z) (o x y : X) (v : ℝ) :
    scalarTreeValue β μ q (newAtRetainedSplit o x y z) v =
      compactTransition β μ q z (fun b => scalarMagnetization β μ z b^3) v := by
  simp only [newAtRetainedSplit,scalarTreeValue,max_eq_right hqz,
    scalarForestValue,scalarTreeValue_twig,mul_one]
  congr 1
  funext b
  ring

theorem laterTwigDensity_scalar (β : ℝ) (μ : Paper.ParisiMeasure) (s : ℝ)
    (q z : Paper.Overlap) (hqz : q ≤ z) (o x y : X) (v : ℝ) :
    laterTwigDensity (nativeScalarWeights μ s) q z o x y (fun T => scalarTreeValue β μ q T v) =
      laterTwigScalarDensity β μ s q z v := by
  let η := parisiFreeMeasure μ s
  have hA : (∫ u in Ioc z 1, scalarTreeValue β μ q (laterOnOld o x y z u) v ∂η) =
      ∫ u in Ioi z, pairMarkMoment β μ q u z v ∂η := by
    have he : Ioc z (1:Paper.Overlap) = Ioi z := Set.ext fun u =>
      ⟨And.left,fun h => ⟨h,u.property.2⟩⟩
    rw [he]
    exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => twig_laterOnOld_value β μ q z u hqz hu.le o x y v)
  have hB : (∫ u in Ioo q z, scalarTreeValue β μ q (laterOnNew o x y u z) v ∂η) =
      ∫ u in Ioo q z, pairMarkMoment β μ q z u v ∂η :=
    setIntegral_congr_fun measurableSet_Ioo (fun u hu => twig_laterOnNew_value β μ q u z hu.1.le hu.2.le o x y v)
  unfold laterTwigDensity laterTwigScalarDensity
  dsimp only [nativeScalarWeights]
  change _ + 2 * (∫ u in Ioc z 1, scalarTreeValue β μ q (laterOnOld o x y z u) v ∂η) - _ +
    (∫ u in Ioo q z, scalarTreeValue β μ q (laterOnNew o x y u z) v ∂η) = _
  rw [twig_oldThenNew_value β μ q z hqz,twig_retained_value β μ q z hqz,hA,hB]
  simp only [pairMarkMoment]
  ring

theorem scalarRun_later_twig (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : Paper.Overlap)
    (o x y : X) (hxy : x ≠ y) (hxo : x ≠ o) (hyo : y ≠ o) (v : ℝ)
    (W : Paper.Overlap → ℝ) (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B) (hWb : ∀ z, ‖W z‖ ≤ B)
    (hCDF : ∀ z ∈ Ioc q 1, W z ≠ 0 → ∀ t ∈ Ioo (q:ℝ) (z:ℝ), ContinuousAt (parisiCDF μ) t)
    (hAtom : ∀ z ∈ Ioc q 1, W z ≠ 0 → (μ:Measure Paper.Overlap) {z} = 0) :
    CompactTree.run (nativeScalarWeights μ s) q [x,y] (.twig o)
        (laterSplitTest q x y W (fun T => scalarTreeValue β μ q T v)) =
      ∫ z in Ioc q 1, W z*(-(conditionalDerivative β μ gradientSquare q z v+
        parisiCDF μ q*scalarMagnetization β μ q v*conditionalMoment β μ gradientSquare q z v)) ∂parisiFreeMeasure μ s := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let f (T : CompactTree X) := scalarTreeValue β μ q T v
  have hOld (z : Paper.Overlap) (hz : z ∈ Ioc q 1) : f (newThenOld o x y z) = f (oldThenNew o x y z) := by
    unfold f
    rw [twig_newThenOld_value β μ q z hz.1.le,twig_oldThenNew_value β μ q z hz.1.le]
  have hSwap (z u : Paper.Overlap) (hqu : q < u) (huz : u < z) :
      f (earlierOnOld o x y z u) = f (laterOnOld o x y u z) := by
    unfold f
    rw [twig_earlierOnOld_value β μ q z u hqu.le huz.le,twig_laterOnOld_value β μ q u z hqu.le huz.le]
  have h := run_later_twig_reassembled w (nativeScalarWeights_bounded μ s hs)
    (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) q o x y hxy hxo hyo
      W hW hB hWb f (scalarTreeValue_testMeasurable β μ q v) zero_le_one
      (fun T => (scalarTreeValue_control β μ T q).2 v) hOld hSwap
  rw [h.1]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  dsimp only [w,f]
  by_cases hWz : W z = 0
  · rw [hWz,zero_mul,zero_mul]
  · rw [laterTwigDensity_scalar β μ s q z hz.1.le o x y v,
      laterTwigScalarDensity_eq β hβ μ s hs hμ q z hz.1.le (hCDF z hz hWz) (hAtom z hz hWz)]

end
end SKSharp.Scalar
