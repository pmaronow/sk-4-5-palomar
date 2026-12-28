module
public import HeatAverage
public import ParisiFormula.PiStein
public import FourPapersCommon.FiniteGaussianSumLaw

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon

variable {S I : Type*} [Fintype S] [Fintype I]

def coordinateMap (K : I → FiniteStateField S) (b : I → ℝ) :
    FiniteStateGaussianInput I →L[ℝ] FiniteStateField S :=
  ∑ i, b i • (EuclideanSpace.proj i).smulRight (K i)

theorem coordinateMap_apply (K : I → FiniteStateField S) (b : I → ℝ)
    (z : FiniteStateGaussianInput I) : coordinateMap K b z = ∑ i, (b i*z i) • K i := by
  simp only [coordinateMap, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_smul]
  rfl

theorem coordinateMap_basis [DecidableEq I] (K : I → FiniteStateField S) (b : I → ℝ) (i : I) :
    coordinateMap K b (EuclideanSpace.basisFun _ ℝ i) = b i • K i := by
  rw [coordinateMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [EuclideanSpace.basisFun_apply, hj]
  · simp

theorem continuous_coordinateMap {Y : Type*} [TopologicalSpace Y]
    (K : I → FiniteStateField S) {b : Y → I → ℝ} {U : Set Y}
    (hb : ∀ i, ContinuousOn (fun q => b q i) U) :
    ContinuousOn (fun q => coordinateMap K (b q)) U := by
  unfold coordinateMap
  apply continuousOn_finsetSum
  intro i _
  exact (hb i).smul continuousOn_const

theorem stein_stdGaussian_of_line [DecidableEq I] (i : I)
    {F G : FiniteStateGaussianInput I → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hint : Integrable F (stdGaussian (FiniteStateGaussianInput I)))
    (hintz : Integrable (fun z => z i*F z) (stdGaussian (FiniteStateGaussianInput I)))
    (hintG : Integrable G (stdGaussian (FiniteStateGaussianInput I)))
    (hline : ∀ z q, HasDerivAt (fun t : ℝ => F (z+t • EuclideanSpace.basisFun _ ℝ i))
      (G (z+q • EuclideanSpace.basisFun _ ℝ i)) q) :
    (∫ z, z i*F z ∂stdGaussian (FiniteStateGaussianInput I)) =
      ∫ z, G z ∂stdGaussian (FiniteStateGaussianInput I) := by
  let P := Measure.pi (fun _ : I => gaussianReal 0 1)
  let M : (I → ℝ) → FiniteStateGaussianInput I := WithLp.toLp 2
  have hm : Measurable M := WithLp.measurable_toLp _ _
  have hmap : P.map M = stdGaussian (FiniteStateGaussianInput I) := map_pi_eq_stdGaussian
  let law : HasLaw M (stdGaussian (FiniteStateGaussianInput I)) P := ⟨hm.aemeasurable,hmap⟩
  have hshift (z : I → ℝ) (q : ℝ) :
      M (z+q • Pi.single i 1) = M z+q • EuclideanSpace.basisFun _ ℝ i := by
    ext j
    simp [M, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hline' (z : I → ℝ) (q : ℝ) :
      HasDerivAt (fun t : ℝ => F (M (z+t • Pi.single i 1))) (G (M (z+q • Pi.single i 1))) q :=
    by simpa only [hshift] using hline (M z) q
  have hp := SpinGlass.stein_pi_of_hasDerivAt i hline' (hf.comp hm) (hg.comp hm)
    (law.integrable_comp hint) (law.integrable_comp hintz) (law.integrable_comp hintG)
  have hmul : Measurable (fun z : FiniteStateGaussianInput I => z i * F z) :=
    ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (I → ℝ))).mul hf
  rw [← hmap, integral_map hm.aemeasurable hmul.aestronglyMeasurable,
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  exact hp

end
end SKSharp.Heat
