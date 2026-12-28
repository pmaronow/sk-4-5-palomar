module
public import HeatGaussianEdge

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon OverlapPaper

variable {S I : Type*} [Fintype S] [Fintype I]

theorem integrable_exp_shifted {F : FiniteStateField S → ℝ} (hF : Continuous F)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hb : ∀ H, |F H| ≤ B*Real.exp (R*‖H‖))
    (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (H : FiniteStateField S) :
    Integrable (fun z => F (H+L z)) (stdGaussian (FiniteStateGaussianInput I)) := by
  apply integrable_gaussian_exponential_bound _ _ (hF.measurable.comp (by fun_prop))
    (B*Real.exp (R*‖H‖)) (R*‖L‖) (by positivity)
  intro z
  rw [Real.norm_eq_abs]
  exact shifted_exp_bound hB hR hb H le_rfl z

theorem integrable_coordinate_mul_exp_shifted [DecidableEq I] {F : FiniteStateField S → ℝ}
    (hF : Continuous F) {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : ∀ H, |F H| ≤ B*Real.exp (R*‖H‖))
    (L : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (H : FiniteStateField S) (i : I) :
    Integrable (fun z => z i*F (H+L z)) (stdGaussian (FiniteStateGaussianInput I)) := by
  apply (show Integrable (fun z => ⟪z, EuclideanSpace.basisFun I ℝ i⟫ * F (H+L z))
    (stdGaussian (FiniteStateGaussianInput I)) from ?_).congr
    (.of_forall fun z => by simp only [EuclideanSpace.inner_basisFun_real])
  apply integrable_inner_mul_gaussian_exponential_bound _ _ (hF.measurable.comp (by fun_prop))
    (B*Real.exp (R*‖H‖)) (R*‖L‖) (by positivity)
  intro z
  rw [Real.norm_eq_abs]
  exact shifted_exp_bound hB hR hb H le_rfl z

theorem coordinate_contraction [DecidableEq I] (K : I → FiniteStateField S) (b : I → ℝ)
    (i : I) {F G : FiniteStateField S → ℝ} (hF : Continuous F) (hG : Continuous G)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hFb : ∀ H, |F H| ≤ B*Real.exp (R*‖H‖)) (hGb : ∀ H, |G H| ≤ B*Real.exp (R*‖H‖))
    (hline : ∀ H q, HasDerivAt (fun t : ℝ => F (H+t • K i)) (G (H+q • K i)) q)
    (H : FiniteStateField S) :
    let L := coordinateMap K b
    (∫ z, z i * F (H+L z) ∂stdGaussian (FiniteStateGaussianInput I)) = b i * average L G H := by
  intro L
  let P := fun z => F (H+L z)
  let Q := fun z => b i*G (H+L z)
  have hp : Measurable P := hF.measurable.comp (by fun_prop)
  have hq : Measurable Q := (hG.measurable.comp (by fun_prop)).const_mul _
  have hshift (z : FiniteStateGaussianInput I) (q : ℝ) :
      H+L (z+q • EuclideanSpace.basisFun I ℝ i) = (H+L z)+(q*b i) • K i := by
    rw [map_add,map_smul,coordinateMap_basis,smul_smul,add_assoc]
  have hd (z : FiniteStateGaussianInput I) (q : ℝ) :
      HasDerivAt (fun t : ℝ => P (z+t • EuclideanSpace.basisFun I ℝ i))
        (Q (z+q • EuclideanSpace.basisFun I ℝ i)) q := by
    simp only [P,Q,hshift]
    simpa only [Function.comp_def,id_eq,one_mul,mul_one,mul_comm] using
      (hline (H+L z) (q*b i)).comp q ((hasDerivAt_id q).mul_const (b i))
  rw [show (fun z => z i*F (H+L z)) = fun z => z i*P z from rfl]
  rw [stein_stdGaussian_of_line i hp hq (integrable_exp_shifted hF hB hR hFb L H)
    (integrable_coordinate_mul_exp_shifted hF hB hR hFb L H i)
    ((integrable_exp_shifted hG hB hR hGb L H).const_mul _) hd]
  exact integral_const_mul _ _

theorem moving_average_heat [DecidableEq I] (K : I → FiniteStateField S)
    (b b' : I → ℝ → ℝ) (rate : I → ℝ)
    {U : Set ℝ} (hU : IsOpen U) (hb : ∀ i q, q ∈ U → HasDerivAt (b i) (b' i q) q)
    (hbc : ∀ i, ContinuousOn (b' i) U) (F G : ℝ × FiniteStateField S → ℝ)
    (D : I → ℝ × FiniteStateField S → ℝ) (D₂ : I → FiniteStateField S → ℝ)
    (hF : ContinuousOn F (U ×ˢ univ)) (hG : ContinuousOn G (U ×ˢ univ))
    (hD : ∀ i, ContinuousOn (D i) (U ×ˢ univ)) (hD₂ : ∀ i, Continuous (D₂ i))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hFb : ∀ q ∈ U, ∀ H, |F (q,H)| ≤ B*Real.exp (R*‖H‖))
    (hGb : ∀ q ∈ U, ∀ H, |G (q,H)| ≤ B*Real.exp (R*‖H‖))
    (hDb : ∀ i q, q ∈ U → ∀ H, |D i (q,H)| ≤ B*Real.exp (R*‖H‖))
    (hD₂b : ∀ i H, |D₂ i H| ≤ B*Real.exp (R*‖H‖))
    (hpart : ∀ q ∈ U, ∀ H, HasDerivAt (fun t => F (t,H)) (G (q,H)) q)
    (hline : ∀ i q, q ∈ U → ∀ H r,
      HasDerivAt (fun t : ℝ => F (q,H+t • K i)) (D i (q,H+r • K i)) r)
    (H : FiniteStateField S) {t : ℝ} (ht : t ∈ U)
    (hline₂ : ∀ i H r, HasDerivAt (fun q : ℝ => D i (t,H+q • K i)) (D₂ i (H+r • K i)) r)
    (hrate : ∀ i, b' i t * b i t = rate i/2) :
    let L := fun q => coordinateMap K (fun i => b i q)
    HasDerivAt (fun q => average (L q) (fun y => F (q,y)) H)
      (average (L t) (fun Y => G (t,Y)) H + ∑ i, (rate i/2)*average (L t) (D₂ i) H) t := by
  intro L
  let μ := stdGaussian (FiniteStateGaussianInput I)
  let A := fun z => G (t,H+L t z)
  have hi (i : I) : Integrable (fun z => z i*D i (t,H+L t z)) μ :=
    integrable_coordinate_mul_exp_shifted (continuous_member (hD i) ht) hB hR (hDb i t ht) (L t) H i
  let V (i : I) (z : FiniteStateGaussianInput I) := (b' i t*z i)*D i (t,H+L t z)
  have hV (i) : Integrable (V i) μ := by simpa only [V,mul_assoc] using (hi i).const_mul (b' i t)
  have hA : Integrable A μ := integrable_exp_shifted (continuous_member hG ht) hB hR (hGb t ht) (L t) H
  have hd := moving_average_raw K b b' hU hb hbc F G D hF hG hD B R hB hR hFb hGb hDb
    hpart hline H ht
  refine hd.congr_deriv ?_
  change (∫ z, A z + ∑ i, V i z ∂μ) = _
  rw [integral_add hA (integrable_finsetSum _ (fun i _ => hV i)), integral_finsetSum _ (fun i _ => hV i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have htrace := coordinate_contraction K (fun j => b j t) i (continuous_member (hD i) ht) (hD₂ i)
    hB hR (hDb i t ht) (hD₂b i) (hline₂ i) H
  unfold V
  simp only [mul_assoc]
  rw [integral_const_mul, htrace, ← mul_assoc, hrate]

end
end SKSharp.Heat
