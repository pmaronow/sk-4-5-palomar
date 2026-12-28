module
public import QuantitativePaper.VectorTiltedIncrementMoments
public import QuantitativePaper.VectorConditionalLaw
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def incrementLinear (r u : ℝ≥0) (c : Fin n → VectorDisorderBrownianSample n → ℝ)
    (ω : VectorDisorderBrownianSample n) : ℝ :=
  ∑ j, c j ω * disorderVectorBrownianIncrement r u ω j

private theorem integral_tilted_weighted_coordinate (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (r u : ℝ≥0) (hru : r ≤ u) (j : Fin n)
    (g : VectorDisorderBrownianSample n → ℝ) (hg : Measurable[vectorBrownianFiltration n r] g)
    (hgi : Integrable g (vectorMeasureDisorderTilt μ β t a)) :
    (∫ ω, g ω * disorderVectorBrownianIncrement r u ω j ∂vectorMeasureDisorderTilt μ β t a) = 0 := by
  let L : VectorDisorderBrownianSample n → (Field n →L[ℝ] ℝ) := fun ω => g ω • EuclideanSpace.proj j
  have hL : Measurable[vectorBrownianFiltration n r] L := hg.smul measurable_const
  have hLi : Integrable L (vectorMeasureDisorderTilt μ β t a) := hgi.smul_const _
  have hproj (w : Field n) : (EuclideanSpace.proj j) w = w j := rfl
  simpa only [L,smul_apply,smul_eq_mul,hproj] using
    integral_tilted_known_CLM_increment μ β t a ht r u hru L hL hLi

private theorem integrable_tilted_weighted_coordinate (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (r u : ℝ≥0) (hru : r ≤ u) (j : Fin n)
    (g : VectorDisorderBrownianSample n → ℝ) (hg : Measurable[vectorBrownianFiltration n r] g)
    (hgi : Integrable g (vectorMeasureDisorderTilt μ β t a)) :
    Integrable (fun ω => g ω * disorderVectorBrownianIncrement r u ω j)
      (vectorMeasureDisorderTilt μ β t a) := by
  let L : VectorDisorderBrownianSample n → (Field n →L[ℝ] ℝ) := fun ω => g ω • EuclideanSpace.proj j
  have hL : Measurable[vectorBrownianFiltration n r] L := hg.smul measurable_const
  have hLi : Integrable L (vectorMeasureDisorderTilt μ β t a) := hgi.smul_const _
  have hproj (w : Field n) : (EuclideanSpace.proj j) w = w j := rfl
  simpa only [L,smul_apply,smul_eq_mul,hproj] using
    integrable_tilted_known_CLM_increment μ β t a ht r u hru L hL hLi

theorem conditional_incrementLinear (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (r u : ℝ≥0) (hru : r ≤ u) (c : Fin n → VectorDisorderBrownianSample n → ℝ)
    (hc : ∀ j, Measurable[vectorBrownianFiltration n r] (c j))
    (hci : ∀ j, Integrable (c j) (vectorMeasureDisorderTilt μ β t a)) :
    (vectorMeasureDisorderTilt μ β t a)[incrementLinear r u c | vectorBrownianFiltration n r]
      =ᵐ[vectorMeasureDisorderTilt μ β t a] 0 := by
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let : IsProbabilityMeasure P := vectorMeasureDisorderTilt_probability μ β t a ht
  have hi (j : Fin n) : Integrable
      (fun ω => c j ω * disorderVectorBrownianIncrement r u ω j) P :=
    integrable_tilted_weighted_coordinate μ β t a ht r u hru j _ (hc j) (hci j)
  have hLi : Integrable (incrementLinear r u c) P :=
    integrable_finsetSum Finset.univ (fun j _ => hi j)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((vectorBrownianFiltration n).le _) hLi ?_ ?_
    stronglyMeasurable_const.aestronglyMeasurable
  · intro E _ _; exact integrableOn_zero
  · intro E hE _
    have hE' : MeasurableSet E := ((vectorBrownianFiltration n).le _) E hE
    have hI := integral_indicator (μ := P) (f := incrementLinear r u c) hE'
    change (∫ _ in E, (0:ℝ) ∂P) = ∫ ω in E, incrementLinear r u c ω ∂P
    rw [integral_zero,← hI]
    have hce (j : Fin n) : Measurable[vectorBrownianFiltration n r] (E.indicator (c j)) :=
      (hc j).indicator hE
    have hcie (j : Fin n) : Integrable (E.indicator (c j)) P := (hci j).indicator hE'
    have he : E.indicator (incrementLinear r u c) =
        (fun ω => ∑ j, E.indicator (c j) ω * disorderVectorBrownianIncrement r u ω j) := by
      funext ω
      by_cases h : ω ∈ E
      · simp only [Set.indicator_of_mem h,incrementLinear]
      · simp only [Set.indicator_of_notMem h,zero_mul,Finset.sum_const_zero]
    rw [he,integral_finsetSum _ (fun j _ =>
      integrable_tilted_weighted_coordinate μ β t a ht r u hru j _ (hce j) (hcie j))]
    exact (Finset.sum_eq_zero fun j _ =>
      integral_tilted_weighted_coordinate μ β t a ht r u hru j _ (hce j) (hcie j)).symm

theorem integral_incrementLinear_product (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (r u : ℝ≥0) (hru : r ≤ u)
    (c d : Fin n → VectorDisorderBrownianSample n → ℝ) (H : VectorDisorderBrownianSample n → ℝ)
    (hc : ∀ j, Measurable[vectorBrownianFiltration n r] (c j))
    (hd : ∀ j, Measurable[vectorBrownianFiltration n r] (d j))
    (hH : Measurable[vectorBrownianFiltration n r] H)
    (hi : ∀ i j, Integrable (fun ω => H ω*(c i ω * d j ω)) (vectorMeasureDisorderTilt μ β t a)) :
    (∫ ω, H ω * (incrementLinear r u c ω * incrementLinear r u d ω)
      ∂vectorMeasureDisorderTilt μ β t a) =
      ((u:ℝ)-r) * ∫ ω, H ω * (∑ j, c j ω*d j ω) ∂vectorMeasureDisorderTilt μ β t a := by
  classical
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let b := disorderVectorBrownianIncrement (n:=n) r u
  let f := fun i j ω => (H ω*(c i ω * d j ω))*(b ω i*b ω j)
  have hm (i j : Fin n) : Measurable[vectorBrownianFiltration n r] (fun ω => H ω*(c i ω*d j ω)) :=
    hH.mul ((hc i).mul (hd j))
  have hf (i j : Fin n) : Integrable (f i j) P :=
    integrable_tilted_known_mul_increment_coordinates μ β t a ht r u hru _ (hm i j) (hi i j) i j
  have hF (i : Fin n) : Integrable (fun ω => ∑ j, f i j ω) P :=
    integrable_finsetSum Finset.univ (fun j _ => hf i j)
  have hE (ω : VectorDisorderBrownianSample n) :
      H ω*(incrementLinear r u c ω*incrementLinear r u d ω) = ∑ i, ∑j, f i j ω := by
    simp only [incrementLinear]
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [f,b]; ring
  have hEval (i j : Fin n) : (∫ ω, f i j ω ∂P) =
      (∫ ω, H ω*(c i ω * d j ω) ∂P) * (if i=j then (u:ℝ)-r else 0) :=
    integral_tilted_known_mul_increment_coordinates μ β t a ht r u hru _ (hm i j) (hi i j) i j
  simp_rw [hE]
  rw [integral_finsetSum _ (fun i _ => hF i)]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∫ ω, f i j ω ∂P := Finset.sum_congr rfl fun i _ =>
      integral_finsetSum _ (fun j _ => hf i j)
    _ = ∑ i : Fin n, (∫ ω, H ω*(c i ω*d i ω) ∂P)*((u:ℝ)-r) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hEval,mul_ite,mul_zero]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
      · intro j _ hj
        exact ite_eq_right hj.symm
      · exact fun hi => (hi (Finset.mem_univ _)).elim
    _ = _ := by
      rw [← Finset.sum_mul,mul_comm]
      congr 1
      simp_rw [Finset.mul_sum]
      exact (integral_finsetSum _ (fun i _ => hi i i)).symm

end
end SKSharp.Energy
