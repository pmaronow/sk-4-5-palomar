module
public import KScalarTreeSlope
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical Topology BigOperators

namespace SKSharp.Scalar
noncomputable section

open CompactShape

variable {X : Type} {n : ℕ}

theorem retainedCrossing_norm_le (V D E : Fin n → ℝ) {A B : ℝ}
    (hV : ∀ i, ‖V i‖≤1) (hA : 0≤A) (hB : 0≤B) (hD : ∀ i, ‖D i‖≤A) (hE : ∀ i, ‖E i‖≤B) :
    ‖retainedCrossing V D E‖≤(n:ℝ)^2*(A*B) := by
  have hp (i j : Fin n) : ‖productExceptTwo V i j‖≤1 := by
    rw [productExceptTwo,norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => hV k)
  have hb (i j : Fin n) : ‖if j=i then 0 else D i*E j*productExceptTwo V i j‖≤A*B := by
    split_ifs
    · exact norm_zero.trans_le (mul_nonneg hA hB)
    · rw [norm_mul,norm_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hp i j)).trans
        (mul_le_mul (hD i) (hE j) (norm_nonneg _) hA)
  calc
    ‖retainedCrossing V D E‖ ≤ ∑ i : Fin n, ∑ j : Fin n, A*B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb i j))
    _ = (n:ℝ)^2*(A*B) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

def scalarMovingSlopeCap (β : ℝ) (n m : ℕ) : ℝ :=
  β^2/2*((n:ℝ)^2*(scalarTreeSlopeCap β m*Real.exp (β^2))^2)

theorem scalarMovingSlopeCap_nonneg (β : ℝ) (n m : ℕ) : 0 ≤ scalarMovingSlopeCap β n m := by
  unfold scalarMovingSlopeCap
  positivity

theorem scalarMovingSlopeCap_mono (β : ℝ) {n m N M : ℕ} (hn : n≤N) (hm : m≤M) :
    scalarMovingSlopeCap β n m ≤ scalarMovingSlopeCap β N M := by
  unfold scalarMovingSlopeCap
  have hA : 0 ≤ scalarTreeSlopeCap β m*Real.exp (β^2) :=
    mul_nonneg (scalarTreeSlopeCap_nonneg β m) (Real.exp_nonneg _)
  have hm' := mul_le_mul_of_nonneg_right (scalarTreeSlopeCap_mono β hm) (Real.exp_nonneg (β^2))
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hn) 2)
    (pow_le_pow_left₀ hA hm' 2) (sq_nonneg _) (sq_nonneg _)) (by positivity)

theorem maskedIndexedFork_velocity_bound (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a q c : ClockLevel) (keep : X → Bool) (T : Fin n → CompactTree X) (m : ℕ)
    (hM : ∀ i, (T i).size ≤ m) (x : ℝ) :
    ‖indexedPayoffVelocity β μ a q q c
      (fun i => scalarTreePayoffJet β hβ μ c (selectTreeMarks keep (T i))) x‖ ≤ scalarMovingSlopeCap β n m := by
  let J (i : Fin n) := scalarTreePayoffJet β hβ μ c (selectTreeMarks keep (T i))
  let B := scalarTreeSlopeCap β m*Real.exp (β^2)
  have hB : 0≤B := mul_nonneg (scalarTreeSlopeCap_nonneg β m) (Real.exp_nonneg _)
  have hD (i : Fin n) (y : ℝ) : ‖payoffDerivative β μ (J i) q (max q c) y‖≤B := by
    have h (z : ℝ) : ‖(J i).first z‖ ≤ scalarTreeSlopeCap β m := by
      apply (scalarTree_spatialSlope_bound β hβ μ c _ z).trans
      rw [selectTreeMarks_size]
      exact scalarTreeSlopeCap_mono β (hM i)
    exact transitionFieldDerivative_bound β μ q (max q c) h y
  let V (y : ℝ) (i : Fin n) := compactTransition β μ q c (maskedScalarTree β μ c keep (T i)) y
  have hV (y : ℝ) (i : Fin n) : ‖V y i‖≤1 :=
    compactTransition_bound β μ q c
      ((scalarTreeValue_control β μ (selectTreeMarks keep (T i)) c).2) y
  unfold indexedPayoffVelocity
  apply compactTransition_bound
  intro y
  unfold indexedPayoffDensity
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ β^2/2),scalarMovingSlopeCap,pow_two (scalarTreeSlopeCap β m*Real.exp (β^2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact retainedCrossing_norm_le (V y) _ _ (hV y) hB hB (fun i => hD i y) (fun i => hD i y)

theorem continuous_maskedIndexedFork_clock (β : ℝ) (μ : Paper.ParisiMeasure) (a : ClockLevel)
    (keep : X → Bool) (T : Fin n → CompactTree X) (x : ℝ) :
    Continuous (fun r => maskedScalarTree β μ a keep (indexedFork (kernelLevel r) T) x) := by
  let R := selectForestMarks keep (indexedForest T)
  let S := (forestShapeOf R).1
  let z := (forestShapeOf R).2
  have h : Continuous (fun r : ℝ => ((μ,a,x),(kernelLevel r,z)) :
      _ → ScalarTreeParameters × clocks (.fork S)) :=
    continuous_const.prodMk ((continuous_projIcc : Continuous kernelLevel).prodMk continuous_const)
  have h' := (continuous_scalarTreeValue_of_shape β (.fork S)).comp h
  simpa only [Function.comp_def,CompactShape.realize,S,z,realize_forestShapeOf,R,
    maskedScalarTree,indexedFork,selectTreeMarks] using h'

theorem norm_sub_le_Icc_of_norm_deriv_le_Ioo {F : ℝ → ℝ} {a b C x y : ℝ}
    (hab : a≤b) (hF : Continuous F) (hd : ∀ r∈Ioo a b,DifferentiableAt ℝ F r)
    (hB : ∀ r∈Ioo a b, ‖deriv F r‖≤C) (hx : x∈Icc a b) (hy : y∈Icc a b) :
    ‖F y-F x‖≤C*‖y-x‖ := by
  rcases lt_or_eq_of_le hab with hab|rfl
  · let P : Set (ℝ×ℝ) := {p | ‖F p.2-F p.1‖≤C*‖p.2-p.1‖}
    have hP : IsClosed P := isClosed_le
      (((hF.comp continuous_snd).sub (hF.comp continuous_fst)).norm)
      (continuous_const.mul ((continuous_snd.sub continuous_fst).norm))
    have hOp : Ioo a b ×ˢ Ioo a b ⊆ P := fun p h =>
      Convex.norm_image_sub_le_of_norm_deriv_le hd hB (convex_Ioo _ _) h.1 h.2
    have hCl := closure_minimal hOp hP
    rw [closure_prod_eq,closure_Ioo hab.ne] at hCl
    exact hCl (mk_mem_prod hx hy)
  · have he : y=x := (hy.1.antisymm hy.2).symm.trans (hx.1.antisymm hx.2)
    subst y
    simp

theorem maskedIndexedFork_clock_lipschitz (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (a c : ClockLevel) (hac : a≤c) (keep : X → Bool) (T : Fin n → CompactTree X)
    (hT : ∀ i r cs,T i=.fork r cs→c ≤ r) (m : ℕ) (hM : ∀ i,(T i).size ≤ m)
    (x : ℝ) {q p : ClockLevel} (hq : q∈Icc a c) (hp : p∈Icc a c) :
    ‖maskedScalarTree β μ a keep (indexedFork p T) x-maskedScalarTree β μ a keep (indexedFork q T) x‖≤
      scalarMovingSlopeCap β n m*‖(p:ℝ)-q‖ := by
  let F (r : ℝ) := maskedScalarTree β μ a keep (indexedFork (kernelLevel r) T) x
  have hc := continuous_maskedIndexedFork_clock β μ a keep T x
  have hd (r : ℝ) (hr : r∈Ioo (a:ℝ) (c:ℝ)) := hasDerivAt_maskedIndexedFork_analytic β hβ μ a c T hT keep x hr
  have hb (r : ℝ) (hr : r∈Ioo (a:ℝ) (c:ℝ)) : ‖deriv F r‖≤ scalarMovingSlopeCap β n m := by
    dsimp only [F]
    rw [(hd r hr).deriv]
    exact maskedIndexedFork_velocity_bound β hβ μ a (kernelLevel r) c keep T m hM x
  simpa only [F,kernelLevel_coe] using norm_sub_le_Icc_of_norm_deriv_le_Ioo (show (a:ℝ)≤c from hac) hc
    (fun r hr => (hd r hr).differentiableAt) hb (show (q:ℝ)∈Icc (a:ℝ) c from hq) (show (p:ℝ)∈Icc (a:ℝ) c from hp)

end
end SKSharp.Scalar
