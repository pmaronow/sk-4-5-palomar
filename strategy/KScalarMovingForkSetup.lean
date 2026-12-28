module
public import KScalarMovementIncrement

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped Classical BigOperators NNReal Topology

namespace SKSharp.Scalar
noncomputable section

variable {n : ℕ}

def indexedPayoffMean (β : ℝ) (μ : Paper.ParisiMeasure)
    (a c : Paper.Overlap) (F : Fin n → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let b := max a (kernelLevel t)
  compactTransition β μ a b (fun y => ∏ i, compactTransition β μ b c (F i) y) x

theorem indexedPayoffMean_eval (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b c : Paper.Overlap) (hab : a ≤ b) (F : Fin n → ℝ → ℝ) (x : ℝ) :
    indexedPayoffMean β μ a c F x b =
      compactTransition β μ a b (fun y => ∏ i, compactTransition β μ b c (F i) y) x := by
  simp only [indexedPayoffMean,kernelLevel,projIcc_of_mem zero_le_one b.property,max_eq_right hab]

theorem indexedContinuation_uniform (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) :
    ∃ B : ℝ≥0, ∀ (a c : Paper.Overlap) (i : Fin n),
      let J := (j i).continuation β hβ μ a c
      J.bound ≤ B ∧ J.firstBound ≤ B ∧ J.secondBound ≤ B := by
  let M (i : Fin n) := max (j i).bound (max (j i).firstBound (j i).secondBound)
  let B := Finset.univ.sup M
  let E := (Real.exp (β^2)).toNNReal
  let K := (β^2*uniformSpatialConstant β 2*(Real.exp (β^2))^2).toNNReal
  let C := max B (max (B*E) (B*E^2+B*K))
  refine ⟨C,?_⟩
  intro a c i
  have hB : M i ≤ B := Finset.le_sup (f := M) (Finset.mem_univ i)
  have h₀ : (j i).bound ≤ B := (le_max_left _ _).trans hB
  have h₁ : (j i).firstBound ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have h₂ : (j i).secondBound ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  change (j i).bound ≤ C ∧ (j i).firstBound*E ≤ C ∧ (j i).secondBound*E^2+(j i).firstBound*K ≤ C
  exact ⟨h₀.trans (le_max_left _ _),
    (mul_le_mul_of_nonneg_right h₁ zero_le).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (add_le_add (mul_le_mul_of_nonneg_right h₂ zero_le) (mul_le_mul_of_nonneg_right h₁ zero_le)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem indexedPayoffMean_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a u v c : Paper.Overlap) (hau : a ≤ u) (huv : u ≤ v) (hvc : v ≤ c)
    {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) (x : ℝ) :
    indexedPayoffMean β μ a c F x v-indexedPayoffMean β μ a c F x u =
      compactTransition β μ a u (indexedContinuationDefect β μ u v (fun i => compactTransition β μ v c (F i))) x := by
  let G (i : Fin n) := compactTransition β μ v c (F i)
  let J (i : Fin n) := (j i).continuation β hβ μ v c
  let Jp := indexedPayoffJet G J
  let KG (i : Fin n) := (J i).continuation β hβ μ u v
  let Kp := indexedPayoffJet (fun i => compactTransition β μ u v (G i)) KG
  let M := Jp.continuation β hβ μ u v
  rw [indexedPayoffMean_eval β μ a v c (hau.trans huv),indexedPayoffMean_eval β μ a u c hau,
    compactTransition_semigroup β hβ μ a u v hau huv Jp.continuous.measurable Jp.bounded]
  have hF (i : Fin n) : compactTransition β μ u c (F i) = compactTransition β μ u v (G i) :=
    funext (compactTransition_semigroup β hβ μ u v c huv hvc (j i).continuous.measurable (j i).bounded)
  simp_rw [hF]
  unfold indexedContinuationDefect
  exact (compactTransition_sub β μ a u M.continuous.measurable Kp.continuous.measurable M.bounded Kp.bounded x).symm

def indexedPayoffDensity (β : ℝ) (μ : Paper.ParisiMeasure)
    (v c : Paper.Overlap) {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) (y : ℝ) : ℝ :=
  β^2/2*retainedCrossing (fun i => compactTransition β μ v c (F i) y)
    (fun i => payoffDerivative β μ (j i) v (max v c) y)
    (fun i => payoffDerivative β μ (j i) v (max v c) y)

def indexedPayoffVelocity (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b v c : Paper.Overlap) {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) (x : ℝ) : ℝ :=
  compactTransition β μ a b (indexedPayoffDensity β μ v c j) x

set_option maxHeartbeats 1000000 in
theorem continuous_indexedPayoffDensity (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (c : Paper.Overlap) {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) :
    Continuous (fun p : Paper.Overlap×ℝ => indexedPayoffDensity β μ p.1 c j p.2) := by
  let f (v : Paper.Overlap) (i : Fin n) := compactTransition β μ v c (F i)
  let D (v : Paper.Overlap) (i : Fin n) := payoffDerivative β μ (j i) v (max v c)
  have hF (i : Fin n) : Continuous (fun p : Paper.Overlap×ℝ => f p.1 i p.2) :=
    continuous_compactTransition_family (Z := Paper.Overlap×ℝ) β (fun _ => μ) continuous_const Prod.fst
      (fun _ => c) continuous_fst continuous_const Prod.snd continuous_snd
      (fun _ => F i) ((j i).continuous.comp continuous_snd) (fun _ => (j i).bounded)
  have hD (i : Fin n) : Continuous (fun p : Paper.Overlap×ℝ => D p.1 i p.2) := by
    have h : Continuous (fun p : Paper.Overlap×ℝ => (p.1,max p.1 c,p.2)) :=
      continuous_fst.prodMk ((continuous_fst.max continuous_const).prodMk continuous_snd)
    exact (continuous_payoffDerivative β hβ μ (j i)).comp h
  unfold indexedPayoffDensity retainedCrossing productExceptTwo
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro k _
  by_cases e : k=i
  · simp only [e,ite_true,continuous_const]
  · simp only [e,ite_false]
    exact ((hD i).mul (hD k)).mul (continuous_finsetProd _ (fun i _ => hF i))

theorem indexedPayoffDensity_bounded (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v c : Paper.Overlap) (y : ℝ), ‖indexedPayoffDensity β μ v c j y‖ ≤ C := by
  obtain ⟨B,hB⟩ := indexedContinuation_uniform β hβ μ j
  obtain ⟨C,hC₀,hC⟩ := retainedCrossing_jetBound n B
  refine ⟨β^2/2*C,by positivity,?_⟩
  intro v c y
  let J (i : Fin n) := (j i).continuation β hβ μ v c
  have h := hC (fun i => compactTransition β μ v c (F i)) J (hB v c) y
  change ‖β^2/2*retainedCrossing (fun i => compactTransition β μ v c (F i) y)
    (fun i => (J i).first y) (fun i => (J i).first y)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ β^2/2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

set_option maxHeartbeats 340000 in
theorem continuous_indexedPayoffVelocity (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c : Paper.Overlap) {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) (x : ℝ)
    (u v : ℝ → Paper.Overlap) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t : ℝ => indexedPayoffVelocity β μ a (u t) (v t) c j x) := by
  obtain ⟨C,_,hC⟩ := indexedPayoffDensity_bounded β hβ μ (F := F) j
  let K (t : ℝ) := indexedPayoffDensity β μ (v t) c j
  have hk : Continuous (Function.uncurry K) := by
    have harg : Continuous (fun p : ℝ×ℝ => (v p.1,p.2)) :=
      (hv.comp continuous_fst).prodMk continuous_snd
    simpa only [Function.comp_def,Function.uncurry_def,K] using
      (continuous_indexedPayoffDensity β hβ μ c (F := F) j).comp harg
  have hb (t y : ℝ) : ‖K t y‖ ≤ C := hC (v t) c y
  unfold indexedPayoffVelocity
  exact continuous_compactTransition_family (Z := ℝ) β (fun _ => μ) continuous_const
    (fun _ => a) u continuous_const hu (fun _ => x) continuous_const K hk hb

end
end SKSharp.Scalar
