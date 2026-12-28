module
public import EnergyNodeDifference
public import EnergyStep

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def nodeLinearNorm (n : ℕ) (β t : ℝ) : ℝ :=
  nodeInnovationAmplitude n β t * Real.sqrt (vectorGaussianNormMoment n 2)

def nodeLinearSquareNorm (n : ℕ) (β t : ℝ) : ℝ :=
  (nodeInnovationAmplitude n β t)^2 * Real.sqrt (vectorGaussianNormMoment n 4)

def nodeSquareStepError (n : ℕ) (β t : ℝ) : ℝ :=
  5*(nodeDifferenceAmplitude n β t+nodeLinearNorm n β t)*nodeApproxError n β t +
    nodeDifferenceAmplitude n β t*nodeLinearSquareNorm n β t

theorem dyadic_markedSquare_approx (μ : Paper.ParisiMeasure) (j : ℕ) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (f d : Configuration n → ℝ)
    (hf : ∀ σ, |f σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (i u : ℕ) (hi : i ≤ u) (hu : u ≤ vectorDyadicIndex j+3)
    (H : VectorDisorderBrownianSample n → ℝ)
    (hH : Measurable[vectorBrownianFiltration n
      ((Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)).q i).toNNReal] H)
    (hHb : ∀ ω, ‖H ω‖ ≤ 1) (y : ℝ) (hy : ‖y‖ ≤ 1) :
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let P := vectorFiniteDisorderTilt s β t a
    let X := fun z => nodeObservable s β t ht.le f z
    let weight := fun z => nodeObservable s β t ht.le d z
    let r := (s.q i).toNNReal
    let v := (s.q u).toNNReal
    let h := (v:ℝ)-r
    let D := nodeInnovationCoefficient s β t ht.le d u r
    let C := nodeInnovationCoefficient s β t ht.le f u r
    |(∫ ω, H ω*(weight u ω*(2*X u ω*y-X u ω^2)-weight i ω*(2*X i ω*y-X i ω^2)) ∂P) -
      h*(∫ ω, H ω*(2*(y-X i ω)*(∑ l, D l ω*C l ω)-weight i ω*(∑ l, C l ω*C l ω)) ∂P)| ≤
      nodeSquareStepError n β t*h*Real.sqrt h := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let ν := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let X := fun z => nodeObservable s β t ht.le f z
  let weight := fun z => nodeObservable s β t ht.le d z
  let r := (s.q i).toNNReal
  let v := (s.q u).toNNReal
  let h := (v:ℝ)-r
  let D := nodeInnovationCoefficient s β t ht.le d u r
  let C := nodeInnovationCoefficient s β t ht.le f u r
  let L := nodeInnovation s β t ht.le f u r v
  let K := nodeInnovation s β t ht.le d u r v
  let U := X u-X i
  let V := weight u-weight i
  let A := nodeLinearNorm n β t
  let B := nodeApproxError n β t
  let N := nodeDifferenceAmplitude n β t
  let J := nodeLinearSquareNorm n β t
  let W₁ := fun ω => H ω*(2*(y-X i ω))
  let W₂ := fun ω => H ω*weight i ω
  have hrv : r ≤ v := Real.toNNReal_mono (s.q_mono' u hu i hi)
  have hh : 0 ≤ h := sub_nonneg.mpr (show (r:ℝ) ≤ v from hrv)
  have hA : 0 ≤ A := mul_nonneg (nodeInnovationAmplitude_nonneg n β t) (Real.sqrt_nonneg _)
  have hB : 0 ≤ B := nodeApproxError_nonneg n β t ht.le
  have hN : 0 ≤ N := nodeDifferenceAmplitude_nonneg n β t ht.le
  have hJ : 0 ≤ J := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hm := (vectorBrownianFiltration n).le r
  have hX (z : ℕ) := adapted_nodeObservable s β t ht.le f z
  have hweight (z : ℕ) := adapted_nodeObservable s β t ht.le d z
  have hXb (z : ℕ) := nodeObservable_bound s β t ht.le f hf z
  have hweightb (z : ℕ) := nodeObservable_bound s β t ht.le d hd z
  have hW₁ : Measurable[vectorBrownianFiltration n r] W₁ :=
    hH.mul (measurable_const.mul (measurable_const.sub (hX i)))
  have hW₂ : Measurable[vectorBrownianFiltration n r] W₂ :=
    hH.mul (hweight i)
  have hW₁b (ω : VectorDisorderBrownianSample n) : ‖W₁ ω‖ ≤ 4 := by
    unfold W₁
    rw [norm_mul,norm_mul,Real.norm_ofNat]
    have hh' : ‖y-X i ω‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hy,hXb i ω])
    exact (mul_le_mul (hHb ω) (mul_le_mul_of_nonneg_left hh' (by norm_num))
      (by positivity) zero_le_one).trans_eq (by norm_num)
  have hW₂b (ω : VectorDisorderBrownianSample n) : ‖W₂ ω‖ ≤ 1 := by
    unfold W₂
    rw [norm_mul]
    exact (mul_le_mul (hHb ω) (hweightb i ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hId := markedSquareStep (P := P) hm (X i) (X u) (weight i) (weight u) H y 1 zero_le_one
    (hX i).stronglyMeasurable (hweight i).stronglyMeasurable hH.stronglyMeasurable
    ((hX u).mono ((vectorBrownianFiltration n).le _) le_rfl).stronglyMeasurable
    ((hweight u).mono ((vectorBrownianFiltration n).le _) le_rfl).stronglyMeasurable
    (fun ω => ⟨hXb i ω,hXb u ω,hweightb i ω,hweightb u ω,hHb ω⟩)
    (conditional_nodeObservable s β t a hβ ht f i u hi hu)
    (conditional_nodeObservable s β t a hβ ht d i u hi hu)
  obtain ⟨hU,hL,hL2,hLn,hL2n,hUL,hUn⟩ := dyadic_nodeDifference_L2 μ j β t a hβ ht f hf i u hi hu
  obtain ⟨hV,hK,_,hKn,_,hVK,hVn⟩ := dyadic_nodeDifference_L2 μ j β t a hβ ht d hd i u hi hu
  have hδV : lpNorm V 2 P ≤ N*Real.sqrt h := hVn
  have hδU : lpNorm U 2 P ≤ N*Real.sqrt h := hUn
  have hδLe : lpNorm L 2 P ≤ A*Real.sqrt h := hLn
  have hδUL : lpNorm (U-L) 2 P ≤ B*h := hUL
  have hδVK : lpNorm (V-K) 2 P ≤ B*h := hVK
  have hδL2 : lpNorm (fun ω => L ω^2) 2 P ≤ J*h := hL2n
  have hI₁ := integral_weighted_cross_error (P := P) W₁ V U K L (by norm_num)
    (.of_forall hW₁b) hV hU hK hL
  have hI₂ := integral_weighted_square_error (P := P) H (weight i) (weight u) U L
    zero_le_one zero_le_one (.of_forall hHb) (.of_forall (hweightb u)) hV hU hL hL2
  have e1 : |∫ ω, W₁ ω*(V ω*U ω-K ω*L ω) ∂P| ≤ 4*(N+A)*B*h*Real.sqrt h := by
    refine hI₁.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hδV hδUL lpNorm_nonneg (by positivity))
      (mul_le_mul hδVK hδLe lpNorm_nonneg (by positivity))) (by norm_num)).trans_eq ?_)
    ring
  have e2 : |∫ ω, H ω*(weight u ω*(U ω)^2-weight i ω*(L ω)^2) ∂P| ≤
      ((N+A)*B+N*J)*h*Real.sqrt h := by
    refine hI₂.trans ?_
    simp only [one_mul]
    refine (add_le_add (mul_le_mul (add_le_add hδU hδLe) hδUL lpNorm_nonneg (by positivity))
      (mul_le_mul hδV hδL2 lpNorm_nonneg (by positivity))).trans_eq ?_
    ring
  have hP : vectorMeasureDisorderTilt (n:=n) ν β t a = P :=
    vectorMeasureDisorderTilt_grid_eq_finite μ j β t a ht.le
  have hCov (W : VectorDisorderBrownianSample n → ℝ) (G : ℝ) (hG : 0 ≤ G)
      (hw : Measurable[vectorBrownianFiltration n r] W) (hwb : ∀ ω, ‖W ω‖ ≤ G)
      (C₁ C₂ : Fin n → VectorDisorderBrownianSample n → ℝ)
      (hc₁ : ∀ l, Measurable[vectorBrownianFiltration n r] (C₁ l))
      (hc₂ : ∀ l, Measurable[vectorBrownianFiltration n r] (C₂ l))
      (hb₁ : ∀ l ω, ‖C₁ l ω‖ ≤ nodeInnovationAmplitude n β t)
      (hb₂ : ∀ l ω, ‖C₂ l ω‖ ≤ nodeInnovationAmplitude n β t) :
      (∫ ω, W ω*(incrementLinear r v C₁ ω*incrementLinear r v C₂ ω) ∂P) =
          h*∫ ω, W ω*(∑ l, C₁ l ω*C₂ l ω) ∂P ∧
        Integrable (fun ω => W ω*(∑ l, C₁ l ω*C₂ l ω)) P := by
    have hi' (g h : Fin n) : Integrable (fun ω => W ω*(C₁ g ω*C₂ h ω)) P := by
      have hm' := (hw.mul ((hc₁ g).mul (hc₂ h))).mono hm le_rfl
      apply Integrable.of_bound hm'.aestronglyMeasurable (G*(nodeInnovationAmplitude n β t)^2)
      exact .of_forall fun ω => by
        change ‖W ω*(C₁ g ω*C₂ h ω)‖ ≤ _
        rw [norm_mul,norm_mul,pow_two]
        exact mul_le_mul (hwb ω) (mul_le_mul (hb₁ g ω) (hb₂ h ω) (norm_nonneg _)
          (nodeInnovationAmplitude_nonneg n β t)) (by positivity) hG
    have hx := integral_incrementLinear_product ν β t a ht.le r v hrv C₁ C₂ W hc₁ hc₂ hw
      (fun g h => by rw [hP]; exact hi' g h)
    rw [hP] at hx
    refine ⟨hx,?_⟩
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (fun l _ => hi' l l)
  have hC := nodeInnovationCoefficient_past s β t ht.le f hf u r
  have hD := nodeInnovationCoefficient_past s β t ht.le d hd u r
  have hCb := nodeInnovationCoefficient_bound s β t ht.le f hf u r
  have hDb := nodeInnovationCoefficient_bound s β t ht.le d hd u r
  obtain ⟨hIp,hS₁⟩ := hCov W₁ 4 (by norm_num) hW₁ hW₁b D C hD hC hDb hCb
  obtain ⟨hIq₀,hS₂⟩ := hCov W₂ 1 (by norm_num) hW₂ hW₂b C C hC hC hCb hCb
  have hIq : (∫ ω, W₂ ω*L ω^2 ∂P) = h*∫ ω, W₂ ω*(∑ l, C l ω*C l ω) ∂P := by
    simpa only [L,nodeInnovation,pow_two] using hIq₀
  have hi1 : Integrable (fun ω => W₁ ω*(V ω*U ω)) P :=
    (hV.integrable_mul hU).bdd_mul ((hW₁.mono hm le_rfl).aestronglyMeasurable) (.of_forall hW₁b)
  have hi2 : Integrable (fun ω => H ω*(weight u ω*(U ω)^2)) P := by
    have hU2 : Integrable (fun ω => (U ω)^2) P := by
      simp only [pow_two]
      change Integrable (U*U) P
      exact hU.integrable_mul hU
    have hb (ω : VectorDisorderBrownianSample n) : ‖H ω*weight u ω‖ ≤ 1 :=
      (norm_mul _ _).le.trans ((mul_le_mul (hHb ω) (hweightb u ω) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
    have hM : Measurable (fun ω => H ω*weight u ω) :=
      (hH.mono hm le_rfl).mul ((hweight u).mono ((vectorBrownianFiltration n).le _) le_rfl)
    simpa only [mul_assoc] using hU2.bdd_mul hM.aestronglyMeasurable (.of_forall hb)
  have hi3 : Integrable (fun ω => W₁ ω*(K ω*L ω)) P :=
    (hK.integrable_mul hL).bdd_mul ((hW₁.mono hm le_rfl).aestronglyMeasurable) (.of_forall hW₁b)
  have hi4 : Integrable (fun ω => W₂ ω*(L ω)^2) P :=
    (hL2.integrable (by norm_num)).bdd_mul ((hW₂.mono hm le_rfl).aestronglyMeasurable) (.of_forall hW₂b)
  change |(∫ ω, H ω*(weight u ω*(2*X u ω*y-X u ω^2)-weight i ω*(2*X i ω*y-X i ω^2)) ∂P) -
    h*(∫ ω, H ω*(2*(y-X i ω)*(∑ l, D l ω*C l ω)-weight i ω*(∑ l, C l ω*C l ω)) ∂P)| ≤ _
  rw [hId]
  have eL (ω : VectorDisorderBrownianSample n) :
      H ω*(2*(weight u ω-weight i ω)*(X u ω-X i ω)*(y-X i ω)-weight u ω*(X u ω-X i ω)^2) =
        W₁ ω*(V ω*U ω)-H ω*(weight u ω*(U ω)^2) := by
    simp only [W₁,U,V,Pi.sub_apply]
    ring
  have eR (ω : VectorDisorderBrownianSample n) :
      H ω*(2*(y-X i ω)*(∑ l, D l ω*C l ω)-weight i ω*(∑ l, C l ω*C l ω)) =
        W₁ ω*(∑ l, D l ω*C l ω)-W₂ ω*(∑ l, C l ω*C l ω) := by
    simp only [W₁,W₂]
    ring
  simp_rw [eL,eR]
  rw [integral_sub hi1 hi2,integral_sub hS₁ hS₂,mul_sub,← hIq]
  have hIp' : (∫ ω, W₁ ω*(K ω*L ω) ∂P)=h*(∫ ω,W₁ ω*(∑ l,D l ω*C l ω) ∂P) := hIp
  rw [← hIp']
  have he :
      (∫ ω, W₁ ω*(V ω*U ω) ∂P) - (∫ ω, H ω*(weight u ω*(U ω)^2) ∂P) -
          ((∫ ω, W₁ ω*(K ω*L ω) ∂P)-(∫ ω, W₂ ω*(L ω)^2 ∂P)) =
        (∫ ω, W₁ ω*(V ω*U ω-K ω*L ω) ∂P) -
          (∫ ω, H ω*(weight u ω*(U ω)^2-weight i ω*(L ω)^2) ∂P) := by
    simp_rw [mul_sub]
    have hR : Integrable (fun ω => H ω*(weight i ω*(L ω)^2)) P := by
      simpa only [W₂,mul_assoc] using hi4
    rw [integral_sub hi1 hi3,integral_sub hi2 hR]
    have hEq : (fun ω => H ω*(weight i ω*(L ω)^2)) = fun ω => W₂ ω*(L ω)^2 := by
      funext ω
      unfold W₂
      ring
    rw [hEq]
    ring
  rw [he]
  exact ((abs_sub _ _).trans (add_le_add e1 e2)).trans_eq
    (by unfold nodeSquareStepError N A B J; ring)

end
end SKSharp.Energy
