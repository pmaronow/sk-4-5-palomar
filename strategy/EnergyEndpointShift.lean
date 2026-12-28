module
public import EnergyDiscreteGenerator

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

def finiteStateMotionBound (n : ℕ) (β t : ℝ) : ℝ :=
  ((1-t)*β^2)*Real.sqrt (n:ℝ) + Real.sqrt ((1-t)*β^2)*vectorGaussianNormMoment n 1

theorem finiteStateMotionBound_nonneg (n : ℕ) (β t : ℝ) (ht : t ≤ 1) :
    0 ≤ finiteStateMotionBound n β t :=
  add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (vectorGaussianNormMoment_nonneg n 1))

theorem finiteState_expected_motion (s : RSBScheme k) (μ : Paper.ParisiMeasure) (β t a : ℝ)
    (ht : t ≤ 1) (r v : ℝ≥0) (hrv : r ≤ v) (hv : v ≤ 1) :
    let P := vectorMeasureDisorderTilt (n:=n) μ β t a
    let Δ := fun ω => vectorFiniteState s β t ht v ω - vectorFiniteState s β t ht r ω
    Integrable (fun ω => ‖Δ ω‖) P ∧
      (∫ ω, ‖Δ ω‖ ∂P) ≤ finiteStateMotionBound n β t*Real.sqrt ((v:ℝ)-r) := by
  let P := vectorMeasureDisorderTilt (n:=n) μ β t a
  let : IsProbabilityMeasure P := vectorMeasureDisorderTilt_probability μ β t a ht
  let Δ := fun ω : VectorDisorderBrownianSample n =>
    vectorFiniteState s β t ht v ω-vectorFiniteState s β t ht r ω
  let B := fun ω : VectorDisorderBrownianSample n => ‖disorderVectorBrownianIncrement r v ω‖
  let h := (v:ℝ)-r
  let c := (1-t)*β^2
  let D := c*Real.sqrt (n:ℝ)*h
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)
  have h0 : 0 ≤ h := sub_nonneg.mpr (show (r:ℝ) ≤ v from hrv)
  have h1 : h ≤ 1 := (sub_le_self _ r.coe_nonneg).trans (show (v:ℝ) ≤ 1 from hv)
  have hm (q : ℝ≥0) : Measurable (vectorFiniteState (n:=n) s β t ht q) :=
    (measurable_vectorFiniteJointState (n:=n) s β t ht q).snd
  have hΔm : Measurable Δ := (hm v).sub (hm r)
  have hB : Integrable B P := by
    simpa only [B,pow_one] using integrable_tilted_increment_norm_pow (n:=n) μ β t a ht r v hrv 1
  have hΔ (ω : VectorDisorderBrownianSample n) : ‖Δ ω‖ ≤ D+Real.sqrt c*B ω := by
    let Z := Real.sqrt c • disorderVectorBrownianIncrement r v ω
    have he : Δ ω = (Δ ω-Z)+Z := by abel
    have h := finiteState_drift_remainder (n:=n) s β t ht r v hrv ω
    have hZ : ‖Z‖ = Real.sqrt c * B ω := by rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    nth_rw 1 [he]
    exact (norm_add_le _ _).trans (add_le_add h hZ.le)
  have hDom : Integrable (fun ω => D+Real.sqrt c*B ω) P := (integrable_const D).add (hB.const_mul _)
  have hi : Integrable (fun ω => ‖Δ ω‖) P :=
    hDom.mono' hΔm.norm.aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hΔ ω)
  refine ⟨hi,(integral_mono hi hDom hΔ).trans ?_⟩
  rw [integral_add (integrable_const D) (hB.const_mul _),integral_const,probReal_univ,one_smul]
  change D+(∫ ω, Real.sqrt c*B ω ∂P) ≤ _
  rw [integral_const_mul]
  have hB' : (∫ ω,B ω ∂P) = Real.sqrt h*vectorGaussianNormMoment n 1 := by
    simpa only [B,pow_one] using integral_tilted_increment_norm_pow (n:=n) μ β t a ht r v hrv 1
  rw [hB']
  have hs : h ≤ Real.sqrt h := (Real.le_sqrt h0 h0).mpr
    (by nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)])
  unfold D finiteStateMotionBound
  change c*Real.sqrt (n:ℝ)*h+Real.sqrt c*(Real.sqrt h*vectorGaussianNormMoment n 1) ≤ _
  have hstep : c*Real.sqrt (n:ℝ)*h+Real.sqrt c*(Real.sqrt h*vectorGaussianNormMoment n 1) ≤
      c*Real.sqrt (n:ℝ)*Real.sqrt h+Real.sqrt c*(Real.sqrt h*vectorGaussianNormMoment n 1) :=
    add_le_add_left (mul_le_mul_of_nonneg_left hs (mul_nonneg hc (Real.sqrt_nonneg _))) _
  exact hstep.trans_eq (by
    change _ = (c*Real.sqrt (n:ℝ)+Real.sqrt c*vectorGaussianNormMoment n 1)*Real.sqrt h
    ring)

theorem nodeInnovationCoefficient_shift (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1)
    (i : ℕ) (r v : ℝ≥0) (l : Fin n) (ω : VectorDisorderBrownianSample n) :
    ‖nodeInnovationCoefficient s β t ht d i r l ω -
      nodeInnovationCoefficient s β t ht d i v l ω‖ ≤
      Real.sqrt ((1-t)*β^2)*nodeDerivativeLip n *
        ‖vectorFiniteState s β t ht v ω-vectorFiniteState s β t ht r ω‖ := by
  let f := fun y => vectorBackwardMean s β t d i (ω.1,y)
  let x := vectorFiniteState s β t ht r ω
  let y := vectorFiniteState s β t ht v ω
  let A := fderiv ℝ f x - fderiv ℝ f y
  let e : Field n := EuclideanSpace.single l 1
  let c := Real.sqrt ((1-t)*β^2)
  change ‖c*(fderiv ℝ f x) e-c*(fderiv ℝ f y) e‖ ≤ c*nodeDerivativeLip n * ‖y-x‖
  rw [← mul_sub,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change c*‖A e‖ ≤ _
  have hE : ‖e‖ = 1 := by unfold e; simp
  have hLip : LipschitzWith (nodeDerivativeLip n).toNNReal (fderiv ℝ f) := by
    simpa only [nodeDerivativeLip,nodeDerivativeBound,mul_one] using
      (nodeObservable_spatial_jets s β t d 1 hd i ω.1).2.2
  have hK : 0 ≤ nodeDerivativeLip n := by unfold nodeDerivativeLip; positivity
  have hA := hLip.norm_sub_le x y
  rw [Real.coe_toNNReal _ hK,norm_sub_rev x y] at hA
  exact (mul_le_mul_of_nonneg_left (((A.le_opNorm e).trans_eq (by rw [hE,mul_one])).trans hA)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

private theorem integral_norm_le_L2_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, ‖f ω‖ ∂P) ≤ lpNorm f 2 P := by
  have h := integral_norm_product_le hf (show MemLp (fun _ : Ω => (1:ℝ)) 2 P from memLp_const 1)
  simpa only [norm_one,mul_one,lpNorm_const' (by norm_num : (2:ENNReal) ≠ 0)
    (by norm_num),probReal_univ,Real.one_rpow] using h

private theorem abs_sum_product_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) (hg : ∀ l, |g l| ≤ C) :
    |∑ l, f l*g l| ≤ (Fintype.card ι : ℝ)*C^2 := by
  calc
    _ ≤ ∑ l, |f l*g l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, C^2 := Finset.sum_le_sum fun l _ => by
      rw [abs_mul,pow_two]
      exact mul_le_mul (hf l) (hg l) (abs_nonneg _) ((abs_nonneg _).trans (hf l))
    _ = _ := by simp

private theorem abs_sum_product_sub_le {ι : Type*} [Fintype ι] (f g f' g' : ι → ℝ) (C K : ℝ)
    (hf : ∀ l, |f l| ≤ C) (hg' : ∀ l, |g' l| ≤ C)
    (hF : ∀ l, |f l-f' l| ≤ K) (hG : ∀ l, |g l-g' l| ≤ K) :
    |(∑ l, f l*g l) - ∑ l, f' l*g' l| ≤ (Fintype.card ι : ℝ)*(2*C*K) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ l, |f l*g l-f' l*g' l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, 2*C*K := Finset.sum_le_sum fun l _ => by
      rw [show f l*g l-f' l*g' l = f l*(g l-g' l)+(f l-f' l)*g' l by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      refine (add_le_add (mul_le_mul (hf l) (hG l) (abs_nonneg _) ((abs_nonneg _).trans (hf l)))
        (mul_le_mul (hF l) (hg' l) (abs_nonneg _) ((abs_nonneg _).trans (hF l)))).trans_eq (by ring)
    _ = _ := by simp

def nodeScoreSource (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (f d : Configuration n → ℝ) (i u : ℕ) (y : ℝ) (ω : VectorDisorderBrownianSample n) : ℝ :=
  let x := nodeObservable s β t ht f i ω
  let p := nodeObservable s β t ht d i ω
  let D := nodeInnovationCoefficient s β t ht d u (s.q i).toNNReal
  let C := nodeInnovationCoefficient s β t ht f u (s.q i).toNNReal
  2*(y-x)*(∑ l, D l ω*C l ω)-p*(∑ l, C l ω*C l ω)

theorem nodeScoreSource_past (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (f d : Configuration n → ℝ) (hf : ∀ σ, |f σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (i u : ℕ) (y : ℝ) :
    Measurable[vectorBrownianFiltration n (s.q i).toNNReal] (nodeScoreSource s β t ht f d i u y) := by
  have hD := nodeInnovationCoefficient_past s β t ht d hd u (s.q i).toNNReal
  have hC := nodeInnovationCoefficient_past s β t ht f hf u (s.q i).toNNReal
  have hX := adapted_nodeObservable s β t ht f i
  have hP := adapted_nodeObservable s β t ht d i
  have hSum (g : Fin n → VectorDisorderBrownianSample n → ℝ)
      (hg : ∀ l, Measurable[vectorBrownianFiltration n (s.q i).toNNReal] (g l)) :
      Measurable[vectorBrownianFiltration n (s.q i).toNNReal] (fun ω =>
        ∑ l, g l ω*nodeInnovationCoefficient s β t ht f u (s.q i).toNNReal l ω) :=
    Finset.measurable_sum _ fun l _ => (hg l).mul (hC l)
  exact ((measurable_const.mul (measurable_const.sub hX)).mul (hSum _ hD)).sub
    (hP.mul (hSum _ hC))

theorem nodeScoreSource_bound (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (f d : Configuration n → ℝ) (hf : ∀ σ, |f σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (i u : ℕ) (y : ℝ) (hy : ‖y‖ ≤ 1) (ω : VectorDisorderBrownianSample n) :
    ‖nodeScoreSource s β t ht f d i u y ω‖ ≤ 5*(n:ℝ)*(nodeInnovationAmplitude n β t)^2 := by
  let C := nodeInnovationAmplitude n β t
  let D := nodeInnovationCoefficient s β t ht d u (s.q i).toNNReal
  let B := nodeInnovationCoefficient s β t ht f u (s.q i).toNNReal
  let X := nodeObservable s β t ht f i ω
  let P := nodeObservable s β t ht d i ω
  have hDb (l : Fin n) : |D l ω| ≤ C := nodeInnovationCoefficient_bound s β t ht d hd u _ l ω
  have hBb (l : Fin n) : |B l ω| ≤ C := nodeInnovationCoefficient_bound s β t ht f hf u _ l ω
  have hX : ‖y-X‖ ≤ 2 := (norm_sub_le _ _).trans
    (by linarith only [hy,nodeObservable_bound s β t ht f hf i ω])
  have hP : ‖P‖ ≤ 1 := nodeObservable_bound s β t ht d hd i ω
  have hT : ‖∑ l,D l ω*B l ω‖ ≤ (n:ℝ)*C^2 := by
    simpa only [Real.norm_eq_abs,Fintype.card_fin] using
      abs_sum_product_le (fun l => D l ω) (fun l => B l ω) C hDb hBb
  have hS : ‖∑ l,B l ω*B l ω‖ ≤ (n:ℝ)*C^2 := by
    simpa only [Real.norm_eq_abs,Fintype.card_fin] using
      abs_sum_product_le (fun l => B l ω) (fun l => B l ω) C hBb hBb
  change ‖2*(y-X)*(∑ l,D l ω*B l ω)-P*(∑ l,B l ω*B l ω)‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul,Real.norm_ofNat]
  exact (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num)) hT (norm_nonneg _) (by norm_num))
    (mul_le_mul hP hS (norm_nonneg _) zero_le_one)).trans_eq (by unfold C; ring)

private theorem abs_sourceShift {y x x' p p' T T' S S' M R : ℝ}
    (hX : |y-x'| ≤ 2) (hp : |p'| ≤ 1)
    (hT : |T| ≤ M) (hS : |S| ≤ M) (hTd : |T-T'| ≤ R) (hSd : |S-S'| ≤ R) :
    |(2*(y-x)*T-p*S) - (2*(y-x')*T'-p'*S')| ≤
      (2*|x'-x|+|p-p'|)*M+5*R := by
  have hM := (abs_nonneg _).trans hT
  have h0 := (abs_nonneg _).trans hTd
  have eT : 2*(y-x)*T-2*(y-x')*T' = (2*(x'-x))*T+2*(y-x')*(T-T') := by ring
  have eS : p*S-p'*S' = (p-p')*S+p'*(S-S') := by ring
  rw [sub_sub_sub_comm,eT,eS]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _) |>.trans ?_)
  simp only [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  have h₁ := mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num : (0:ℝ)≤2) (abs_nonneg (x'-x)))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ)≤2)) hTd (abs_nonneg _) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left hS (abs_nonneg (p-p'))
  have h₄ := mul_le_mul hp hSd (abs_nonneg _) zero_le_one
  linarith only [h₁,h₂,h₃,h₄]

def nodeSourceMotionBound (n : ℕ) (β t : ℝ) : ℝ :=
  3*(n:ℝ)*(nodeInnovationAmplitude n β t)^2*nodeDifferenceAmplitude n β t +
    10*(n:ℝ)*nodeInnovationAmplitude n β t *
      Real.sqrt ((1-t)*β^2)*nodeDerivativeLip n*finiteStateMotionBound n β t

theorem dyadic_nodeScoreSource_shift (μ : Paper.ParisiMeasure) (j : ℕ) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (f d : Configuration n → ℝ)
    (hf : ∀ σ, |f σ| ≤ 1) (hd : ∀ σ, |d σ| ≤ 1)
    (i u : ℕ) (hi : i ≤ u) (hu : u ≤ vectorDyadicIndex j+3)
    (H : VectorDisorderBrownianSample n → ℝ) (hHb : ∀ ω, ‖H ω‖ ≤ 1)
    (y : ℝ) (hy : ‖y‖ ≤ 1) :
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let P := vectorFiniteDisorderTilt s β t a
    let r := (s.q i).toNNReal
    let v := (s.q u).toNNReal
    |∫ ω, H ω*(nodeScoreSource s β t ht.le f d i u y ω -
      nodeScoreSource s β t ht.le f d u u y ω) ∂P| ≤
      nodeSourceMotionBound n β t*Real.sqrt ((v:ℝ)-r) := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let ν := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let r := (s.q i).toNNReal
  let v := (s.q u).toNNReal
  let h := (v:ℝ)-r
  let dx := nodeObservable s β t ht.le f u-nodeObservable s β t ht.le f i
  let dp := nodeObservable s β t ht.le d u-nodeObservable s β t ht.le d i
  let dF := fun ω : VectorDisorderBrownianSample n =>
    vectorFiniteState s β t ht.le v ω-vectorFiniteState s β t ht.le r ω
  let C := nodeInnovationAmplitude n β t
  let K := Real.sqrt ((1-t)*β^2)*nodeDerivativeLip n
  let M := (n:ℝ)*C^2
  let A := 2*(n:ℝ)*C*K
  have hC : 0 ≤ C := nodeInnovationAmplitude_nonneg n β t
  have hK : 0 ≤ K := by unfold K nodeDerivativeLip; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hrv : r ≤ v := Real.toNNReal_mono (s.q_mono' u hu i hi)
  have hv : v ≤ 1 := Real.toNNReal_le_one.mpr (s.q_le_one hu)
  have hP : vectorMeasureDisorderTilt (n:=n) ν β t a = P :=
    vectorMeasureDisorderTilt_grid_eq_finite μ j β t a ht.le
  obtain ⟨hF,hFn⟩ := finiteState_expected_motion (n:=n) s ν β t a ht.le r v hrv hv
  rw [hP] at hF hFn
  obtain ⟨hx,_,_,_,_,_,hxn⟩ := dyadic_nodeDifference_L2 μ j β t a hβ ht f hf i u hi hu
  obtain ⟨hp,_,_,_,_,_,hpn⟩ := dyadic_nodeDifference_L2 μ j β t a hβ ht d hd i u hi hu
  have hx' : MemLp dx 2 P := hx
  have hp' : MemLp dp 2 P := hp
  have hxInt : (∫ ω, ‖dx ω‖ ∂P) ≤ nodeDifferenceAmplitude n β t*Real.sqrt h :=
    (integral_norm_le_L2_prob hx').trans hxn
  have hpInt : (∫ ω, ‖dp ω‖ ∂P) ≤ nodeDifferenceAmplitude n β t*Real.sqrt h :=
    (integral_norm_le_L2_prob hp').trans hpn
  have hX (ω : VectorDisorderBrownianSample n) :
      ‖H ω*(nodeScoreSource s β t ht.le f d i u y ω -
        nodeScoreSource s β t ht.le f d u u y ω)‖ ≤
        2*M*‖dx ω‖+M*‖dp ω‖+5*A*‖dF ω‖ := by
    let B := fun q l => nodeInnovationCoefficient s β t ht.le f u q l ω
    let D := fun q l => nodeInnovationCoefficient s β t ht.le d u q l ω
    let x := fun l => nodeObservable s β t ht.le f l ω
    let p := fun l => nodeObservable s β t ht.le d l ω
    have hBb (q : ℝ≥0) (l : Fin n) : |B q l| ≤ C :=
      nodeInnovationCoefficient_bound s β t ht.le f hf u q l ω
    have hDb (q : ℝ≥0) (l : Fin n) : |D q l| ≤ C :=
      nodeInnovationCoefficient_bound s β t ht.le d hd u q l ω
    have hBd (l : Fin n) : |B r l-B v l| ≤ K*‖dF ω‖ :=
      nodeInnovationCoefficient_shift s β t ht.le f hf u r v l ω
    have hDd (l : Fin n) : |D r l-D v l| ≤ K*‖dF ω‖ :=
      nodeInnovationCoefficient_shift s β t ht.le d hd u r v l ω
    have hT : |∑ l,D r l*B r l| ≤ M := by
      simpa only [M,Fintype.card_fin] using abs_sum_product_le (D r) (B r) C (hDb r) (hBb r)
    have hS : |∑ l,B r l*B r l| ≤ M := by
      simpa only [M,Fintype.card_fin] using abs_sum_product_le (B r) (B r) C (hBb r) (hBb r)
    have hTd : |(∑ l,D r l*B r l) - ∑ l,D v l*B v l| ≤ A*‖dF ω‖ := by
      refine ((abs_sum_product_sub_le (D r) (B r) (D v) (B v) C (K*‖dF ω‖)
        (hDb r) (hBb v) hDd hBd).trans_eq ?_)
      simp only [A,Fintype.card_fin]
      ring
    have hSd : |(∑ l,B r l*B r l) - ∑ l,B v l*B v l| ≤ A*‖dF ω‖ := by
      refine ((abs_sum_product_sub_le (B r) (B r) (B v) (B v) C (K*‖dF ω‖)
        (hBb r) (hBb v) hBd hBd).trans_eq ?_)
      simp only [A,Fintype.card_fin]
      ring
    have hxu : |y-x u| ≤ 2 := (abs_sub _ _).trans (by
      have he : |x u| ≤ 1 := nodeObservable_bound s β t ht.le f hf u ω
      exact (add_le_add hy he).trans_eq (by norm_num))
    have hpu : |p u| ≤ 1 := nodeObservable_bound s β t ht.le d hd u ω
    have he := abs_sourceShift (x := x i) (p := p i) hxu hpu hT hS hTd hSd
    change |nodeScoreSource s β t ht.le f d i u y ω -
      nodeScoreSource s β t ht.le f d u u y ω| ≤ _ at he
    rw [norm_mul,Real.norm_eq_abs (nodeScoreSource s β t ht.le f d i u y ω -
      nodeScoreSource s β t ht.le f d u u y ω)]
    exact (mul_le_mul (hHb ω) he (abs_nonneg _) zero_le_one).trans_eq (by
      simp only [one_mul]
      rw [abs_sub_comm (p i) (p u)]
      change (2*‖dx ω‖+‖dp ω‖)*M+5*(A*‖dF ω‖) = _
      ring)
  have hix : Integrable (fun ω => ‖dx ω‖) P := (hx'.integrable (by norm_num)).norm
  have hip : Integrable (fun ω => ‖dp ω‖) P := (hp'.integrable (by norm_num)).norm
  have hiF : Integrable (fun ω => ‖dF ω‖) P := hF
  have hDom : Integrable (fun ω => 2*M*‖dx ω‖+M*‖dp ω‖+5*A*‖dF ω‖) P :=
    ((hix.const_mul _).add (hip.const_mul _)).add (hiF.const_mul _)
  change ‖∫ ω, H ω*(nodeScoreSource s β t ht.le f d i u y ω -
    nodeScoreSource s β t ht.le f d u u y ω) ∂P‖ ≤ _
  refine (norm_integral_le_of_norm_le hDom (.of_forall hX)).trans ?_
  change (∫ ω, ((fun w => 2*M*‖dx w‖) + (fun w => M*‖dp w‖)) ω + 5*A*‖dF ω‖ ∂P) ≤ _
  rw [integral_add ((hix.const_mul (2*M)).add (hip.const_mul M)) (hiF.const_mul (5*A))]
  change (∫ ω, 2*M*‖dx ω‖+M*‖dp ω‖ ∂P)+(∫ ω, 5*A*‖dF ω‖ ∂P) ≤ _
  rw [integral_add (hix.const_mul (2*M)) (hip.const_mul M)]
  simp_rw [integral_const_mul]
  have hFn' : (∫ ω, ‖dF ω‖ ∂P) ≤ finiteStateMotionBound n β t*Real.sqrt h := hFn
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxInt (by positivity))
    (mul_le_mul_of_nonneg_left hpInt hM)) (mul_le_mul_of_nonneg_left hFn' (by positivity))).trans_eq
      (by unfold nodeSourceMotionBound M A C K; ring)

end
end SKSharp.Energy
