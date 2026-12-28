module
public import EnergyFiniteApprox

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}

def nodeApproxError (n : ℕ) (β t : ℝ) : ℝ :=
  2*((1-t)*β^2)*(nodeDerivativeBound n*Real.sqrt (n:ℝ) +
    nodeDerivativeLip n*Real.sqrt (vectorGaussianNormMoment n 4))

def nodeDifferenceAmplitude (n : ℕ) (β t : ℝ) : ℝ :=
  nodeInnovationAmplitude n β t * Real.sqrt (vectorGaussianNormMoment n 2) +
    nodeApproxError n β t

theorem nodeApproxError_nonneg (n : ℕ) (β t : ℝ) (ht : t ≤ 1) :
    0 ≤ nodeApproxError n β t := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht
  unfold nodeApproxError nodeDerivativeBound nodeDerivativeLip
  positivity

theorem nodeDifferenceAmplitude_nonneg (n : ℕ) (β t : ℝ) (ht : t ≤ 1) :
    0 ≤ nodeDifferenceAmplitude n β t :=
  add_nonneg (mul_nonneg (nodeInnovationAmplitude_nonneg n β t) (Real.sqrt_nonneg _))
    (nodeApproxError_nonneg n β t ht)

theorem dyadic_nodeDifference_L2 (μ : Paper.ParisiMeasure) (j : ℕ) (β t a : ℝ)
    (hβ : β ≠ 0) (ht : t < 1) (d : Configuration n → ℝ) (hd : ∀ σ, |d σ| ≤ 1)
    (i u : ℕ) (hi : i ≤ u) (hu : u ≤ vectorDyadicIndex j+3) :
    let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
    let P := vectorFiniteDisorderTilt s β t a
    let X := fun z => nodeObservable s β t ht.le d z
    let r := (s.q i).toNNReal
    let v := (s.q u).toNNReal
    let I := nodeInnovation s β t ht.le d u r v
    let h := (v:ℝ)-r
    MemLp (X u-X i) 2 P ∧ MemLp I 2 P ∧ MemLp (fun ω => I ω^2) 2 P ∧
      lpNorm I 2 P ≤ nodeInnovationAmplitude n β t*Real.sqrt (vectorGaussianNormMoment n 2)*Real.sqrt h ∧
      lpNorm (fun ω => I ω^2) 2 P ≤
        (nodeInnovationAmplitude n β t)^2*Real.sqrt (vectorGaussianNormMoment n 4)*h ∧
      lpNorm (X u-X i-I) 2 P ≤ nodeApproxError n β t*h ∧
      lpNorm (X u-X i) 2 P ≤ nodeDifferenceAmplitude n β t*Real.sqrt h := by
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let ν := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let P := vectorFiniteDisorderTilt (n:=n) s β t a
  let : IsProbabilityMeasure P := vectorFiniteDisorderTilt_probability s β t a
  let r := (s.q i).toNNReal
  let v := (s.q u).toNNReal
  let X := fun z => nodeObservable s β t ht.le d z
  let I := nodeInnovation s β t ht.le d u r v
  let h := (v:ℝ)-r
  let Y := fun ω : VectorDisorderBrownianSample n =>
    vectorBackwardMean s β t d u (vectorFiniteJointState s β t ht.le r ω)
  let J := X u-Y-I
  let B := fun ω : VectorDisorderBrownianSample n => ‖disorderVectorBrownianIncrement r v ω‖^2
  let c := (1-t)*β^2
  let L := nodeDerivativeBound n
  let K := nodeDerivativeLip n
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht.le) (sq_nonneg _)
  have hL : 0 ≤ L := by unfold L nodeDerivativeBound; positivity
  have hK : 0 ≤ K := by unfold K nodeDerivativeLip; positivity
  have hq : s.q i ≤ s.q u := s.q_mono' u hu i hi
  have hrv : r ≤ v := Real.toNNReal_mono hq
  have h0 : 0 ≤ h := sub_nonneg.mpr (show (r:ℝ) ≤ v from hrv)
  have h1 : h ≤ 1 := (sub_le_self _ r.coe_nonneg).trans
    ((Real.toNNReal_le_one.mpr (s.q_le_one hu)) : (v:ℝ) ≤ 1)
  have hp : vectorMeasureDisorderTilt (n := n) ν β t a = P :=
    vectorMeasureDisorderTilt_grid_eq_finite μ j β t a ht.le
  obtain ⟨hI,hI2,hIN,hI2N⟩ := nodeInnovation_L2 s ν β t a ht.le d hd u r v hrv
  rw [hp] at hI hI2 hIN hI2N
  have hIm : Measurable I := measurable_nodeInnovation s β t ht.le d hd u r v
  have hXpast (z : ℕ) : Measurable[vectorBrownianFiltration n (s.q z).toNNReal] (X z) :=
    adapted_nodeObservable s β t ht.le d z
  have hXp (z : ℕ) : MemLp (X z) 2 P :=
    MemLp.of_bound (((hXpast z).mono ((vectorBrownianFiltration n).le _) le_rfl).aestronglyMeasurable)
      1 (.of_forall (nodeObservable_bound s β t ht.le d hd z))
  have hY : Measurable[vectorBrownianFiltration n r] Y := by
    have hG := measurable_vectorBackwardMean s β t d u
    have hz := adapted_vectorFiniteJointState (n := n) s β t ht.le r
    exact hG.comp hz
  have hYp : MemLp Y 2 P := MemLp.of_bound
    ((hY.mono ((vectorBrownianFiltration n).le r) le_rfl).aestronglyMeasurable) 1
    (.of_forall fun ω => abs_vectorBackwardMean_le s β t d 1 hd u _)
  have hJp : MemLp J 2 P := ((hXp u).sub hYp).sub hI
  have hJb (ω : VectorDisorderBrownianSample n) : ‖J ω‖ ≤ L*c*Real.sqrt (n:ℝ)*h+K*c*B ω := by
    have hTaylor := finiteState_spatial_remainder s β t ht.le (vectorBackwardMean s β t d u)
      (fun p => (nodeObservable_spatial_jets s β t d 1 hd u p).1.differentiable (by norm_num))
      L.toNNReal K.toNNReal
      (fun p x => by
        rw [Real.coe_toNNReal _ hL]
        exact nodeDerivative_bound s β t d hd u (p,x))
      (fun p => by simpa only [K,nodeDerivativeLip,nodeDerivativeBound,mul_one] using
        (nodeObservable_spatial_jets s β t d 1 hd u p).2.2)
      r v hrv ω
    simp only [Real.coe_toNNReal _ hL,Real.coe_toNNReal _ hK] at hTaylor
    change ‖nodeObservable s β t ht.le d u ω-Y ω-nodeInnovation s β t ht.le d u r v ω‖ ≤ _
    rw [nodeInnovation_eq_fderiv]
    exact hTaylor
  obtain ⟨hB,hBN⟩ := increment_normSq_L2 (n:=n) ν β t a ht.le r v hrv
  rw [hp] at hB hBN
  let Q := fun _ : VectorDisorderBrownianSample n => L*c*Real.sqrt (n:ℝ)*h
  let R := (K*c) • B
  have hQ : MemLp Q 2 P := memLp_const _
  have hR : MemLp R 2 P := hB.const_mul _
  have hQn : lpNorm Q 2 P = L*c*Real.sqrt (n:ℝ)*h := by
    unfold Q
    rw [lpNorm_const' (by norm_num) (by norm_num)]
    simp [P,Real.norm_of_nonneg (show 0 ≤ L*c*Real.sqrt (n:ℝ)*h by positivity)]
  have hRn : lpNorm R 2 P = K*c*h*Real.sqrt (vectorGaussianNormMoment n 4) := by
    rw [show R = (K*c) • B by rfl,lpNorm_const_smul,coe_nnnorm,
      Real.norm_of_nonneg (mul_nonneg hK hc)]
    exact (congrArg (fun x : ℝ => K*c*x) hBN).trans (by
      change K*c*(h*Real.sqrt (vectorGaussianNormMoment n 4)) = _
      ring)
  have hJ : lpNorm J 2 P ≤ (nodeApproxError n β t/2)*h := by
    have hh := (lpNorm_mono_real (f := J) (hQ.add hR) hJb).trans
      (lpNorm_add_le (g := R) hQ (by norm_num))
    rw [hQn,hRn] at hh
    exact hh.trans_eq (by unfold nodeApproxError L K c; ring)
  have hXce := conditional_nodeObservable s β t a hβ ht d i u hi hu
  have hIce := conditional_nodeInnovation s ν β t a ht.le d hd u r v hrv
  rw [hp] at hIce
  have hE : lpNorm (X u-X i-I) 2 P ≤ nodeApproxError n β t*h := by
    have he := compensatedIncrement_bound ((vectorBrownianFiltration n).le r)
      (show (1:ENNReal) ≤ 2 by norm_num) (X i) (X u) Y I (hXp u) hYp hI
      hY.stronglyMeasurable hXce hIce
    exact he.trans ((mul_le_mul_of_nonneg_left hJ (by norm_num)).trans_eq (by ring))
  refine ⟨(hXp u).sub (hXp i),hI,hI2,hIN,hI2N,hE,?_⟩
  have hh := (lpNorm_le_lpNorm_add_lpNorm_sub' (f := X u-X i) hI (by norm_num)).trans
    (add_le_add hIN hE)
  refine hh.trans ?_
  have hx : h ≤ Real.sqrt h := (Real.le_sqrt h0 h0).mpr (by
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)])
  have hE0 := nodeApproxError_nonneg n β t ht.le
  unfold nodeDifferenceAmplitude
  nlinarith only [mul_le_mul_of_nonneg_left hx hE0]

end
end SKSharp.Energy
