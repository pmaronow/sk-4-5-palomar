module
public import KScalarPayoffTransport
public import KTransitionCovarianceC1

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def payoffProductMean (β : ℝ) (μ : Paper.ParisiMeasure) (F G : ℝ → ℝ)
    (a c d : Paper.Overlap) (x t : ℝ) : ℝ :=
  let b := max a (kernelLevel t)
  compactTransition β μ a b (compactTransition β μ b c F * compactTransition β μ b d G) x

theorem payoffProductMean_eval (β : ℝ) (μ : Paper.ParisiMeasure) (F G : ℝ → ℝ)
    (a c d b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) :
    payoffProductMean β μ F G a c d x b =
      compactTransition β μ a b (compactTransition β μ b c F * compactTransition β μ b d G) x := by
  simp only [payoffProductMean,kernelLevel,projIcc_of_mem zero_le_one b.property,max_eq_right hab]

theorem continuous_payoffProductMean (β : ℝ) (μ : Paper.ParisiMeasure) {F G : ℝ → ℝ}
    (j : BoundedPayoffJet F) (k : BoundedPayoffJet G) (a c d : Paper.Overlap) (x : ℝ) :
    Continuous (payoffProductMean β μ F G a c d x) := by
  let b (t : ℝ) := max a (kernelLevel t)
  have hb : Continuous b := continuous_const.max continuous_projIcc
  have h (q : Paper.Overlap) {f : ℝ → ℝ} (l : BoundedPayoffJet f) :
      Continuous (fun z : ℝ×ℝ => compactTransition β μ (b z.1) q f z.2) :=
    continuous_compactTransition_family β (fun _ => μ) continuous_const (fun z : ℝ×ℝ => b z.1)
      (fun _ => q) (hb.comp continuous_fst) continuous_const Prod.snd continuous_snd
      (fun _ => f) (l.continuous.comp continuous_snd) (fun _ => l.bounded)
  unfold payoffProductMean
  exact continuous_compactTransition_family β (fun _ => μ) continuous_const (fun _ => a) b continuous_const hb
    (fun _ => x) continuous_const (fun t => compactTransition β μ (b t) c F * compactTransition β μ (b t) d G)
    ((h c j).mul (h d k)) (B := j.bound*k.bound)
    (fun t y => by
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul (compactTransition_bound β μ (b t) c j.bounded y)
        (compactTransition_bound β μ (b t) d k.bounded y) (norm_nonneg _) j.bound.coe_nonneg)

private theorem payoffProductMean_sub (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) {F G : ℝ → ℝ}
    (j : BoundedPayoffJet F) (k : BoundedPayoffJet G) (a u v c d : Paper.Overlap)
    (hau : a ≤ u) (huv : u ≤ v) (hvc : v ≤ c) (hvd : v ≤ d) (x : ℝ) :
    payoffProductMean β μ F G a c d x v-payoffProductMean β μ F G a c d x u =
      compactTransition β μ a u (fun y =>
        compactTransition β μ u v (compactTransition β μ v c F * compactTransition β μ v d G) y -
          compactTransition β μ u v (compactTransition β μ v c F) y *
            compactTransition β μ u v (compactTransition β μ v d G) y) x := by
  let jv := j.continuation β hβ μ v c
  let kv := k.continuation β hβ μ v d
  let jv' := jv.continuation β hβ μ u v
  let kv' := kv.continuation β hβ μ u v
  rw [payoffProductMean_eval β μ F G a c d v (hau.trans huv),payoffProductMean_eval β μ F G a c d u hau,
    compactTransition_semigroup β hβ μ a u v hau huv (jv.mul kv).continuous.measurable (jv.mul kv).bounded]
  have h₁ := funext (compactTransition_semigroup β hβ μ u v c huv hvc j.continuous.measurable j.bounded)
  have h₂ := funext (compactTransition_semigroup β hβ μ u v d huv hvd k.continuous.measurable k.bounded)
  rw [h₁,h₂]
  symm
  simpa only [Pi.mul_apply] using compactTransition_sub β μ a u
    ((jv.mul kv).continuation β hβ μ u v).continuous.measurable (jv'.mul kv').continuous.measurable
    ((jv.mul kv).continuation β hβ μ u v).bounded (jv'.mul kv').bounded x

private theorem payoffProductMean_increment_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F G : ℝ → ℝ} (j : BoundedPayoffJet F) (k : BoundedPayoffJet G) :
    ∃ K : ℝ, ∀ (a u v c d : Paper.Overlap) (_hau : a ≤ u) (_huv : u ≤ v) (_hvc : v ≤ c) (_hvd : v ≤ d) (x : ℝ),
      let δ := (v:ℝ)-u
      |payoffProductMean β μ F G a c d x v-payoffProductMean β μ F G a c d x u -
        δ*compactTransition β μ a u (fun y => β^2*payoffDerivative β μ j v c y*payoffDerivative β μ k v d y) x|
        ≤ K*δ*Real.sqrt δ := by
  let E := Real.exp (β^2)
  let C := β^2*uniformSpatialConstant β 2*E^2
  let B := max j.firstBound k.firstBound*E.toNNReal
  let L := max j.secondBound k.secondBound*(E.toNNReal)^2+max j.firstBound k.firstBound*C.toNNReal
  obtain ⟨K,_,hK⟩ := transition_covariance_C1_quadratic β hβ B L
  refine ⟨K,?_⟩
  intro a u v c d hau huv hvc hvd x
  let jv := j.continuation β hβ μ v c
  let kv := k.continuation β hβ μ v d
  let jv' := jv.continuation β hβ μ u v
  let kv' := kv.continuation β hβ μ u v
  have jB : jv.firstBound ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
  have kB : kv.firstBound ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  have jL : jv.secondBound ≤ L :=
    add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le) (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
  have kL : kv.secondBound ≤ L :=
    add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le) (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
  let δ := (v:ℝ)-u
  let Fj := compactTransition β μ v c F
  let Gk := compactTransition β μ v d G
  let C₁ (y : ℝ) := compactTransition β μ u v (Fj*Gk) y-compactTransition β μ u v Fj y*compactTransition β μ u v Gk y
  let D₁ (y : ℝ) := β^2*payoffDerivative β μ j v c y*payoffDerivative β μ k v d y
  have hC₁ : Measurable C₁ :=
    (((jv.mul kv).continuation β hβ μ u v).continuous.sub (jv'.mul kv').continuous).measurable
  have jD : payoffDerivative β μ j v c = jv.first := by
    change transitionFieldDerivative β μ v c j.first = transitionFieldDerivative β μ v (max v c) j.first
    rw [max_eq_right hvc]
  have kD : payoffDerivative β μ k v d = kv.first := by
    change transitionFieldDerivative β μ v d k.first = transitionFieldDerivative β μ v (max v d) k.first
    rw [max_eq_right hvd]
  have hD₁ : Measurable D₁ :=
    (((jv.firstContinuous.const_mul (β^2)).mul kv.firstContinuous).congr
      (fun y => by simp only [D₁,jD,kD,Pi.mul_apply])).measurable
  have hDb (y : ℝ) : ‖D₁ y‖ ≤ β^2*(B:ℝ)^2 := by
    have hjb := (jv.firstBounded y).trans (NNReal.coe_le_coe.mpr jB)
    have hkb := (kv.firstBounded y).trans (NNReal.coe_le_coe.mpr kB)
    simp only [D₁,jD,kD,norm_mul,Real.norm_of_nonneg (sq_nonneg β)]
    rw [mul_assoc,pow_two (B:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hjb hkb (norm_nonneg _) B.coe_nonneg) (sq_nonneg _)
  have hCb (y : ℝ) : ‖C₁ y‖ ≤ (j.bound:ℝ)*k.bound+(j.bound:ℝ)*k.bound := by
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add (((jv.mul kv).continuation β hβ μ u v).bounded y) ((jv'.mul kv').bounded y)
  have hE (y : ℝ) : ‖C₁ y-δ*D₁ y‖ ≤ K*δ*Real.sqrt δ := by
    have h := hK μ u v huv Fj jv.first Gk kv.first jv.hasFirst kv.hasFirst
      (jv.firstLipschitz.weaken jL) (kv.firstLipschitz.weaken kL)
      (fun y => (jv.firstBounded y).trans (NNReal.coe_le_coe.mpr jB))
      (fun y => (kv.firstBounded y).trans (NNReal.coe_le_coe.mpr kB))
      _ _ jv.bounded kv.bounded y
    simp only [Real.norm_eq_abs,C₁,D₁,jD,kD,compactTransition_of_le β μ huv,δ]
    convert h using 2
    ring
  have hE' : |compactTransition β μ a u (fun y => C₁ y-δ*D₁ y) x| ≤ K*δ*Real.sqrt δ := by
    rw [←Real.norm_eq_abs]
    exact compactTransition_bound β μ a u hE x
  rw [compactTransition_sub β μ a u hC₁ (hD₁.const_mul _) hCb
    (B := ‖δ‖*(β^2*(B:ℝ)^2)) (fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hDb y) (norm_nonneg _)),compactTransition_mulConst] at hE'
  rw [payoffProductMean_sub β hβ μ j k a u v c d hau huv hvc hvd]
  exact hE'

theorem hasDerivAt_payoffProductMean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F G : ℝ → ℝ} (j : BoundedPayoffJet F) (k : BoundedPayoffJet G) (a c d : Paper.Overlap)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (a:ℝ) (min (c:ℝ) d)) :
    HasDerivAt (payoffProductMean β μ F G a c d x)
      (compactTransition β μ a (kernelLevel t) (fun y =>
        β^2*payoffDerivative β μ j (kernelLevel t) c y*payoffDerivative β μ k (kernelLevel t) d y) x) t := by
  let u (s : ℝ) := max a (min (kernelLevel s) (kernelLevel t))
  let v (s : ℝ) := max a (max (kernelLevel s) (kernelLevel t))
  let D (s y : ℝ) := β^2*payoffDerivative β μ j (v s) c y*payoffDerivative β μ k (v s) d y
  let B (s : ℝ) := compactTransition β μ a (u s) (D s) x
  have hu : Continuous u := continuous_const.max (continuous_projIcc.min continuous_const)
  have hv : Continuous v := continuous_const.max (continuous_projIcc.max continuous_const)
  have hD : Continuous (Function.uncurry D) := by
    have h (q : Paper.Overlap) : Continuous (fun z : ℝ×ℝ => (v z.1,q,z.2)) :=
      (hv.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    exact (((continuous_payoffDerivative β hβ μ j).comp (h c)).const_mul (β^2)).mul
      ((continuous_payoffDerivative β hβ μ k).comp (h d))
  have hDb (s y : ℝ) : ‖D s y‖ ≤ β^2*payoffDerivativeBound β j*payoffDerivativeBound β k := by
    simp only [D,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (payoffDerivative_bound β μ j (v s) c y) (sq_nonneg _))
      (payoffDerivative_bound β μ k (v s) d y) (norm_nonneg _)
      (mul_nonneg (sq_nonneg _) (payoffDerivativeBound_nonneg β j))
  have hB : Continuous B := continuous_compactTransition_family β (fun _ => μ) continuous_const
    (fun _ => a) u continuous_const hu (fun _ => x) continuous_const D hD hDb
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1.le,ht.2.le.trans ((min_le_left _ _).trans c.property.2)⟩
  have hπt : kernelLevel t = ⟨t,ht'⟩ := projIcc_of_mem zero_le_one ht'
  have haπ : a ≤ kernelLevel t := by rw [hπt]; exact ht.1.le
  have htu : u t = kernelLevel t := by simp only [u,min_self,max_eq_right haπ]
  have htv : v t = kernelLevel t := by simp only [v,max_self,max_eq_right haπ]
  change HasDerivAt _ (compactTransition β μ a (kernelLevel t) _ x) t
  have hBt : B t = compactTransition β μ a (kernelLevel t) (fun y =>
        β^2*payoffDerivative β μ j (kernelLevel t) c y*payoffDerivative β μ k (kernelLevel t) d y) x := by
    simp only [B,D,htu,htv]
  rw [←hBt]
  obtain ⟨K,hK⟩ := payoffProductMean_increment_bound β hβ μ j k
  apply hasDerivAt_of_min_max_increment_approx (K := K) hB.continuousAt
  have hnear : Ioo (a:ℝ) (min (c:ℝ) d) ∈ 𝓝[≠] t := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hnear] with s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans hs.1.le,hs.2.le.trans ((min_le_left _ _).trans c.property.2)⟩
  have hπs : kernelLevel s = ⟨s,hs'⟩ := projIcc_of_mem zero_le_one hs'
  have hu' : (u s:ℝ) = min s t := by
    simp only [u,hπs,hπt,max_eq_right (show a ≤ min (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from le_min hs.1.le ht.1.le)]
    rfl
  have hv' : (v s:ℝ) = max s t := by
    simp only [v,hπs,hπt,max_eq_right (show a ≤ max (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from hs.1.le.trans (le_max_left s t))]
    rfl
  have huv : u s ≤ v s := max_le_max_left a ((min_le_left _ _).trans (le_max_left _ _))
  have hvcd : (v s:ℝ) ≤ min (c:ℝ) d := by rw [hv']; exact max_le hs.2.le ht.2.le
  rw [←hu',←hv']
  exact hK a (u s) (v s) c d (le_max_left _ _) huv (hvcd.trans (min_le_left _ _))
    (hvcd.trans (min_le_right _ _)) x

end
end SKSharp.Scalar
