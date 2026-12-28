module
public import KScalarMovingForkSetup

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped Classical BigOperators NNReal Topology

namespace SKSharp.Scalar
noncomputable section

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
theorem indexedPayoffMean_increment_bound (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a u v c : Paper.Overlap), a ≤ u → u ≤ v → v ≤ c → ∀ x,
      let δ := (v:ℝ)-u
      |indexedPayoffMean β μ a c F x v-indexedPayoffMean β μ a c F x u-
        δ*indexedPayoffVelocity β μ a u v c j x| ≤ K*δ*Real.sqrt δ := by
  obtain ⟨B,hB⟩ := indexedContinuation_uniform β hβ μ j
  obtain ⟨K,hK₀,hK⟩ := indexedContinuationDefect_approx β hβ n B
  obtain ⟨C,_,hC⟩ := indexedPayoffDensity_bounded β hβ μ j
  refine ⟨K,hK₀,?_⟩
  intro a u v c hau huv hvc x
  let δ := (v:ℝ)-u
  let G (i : Fin n) := compactTransition β μ v c (F i)
  let J (i : Fin n) := (j i).continuation β hβ μ v c
  let V := indexedContinuationDefect β μ u v G
  let W := indexedPayoffDensity β μ v c j
  let Jp := (indexedPayoffJet G J).continuation β hβ μ u v
  let Kp := indexedPayoffJet (fun i => compactTransition β μ u v (G i)) (fun i => (J i).continuation β hβ μ u v)
  have hV : Measurable V := (Jp.continuous.sub Kp.continuous).measurable
  have hVb (y : ℝ) : ‖V y‖ ≤ (Jp.bound:ℝ)+Kp.bound :=
    (norm_sub_le _ _).trans (add_le_add (Jp.bounded y) (Kp.bounded y))
  have hW : Measurable W :=
    ((continuous_indexedPayoffDensity β hβ μ c j).comp (continuous_const.prodMk continuous_id)).measurable
  have hWb (y : ℝ) : ‖δ*W y‖ ≤ ‖δ‖*C := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC v c y) (norm_nonneg _)
  have hPoint (y : ℝ) : ‖V y-δ*W y‖ ≤ K*δ*Real.sqrt δ := by
    have h := hK μ u v huv G J (hB v c) y
    rw [Real.norm_eq_abs]
    change |V y-δ*(β^2/2*retainedCrossing (fun i => G i y)
      (fun i => (J i).first y) (fun i => (J i).first y))| ≤ _
    rw [show δ*(β^2/2*retainedCrossing (fun i => G i y) (fun i => (J i).first y) (fun i => (J i).first y)) =
      β^2*δ/2*retainedCrossing (fun i => G i y) (fun i => (J i).first y) (fun i => (J i).first y) by ring]
    exact h
  change |indexedPayoffMean β μ a c F x v-indexedPayoffMean β μ a c F x u-
    δ*indexedPayoffVelocity β μ a u v c j x| ≤ _
  rw [indexedPayoffMean_increment β hβ μ a u v c hau huv hvc j, indexedPayoffVelocity,
    ←compactTransition_mulConst,
    ←compactTransition_sub β μ a u hV (hW.const_mul δ) hVb hWb,←Real.norm_eq_abs]
  exact compactTransition_bound β μ a u hPoint x

set_option maxHeartbeats 1250000 in

theorem hasDerivAt_indexedPayoffMean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a c : Paper.Overlap) {F : Fin n → ℝ → ℝ} (j : ∀ i, BoundedPayoffJet (F i))
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (a:ℝ) (c:ℝ)) :
    HasDerivAt (indexedPayoffMean β μ a c F x)
      (indexedPayoffVelocity β μ a (kernelLevel t) (kernelLevel t) c j x) t := by
  let u (s : ℝ) := max a (min (kernelLevel s) (kernelLevel t))
  let v (s : ℝ) := max a (max (kernelLevel s) (kernelLevel t))
  let B (s : ℝ) := indexedPayoffVelocity β μ a (u s) (v s) c j x
  have hu : Continuous u := continuous_const.max (continuous_projIcc.min continuous_const)
  have hv : Continuous v := continuous_const.max (continuous_projIcc.max continuous_const)
  have hB : Continuous B := continuous_indexedPayoffVelocity β hβ μ a c j x u v hu hv
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1.le,ht.2.le.trans c.property.2⟩
  have hπt : kernelLevel t = ⟨t,ht'⟩ := projIcc_of_mem zero_le_one ht'
  have haπ : a ≤ kernelLevel t := by rw [hπt]; exact ht.1.le
  have htu : u t = kernelLevel t := by simp only [u,min_self,max_eq_right haπ]
  have htv : v t = kernelLevel t := by simp only [v,max_self,max_eq_right haπ]
  have hBt : B t = indexedPayoffVelocity β μ a (kernelLevel t) (kernelLevel t) c j x := by
    simp only [B,htu,htv]
  rw [←hBt]
  obtain ⟨K,_,hK⟩ := indexedPayoffMean_increment_bound β hβ μ j
  apply hasDerivAt_of_min_max_increment_approx (K := K) hB.continuousAt
  have hnear : Ioo (a:ℝ) (c:ℝ) ∈ 𝓝[≠] t := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  filter_upwards [hnear] with s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨a.property.1.trans hs.1.le,hs.2.le.trans c.property.2⟩
  have hπs : kernelLevel s = ⟨s,hs'⟩ := projIcc_of_mem zero_le_one hs'
  have hu' : (u s:ℝ) = min s t := by
    simp only [u,hπs,hπt,max_eq_right (show a ≤ min (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from le_min hs.1.le ht.1.le)]
    rfl
  have hv' : (v s:ℝ) = max s t := by
    simp only [v,hπs,hπt,max_eq_right (show a ≤ max (⟨s,hs'⟩:Paper.Overlap) ⟨t,ht'⟩ from hs.1.le.trans (le_max_left s t))]
    rfl
  have huv : u s ≤ v s := max_le_max_left a ((min_le_left _ _).trans (le_max_left _ _))
  have hvc : v s ≤ c := by change (v s:ℝ) ≤ c; rw [hv']; exact max_le hs.2.le ht.2.le
  rw [←hu',←hv']
  exact hK a (u s) (v s) c (le_max_left _ _) huv hvc x

end
end SKSharp.Scalar
