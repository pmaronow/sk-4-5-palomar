module
public import HeatDerivative
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

open Set Filter
open scoped Topology Classical

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon Signed

theorem hasDerivWithinAt_closed_of_continuous {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt f (g x) (Icc a b) x := by
  have hclosure : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hcont (y : ℝ) (hy : y ∈ closure (Ioo a b)) : ContinuousWithinAt f (Ioo a b) y :=
    (hf y (hclosure ▸ hy)).mono Ioo_subset_Icc_self
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun y hy =>
    (hd y hy).differentiableAt.differentiableWithinAt
  have hlim : Tendsto (fun y => fderiv ℝ f y) (𝓝[Ioo a b] x)
      (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (g x))) := by
    let L := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
    have hlim₀ : Tendsto g (𝓝[Ioo a b] x) (𝓝 (g x)) := (hg x hx).mono Ioo_subset_Icc_self
    have hlim₁ := L.continuous.continuousAt.tendsto.comp hlim₀
    apply hlim₁.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioo a b) (a := x)] with y hy
    exact (hd y hy).hasFDerivAt.fderiv.symm
  rw [← hclosure,hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff (convex_Ioo a b) isOpen_Ioo hcont hlim

def affineVariance (v₀ v₁ t : ℝ) : ℝ := (1-t)*v₀+t*v₁

theorem affineVariance_continuous (v₀ v₁ : ℝ) : Continuous (affineVariance v₀ v₁) := by
  unfold affineVariance
  fun_prop

theorem affineVariance_pos {v₀ v₁ t : ℝ} (h₀ : 0 ≤ v₀) (h₁ : 0 ≤ v₁) (hne : v₀ ≠ v₁)
    (ht : t ∈ Ioo (0:ℝ) 1) : 0 < affineVariance v₀ v₁ t := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) h₀)
      (mul_pos ht.1 (h₀.trans_lt h))
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (h₁.trans_lt h))
      (mul_nonneg ht.1.le h₁)

theorem affineVariance_self (v t : ℝ) : affineVariance v v t = v := by unfold affineVariance; ring

theorem sqrt_affine_derivative {v₀ v₁ t : ℝ} (h₀ : 0 ≤ v₀) (h₁ : 0 ≤ v₁)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun q => Real.sqrt (affineVariance v₀ v₁ q)) ((v₁-v₀)/(2*Real.sqrt (affineVariance v₀ v₁ t))) t := by
  by_cases h : v₀ = v₁
  · subst v₁
    simp only [affineVariance_self,sub_self,zero_div]
    exact hasDerivAt_const _ _
  · have hd : HasDerivAt (affineVariance v₀ v₁) (v₁-v₀) t := by
      convert (((hasDerivAt_id t).const_sub 1).mul_const v₀).add ((hasDerivAt_id t).mul_const v₁) using 1
      · funext q
        simp only [affineVariance,Pi.add_apply,id_eq]
      · ring
    exact hd.sqrt (affineVariance_pos h₀ h₁ h ht).ne'

theorem sqrt_affine_derivative_continuous {v₀ v₁ : ℝ} (h₀ : 0 ≤ v₀) (h₁ : 0 ≤ v₁) :
    ContinuousOn (fun t => (v₁-v₀)/(2*Real.sqrt (affineVariance v₀ v₁ t))) (Ioo (0:ℝ) 1) := by
  by_cases h : v₀ = v₁
  · subst v₁
    simp only [sub_self,zero_div]
    exact continuousOn_const
  · apply continuousOn_const.div
      ((Real.continuous_sqrt.comp (affineVariance_continuous v₀ v₁)).const_mul 2).continuousOn
    exact fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (affineVariance_pos h₀ h₁ h ht)).ne'

theorem sqrt_affine_contraction {v₀ v₁ t : ℝ} (h₀ : 0 ≤ v₀) (h₁ : 0 ≤ v₁)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (v₁-v₀)/(2*Real.sqrt (affineVariance v₀ v₁ t))*Real.sqrt (affineVariance v₀ v₁ t) = (v₁-v₀)/2 := by
  by_cases h : v₀ = v₁
  · simp only [h,sub_self,zero_div,zero_mul]
  · field_simp [(Real.sqrt_pos.2 (affineVariance_pos h₀ h₁ h ht)).ne']

theorem sqrt_affine_bound (v₀ v₁ : ℝ) (h₀ : 0 ≤ v₀) (h₁ : 0 ≤ v₁) :
    ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, |Real.sqrt (affineVariance v₀ v₁ t)| ≤ B := by
  refine ⟨Real.sqrt (v₀+v₁),Real.sqrt_nonneg _,fun t ht => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hl : (1-t)*v₀ ≤ v₀ := mul_le_of_le_one_left h₀ (by linarith only [ht.1])
  exact add_le_add hl (mul_le_of_le_one_left h₁ ht.2)

namespace Clock

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I]

def affine (d : Cascade S I X) (left right : I → X) (hne : ∀ i, left i ≠ right i)
    (hfeature : ∀ i, d.feature (left i) = d.feature (right i))
    (v₀ v₁ : ℕ → I → ℝ) (h₀ : ∀ n i, 0 ≤ v₀ n i) (h₁ : ∀ n i, 0 ≤ v₁ n i) : Clock d where
  domain := Ioo 0 1
  isOpen := isOpen_Ioo
  left := left
  right := right
  distinct := hne
  feature_eq := hfeature
  amp n i t := Real.sqrt (affineVariance (v₀ n i) (v₁ n i) t)
  derivative n i t := (v₁ n i-v₀ n i)/(2*Real.sqrt (affineVariance (v₀ n i) (v₁ n i) t))
  rate n i := v₁ n i-v₀ n i
  hasDeriv := fun n i _ => sqrt_affine_derivative (h₀ n i) (h₁ n i)
  derivative_continuous := fun n i => sqrt_affine_derivative_continuous (h₀ n i) (h₁ n i)
  amp_bound := fun n i => by
    obtain ⟨B,hB,h⟩ := sqrt_affine_bound (v₀ n i) (v₁ n i) (h₀ n i) (h₁ n i)
    exact ⟨B,hB,fun t ht => h t (Ioo_subset_Icc_self ht)⟩
  variance_rate := fun n i _ => sqrt_affine_contraction (h₀ n i) (h₁ n i)

variable {d : Cascade S I X} (c : Clock d)

def closedSchedule (U : Set ℝ) (hc : ∀ n, ContinuousOn (c.edge n) U)
    (hb : ∀ n, ∃ A ≥ 0, ∀ t ∈ U, ‖c.edge n t‖ ≤ A) : Schedule S I where
  domain := U
  edge := c.edge
  edge_continuous := hc
  edge_bound := hb

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem closed_value_derivative [Nonempty S]
    {a b : ℝ} (hab : a < b) (hdom : Ioo a b ⊆ c.domain)
    (hc : ∀ n, ContinuousOn (c.edge n) (Icc a b))
    (hb : ∀ n, ∃ A ≥ 0, ∀ t ∈ Icc a b, ‖c.edge n t‖ ≤ A)
    (n : ℕ) (u : ℝ) (T : Tree X n) (hT : c.available n T)
    (hu : n=0 → u=1) (H : FiniteStateField S) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun t => (c.atTime t).value n u T H)
      (c.pairDerivative n u T (fun B => (c.atTime t).value n u B H)) (Icc a b) t := by
  let s := c.closedSchedule (Icc a b) hc hb
  have hmaps : MapsTo (fun t : ℝ => (t,H)) (Icc a b) (s.domain ×ˢ univ) :=
    fun t ht => ⟨ht,mem_univ H⟩
  have hsec : ContinuousOn (fun t : ℝ => (t,H)) (Icc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  let f := fun t => (c.atTime t).value n u T H
  let g := fun t => c.pairDerivative n u T (fun B => (c.atTime t).value n u B H)
  have hf : ContinuousOn f (Icc a b) := by
    change ContinuousOn (fun t => s.value d n u T (t,H)) (Icc a b)
    exact (s.value_continuous d n u T hu).comp hsec hmaps
  have hg : ContinuousOn g (Icc a b) := by
    change ContinuousOn (fun t => c.pairDerivative n u T (fun B => s.value d n u B (t,H))) (Icc a b)
    exact (s.sum_control d n u hu (c.pairDerivative_finite n u T)).1.comp hsec hmaps
  have hd : ∀ q ∈ Ioo a b, HasDerivAt f (g q) q :=
    fun q hq => c.value_derivative n u T hT hu H (hdom hq)
  exact hasDerivWithinAt_closed_of_continuous hab hf hg hd ht

theorem affine_closed_continuity (d : Cascade S I X) (left right : I → X) (hne : ∀ i, left i ≠ right i)
    (hfeature : ∀ i, d.feature (left i) = d.feature (right i))
    (v₀ v₁ : ℕ → I → ℝ) (h₀ : ∀ n i, 0 ≤ v₀ n i) (h₁ : ∀ n i, 0 ≤ v₁ n i) (n : ℕ) :
    ContinuousOn ((Clock.affine d left right hne hfeature v₀ v₁ h₀ h₁).edge n) (Icc 0 1) :=
  continuous_coordinateMap _ (fun i =>
    (Real.continuous_sqrt.comp (affineVariance_continuous (v₀ n i) (v₁ n i))).continuousOn)

theorem affine_closed_bound (d : Cascade S I X) (left right : I → X) (hne : ∀ i, left i ≠ right i)
    (hfeature : ∀ i, d.feature (left i) = d.feature (right i))
    (v₀ v₁ : ℕ → I → ℝ) (h₀ : ∀ n i, 0 ≤ v₀ n i) (h₁ : ∀ n i, 0 ≤ v₁ n i) (n : ℕ) :
    ∃ B ≥ 0, ∀ t ∈ Icc (0:ℝ) 1, ‖(Clock.affine d left right hne hfeature v₀ v₁ h₀ h₁).edge n t‖ ≤ B := by
  choose B hB hb using fun i => sqrt_affine_bound (v₀ n i) (v₁ n i) (h₀ n i) (h₁ n i)
  let L (i : I) : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S :=
    (EuclideanSpace.proj i).smulRight (d.feature (left i))
  refine ⟨∑ i, B i*‖L i‖,Finset.sum_nonneg (fun i _ => mul_nonneg (hB i) (norm_nonneg _)),fun t ht => ?_⟩
  change ‖∑ i, Real.sqrt (affineVariance (v₀ n i) (v₁ n i) t) • L i‖ ≤ _
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb i t ht) (norm_nonneg _))

end Clock
end
end SKSharp.Heat
