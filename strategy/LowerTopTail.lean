module
public import HighOverlap
public import Maximum

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup Filter Set SKUpper
open scoped Classical

namespace SKSharp.TwoCopy
noncomputable section

variable {D : Trial} {u v : ℝ}

theorem selfOverlap_positivePart_le (hρ : 0 < D.ρ) (q : Level) (hu : 0 ≤ u) :
    (∫ z, max (selfOverlap D q z-u) 0 ∂physicalLaw D) ≤
      (vectorConditionalReplicaLaw (n := D.N) D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) q).real {z | u ≤ overlap D.N z.2.1 z.2.2} := by
  let n := D.N
  let μ := D.profile.val
  let β := D.β
  let t := oldTime D
  let a := D.s
  have ht : t < 1 := by unfold t oldTime; linarith
  let J := vectorMeasureSpinPathLaw (n := n) μ β t a ht.le
  let K := vectorConditionalTerminalSpinKernel (n := n) μ β t a ht.le q
  let P := vectorMeasureDisorderTilt (n := n) μ β t a
  let F (p : Configuration n × Configuration n) : ℝ := if u ≤ overlap n p.1 p.2 then 1 else 0
  let G (z : VectorMarkedSample n) := splitMass μ β t a ht.le q u z.1
  let : IsProbabilityMeasure J := vectorMeasureSpinPathLaw_probability μ β t a ht.le
  have hG : Integrable G J :=
    (measurePreserving_vectorMeasureSpinPathLaw_fst μ β t a ht.le).integrable_comp_of_integrable
      (splitMass_integrable n μ β t a ht.le q u)
  have hpush : (∫ z, G z ∂J) = ∫ z, splitMass μ β t a ht.le q u z ∂P := by
    have hm := (measurePreserving_vectorMeasureSpinPathLaw_fst
      (n := n) μ β t a ht.le).map_eq
    have hf := (splitMass_integrable n μ β t a ht.le q u).aestronglyMeasurable
    change J.map Prod.fst = P at hm
    change AEStronglyMeasurable _ P at hf
    rw [← hm] at hf ⊢
    exact (integral_map measurable_fst.aemeasurable hf).symm
  have hmean : ∀ᵐ z ∂J, (∫ p, overlap n p.1 p.2 ∂(K z).prod (K z)) = selfOverlap D q z := by
    have hf : ∀ᵐ z ∂J, ∀ i : Fin n,
        (∫ σ, Paper.spinSign (σ i) ∂K z) = vectorMeasureSpinMean μ β t ht.le q z.1 i :=
      ae_all_iff.mpr fun i => vectorConditionalTerminalSpinKernel_first_moment μ β t a
        D.positiveBeta.ne' ht q i
    filter_upwards [hf] with z hz
    rw [integral_overlap_spin_product]
    simp_rw [hz]
    unfold selfOverlap vectorSelfOverlap
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [pow_two]
    ring
  have hsplit : ∀ᵐ z ∂J, (∫ p, F p ∂(K z).prod (K z)) = G z := by
    have hK : ∀ᵐ z ∂J, ∀ σ, (K z).real {σ} = posterior μ β t a ht.le q σ z.1 :=
      ae_all_iff.mpr (fun σ => conditionalKernel_mass μ β t a ht.le q σ)
    filter_upwards [hK] with z hz
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    unfold G splitMass
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod, smul_eq_mul, hz, hz]
    unfold F
    change _ = if u ≤ overlap n σ τ then _ else _
    split <;> simp_all
  have hI : Integrable (fun z => max (selfOverlap D q z-u) 0) J := by
    have hm : Measurable (selfOverlap D q) :=
      QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
    apply (integrable_const (1:ℝ)).mono'
      (((hm.sub measurable_const).max measurable_const).aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hu |>.trans
      (QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize
        D.profile.val D.β (oldTime D) (oldTimeBound D) q z).2) (by norm_num)
  have hle : (∫ z, max (selfOverlap D q z-u) 0 ∂J) ≤ ∫ z, G z ∂J := by
    apply integral_mono_ae hI hG
    filter_upwards [hmean, hsplit] with z hz hGz
    have h : (∫ p, overlap n p.1 p.2 ∂(K z).prod (K z)) ≤
        ∫ p, u + F p ∂(K z).prod (K z) := by
      apply integral_mono Integrable.of_finite Integrable.of_finite
      intro p
      change overlap n p.1 p.2 ≤ u + (if u ≤ overlap n p.1 p.2 then (1:ℝ) else 0)
      split
      · linarith only [hu,(le_abs_self _).trans (abs_vectorOverlap_le_one D.positiveSize p.1 p.2)]
      · rename_i hp
        linarith only [lt_of_not_ge hp]
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, hGz, hz] at h
    exact max_le (by linarith only [h]) (by
      rw [← hGz]
      exact integral_nonneg fun p => ite_nonneg (by norm_num) le_rfl)
  rw [hpush, ← replicaTail_eq] at hle
  exact hle

theorem selfOverlap_tail_le (hρ : 0 < D.ρ) (q : Level) (hu : 0 ≤ u) (hv : 0 < v) :
    (physicalLaw D).real {z | u+v ≤ selfOverlap D q z} ≤
      (vectorConditionalReplicaLaw (n := D.N) D.profile.val D.β (oldTime D) D.s
        (oldTimeBound D) q).real {z | u ≤ overlap D.N z.2.1 z.2.2}/v := by
  let S : Set (Sample D) := {z | u+v ≤ selfOverlap D q z}
  let F (z : Sample D) := max (selfOverlap D q z-u) 0
  let : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  have hm : Measurable (selfOverlap D q) := QuantitativeFollowup.measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hS : MeasurableSet S := measurableSet_le measurable_const hm
  have hF : Integrable F (physicalLaw D) := by
    apply (integrable_const (1:ℝ)).mono'
      (((hm.sub measurable_const).max measurable_const).aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ hu |>.trans
      (QuantitativeFollowup.vectorSelfOverlap_bounds D.positiveSize
        D.profile.val D.β (oldTime D) (oldTimeBound D) q z).2) (by norm_num)
  apply (le_div_iff₀ hv).mpr
  have h := integral_mono ((integrable_const v).indicator hS) hF (fun z => by
    by_cases h : z ∈ S
    · rw [indicator_of_mem h]
      exact (show v ≤ selfOverlap D q z-u by change u+v ≤ _ at h; linarith).trans
        (le_max_left _ _)
    · rw [indicator_of_notMem h]
      exact le_max_right _ _)
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at h
  exact h.trans (selfOverlap_positivePart_le hρ q hu)

theorem trial_selfOverlap_tail {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ b : ℝ, 1 ≤ b → ∀ D : Trial, D.N = n → D.β = β →
        D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β → ∀ q : Level,
          (physicalLaw D).real {z | J.q+C*Real.sqrt (radius n) ≤ selfOverlap D q z} ≤
            radius n^d := by
  obtain ⟨K,hK,h⟩ := highOverlap hβ J
  refine ⟨K+1,by positivity,fun d => ?_⟩
  filter_upwards [h (d+1), eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro b hb D hN hB hρ hs q
  subst n
  subst β
  have hr := radius_pos hn'
  have hsv := Real.sqrt_pos.mpr hr
  have hr' : radius D.N ≤ Real.sqrt (radius D.N) :=
    Real.le_sqrt_of_sq_le (pow_le_of_le_one hr.le (radius_le hn') (by norm_num))
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hu : 0 ≤ J.q+K*Real.sqrt (radius D.N) := add_nonneg J.top.1.le (by positivity)
  have hcut := hn b hb D.profile.val q
  dsimp only at hcut
  have he : 1-radius D.N^2 = oldTime D := by unfold oldTime; rw [hρ]
  rw [← hs] at hcut
  have hsub : (vectorConditionalReplicaLaw (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q).real {z | J.q+K*Real.sqrt (radius D.N) ≤
      overlap D.N z.2.1 z.2.2} ≤ radius D.N^(d+1) := by
    convert hcut using 3
    exact he.symm
  have hsum : J.q+(K+1)*Real.sqrt (radius D.N) =
      J.q+K*Real.sqrt (radius D.N)+Real.sqrt (radius D.N) := by ring
  rw [hsum]
  calc
    _ ≤ _ := selfOverlap_tail_le hρ' q hu hsv
    _ ≤ radius D.N^(d+1)/Real.sqrt (radius D.N) := div_le_div_of_nonneg_right hsub hsv.le
    _ ≤ _ := by
      rw [div_le_iff₀ hsv, pow_succ]
      exact mul_le_mul_of_nonneg_left hr' (by positivity)

end
end SKSharp.TwoCopy
