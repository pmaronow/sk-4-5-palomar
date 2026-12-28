module
public import LowerWindowLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.LowerDensity
noncomputable section

set_option maxHeartbeats 1200000

theorem windowLaw_le (μ : Measure Level) {a h K : ℝ}
    (hK : ∀ q, tentWeight μ a h q ≤ K) :
    windowLaw μ a h ≤ ENNReal.ofReal K • μ := by
  rw [windowLaw,← withDensity_const]
  exact withDensity_mono (.of_forall fun q => ENNReal.ofReal_le_ofReal (hK q))

theorem signed_windows {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧
    ∀ {n : ℕ} {l : Fin n → ℝ} {D : Trial} {B M L δ R : ℝ},
      Design D J l B M L δ R → ∀ v : Fin n → Bool,
      Formula D.profile (J.spreadCDF D.s R) l L δ v →
      (∀ x ∈ Icc (0:ℝ) 1, (k/2)*x ≤ cdf D x) ∧
      ∀ {a h : ℝ} (_ : 0 < a) (_hh : 0 < h) (_ : D.s/k ≤ a) (_ : a+h ≤ J.q-R),
        ∃ _hm : 0 < tentMass (freeMeasure D) a h,
          let π := windowLaw (freeMeasure D) a h
          IsProbabilityMeasure π ∧
          (∀ᵐ (q : Level) ∂π, (q:ℝ) ∈ Icc a (a+h)) ∧
          (π.map (Subtype.val : Level → ℝ)) ≤
            ENNReal.ofReal ((8*K/k)/h) • volume.restrict (Ioc a (a+h)) ∧
          π ≤ ENNReal.ofReal ((8/k)/h) • freeMeasure D ∧
          ∀ q, tentWeight (freeMeasure D) a h q ≤ (8/k)/h := by
  obtain ⟨k,K,hk,hK,he⟩ := signed_bounds hβ J
  refine ⟨k,K,hk,hK,fun {n l D B M L δ R} d v hv => ⟨(he d v hv).1,?_⟩⟩
  intro a h ha hh hlo hhi
  have hf : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hsub : Icc a (a+h) ⊆ Icc (D.s/k) (J.q-R) := Icc_subset_Icc hlo hhi
  have hsub' : Icc a (a+h) ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc ha.le (hhi.trans ((sub_le_self _ d.spread.le).trans J.top.2.le))
  have hc : ContinuousOn (cdf D) (Icc a (a+h)) :=
    ((J.spreadCont d.hot D.s R).add (tapsCont l L δ v)).continuousOn.congr
      (fun x hx => hv x (hsub' hx))
  obtain ⟨hL,hU⟩ := freeReal_sandwich D ha (le_add_of_nonneg_right hh.le)
    (div_nonneg hk.le (by norm_num : (0:ℝ) ≤ 2)) hK.le hc
    (fun x hx y hy hxy => (he d v hv).2 x (hsub hx) y (hsub hy) hxy)
  have hmass := tentMass_lower (freeMeasure D) (half_pos hk) hh hL
  have hm : 0 < tentMass (freeMeasure D) a h := (by positivity : 0 < (k/2)*h^2/8).trans_le hmass
  let π := windowLaw (freeMeasure D) a h
  have hπ : IsProbabilityMeasure π := windowLaw_probability _ hh hm
  have heq : 4/((k/2)*h) = (8/k)/h := by field_simp; norm_num
  have hκ (q : Level) : tentWeight (freeMeasure D) a h q ≤ (8/k)/h :=
    (tentWeight_bounds (freeMeasure D) (half_pos hk) hh hmass q).2.trans_eq heq
  have hs : ∀ᵐ q ∂π, q ∈ π.support := Measure.support_mem_ae
  refine ⟨hm,hπ,hs.mono (fun _ hq => windowLaw_support _ hq),?_,
    windowLaw_le _ hκ,hκ⟩
  have hb := windowLaw_map_le (freeMeasure D) hh (half_pos hk) hmass hU
  rw [heq,← ENNReal.ofReal_mul (by positivity : 0 ≤ (8/k)/h)] at hb
  exact hb.trans_eq (by rw [div_mul_eq_mul_div,div_mul_eq_mul_div])

end
end SKSharp.LowerDensity
