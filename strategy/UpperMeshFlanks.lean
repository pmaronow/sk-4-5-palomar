module
public import UpperMeshGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerDensity LowerTruncation

theorem MeshGeometry.flanks {D : Trial} {v t R : ℝ}
    (G : MeshGeometry D v t) (ht : 0 < t) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (k : ℕ) (hR : meshScorePrice (432/t^14) (t^14) (1/t^4) (t^2) k ≤ R) :
    FlankControl D v (t^2) (t^2) (ENNReal.ofReal R) := by
  refine ⟨?_⟩
  intro d hd hd'
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hh : 0 < t^2 := by positivity
  obtain ⟨hm,hκ⟩ := G.tent ht hd hd'
  let π := windowProb (freeMeasure D) hh hm
  have hs : ∀ q ∈ (π : Measure Level).support, (q:ℝ) ∈ Icc d (d+t^2) :=
    fun _ hq => windowLaw_support _ hq
  have he : ∀ᵐ (q : Level) ∂(π : Measure Level), (q:ℝ) ∈ Icc d (d+t^2) :=
    (show ∀ᵐ q ∂(π : Measure Level), q ∈ (π : Measure Level).support from Measure.support_mem_ae).mono hs
  have hDom : (π : Measure Level) ≤ ENNReal.ofReal (1/t^4) • freeMeasure D :=
    windowLaw_le _ hκ
  have hMean := window_expected_mean D hρ π (by positivity) hDom he
  have hE : Real.sqrt (1/t^4*defect D) ≤ t^2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hh.le,(mul_le_mul_of_nonneg_left G.cost (by positivity)).trans_eq ?_⟩
    field_simp
  refine ⟨π,hs,⟨by linarith only [hMean.1,hE],by linarith only [hMean.2,hE]⟩,?_⟩
  obtain ⟨K,hK,hD⟩ := G.density
  have hπ : (π : Measure Level) ≤ ENNReal.ofReal (1/t^4*K) • levelLength := by
    rw [ENNReal.ofReal_mul (by positivity),← smul_smul]
    exact hDom.trans (smul_le_smul_left (ENNReal.ofReal (1/t^4)) hD)
  have hgap : ∀ᵐ q ∂(π : Measure Level), ∃ p : Level, p < q ∧
      (π : Measure Level).real (Ioc p q) ≤ t^14 ∧ 432/t^14 ≤ elapsedClock D p q := by
    filter_upwards [he] with q hq
    let p : Level := ⟨(q:ℝ)-t^19,⟨by linarith only [G.small,hd,hq.1,hh],
      (sub_le_self (q:ℝ) (by positivity)).trans q.prop.2⟩⟩
    have hlo : t^2 ≤ (q:ℝ) := hd.trans hq.1
    have hpq : (q:ℝ)-p = t^19 := sub_sub_cancel _ _
    refine ⟨p,show (p:ℝ)<q from sub_lt_self _ (by positivity),?_,G.elapsed ht hlo hpq.ge⟩
    have hq' := G.upper p q (hq.2.trans hd') hpq
    have hb := hDom (Ioc p q)
    rw [Measure.smul_apply,smul_eq_mul] at hb
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hb).trans ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    exact (mul_le_mul_of_nonneg_left hq' (by positivity : 0 ≤ 1/t^4)).trans_eq (by field_simp)
  intro q
  exact (mesh_score_tail hN hρ hh (by positivity) (by positivity) hm hκ hπ
    (by positivity) (by positivity) hgap k q).trans (ENNReal.ofReal_le_ofReal hR)

end
end SKSharp.Path
