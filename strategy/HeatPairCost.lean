module
public import HeatTrialExpansion
public import ShortThermalReplicaBridge

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape SKSharp.Thermal SpinGlass.Targets

namespace CompactRow

variable {n : ℕ} (Q : CompactRow n)

def pairCharge (q : ClockLevel) (u v : Configuration (n+1)) : ℝ :=
  (Q.alpha/2)*(overlap n (SKRow.restConfiguration u) (SKRow.restConfiguration v)-Q.center q)

theorem abs_pairCharge_le (q : ClockLevel) (u v : Configuration (n+1)) : |Q.pairCharge q u v| ≤ Q.scalarRate := by
  let s := overlap n (SKRow.restConfiguration u) (SKRow.restConfiguration v)
  have hs : -1 ≤ s ∧ s ≤ 1 := abs_le.mp (abs_overlap_le_one Q.n_pos _ _)
  have hq : 0 ≤ Q.fieldRate*(q:ℝ) ∧ Q.fieldRate*(q:ℝ) ≤ Q.fieldRate := by
    exact ⟨mul_nonneg Q.fieldRate_pos.le q.property.1,by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left q.property.2 Q.fieldRate_pos.le⟩
  have hφ : 0 ≤ Q.scalarRate*Q.clock q ∧ Q.scalarRate*Q.clock q ≤ Q.scalarRate := by
    exact ⟨mul_nonneg Q.scalarRate_pos.le (Q.levelClock q).property.1,by
      have h : Q.clock q ≤ 1 := (Q.levelClock q).property.2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h Q.scalarRate_pos.le⟩
  have ha : -Q.alpha ≤ Q.alpha*s ∧ Q.alpha*s ≤ Q.alpha := by
    exact ⟨by simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left hs.1 Q.alpha_pos.le,by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs.2 Q.alpha_pos.le⟩
  have hc : Q.alpha*Q.center q = Q.scalarRate*Q.clock q-Q.fieldRate*q := by
    unfold center
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ Q.alpha_pos.ne']
  have he : Q.pairCharge q u v =
      (Q.alpha*s+Q.fieldRate*q-Q.scalarRate*Q.clock q)/2 := by
    change Q.alpha/2*(s-Q.center q) = _
    linear_combination -hc/2
  rw [he,abs_le]
  constructor <;> linarith [Q.fieldRate_pos.le,Q.alpha_pos.le]

def pairCost (μ : Paper.ParisiMeasure) (m : ℕ) (q : ClockLevel) : ℝ :=
  ∫ z, |Q.pairCharge q z.1 z.2.1|^m
    ∂spinLaw Q.physicalModel μ Q.floor pairStarShape (q,((),((),())))

theorem pairCost_nonneg (μ : Paper.ParisiMeasure) (m : ℕ) (q : ClockLevel) :
    0 ≤ Q.pairCost μ m q :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

theorem pairCost_le (μ : Paper.ParisiMeasure) (m : ℕ) (q : ClockLevel) :
    Q.pairCost μ m q ≤ Q.scalarRate^m := by
  let _ := spinLaw_probability Q.physicalModel μ Q.floor pairStarShape (q,((),((),())))
  rw [← abs_of_nonneg (Q.pairCost_nonneg μ m q),← Real.norm_eq_abs]
  unfold pairCost
  refine (norm_integral_le_of_norm_le_const (C := Q.scalarRate^m) (.of_forall fun z => ?_)).trans_eq (by simp)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  exact pow_le_pow_left₀ (abs_nonneg _) (Q.abs_pairCharge_le q z.1 z.2.1) _

theorem pairCost_tendsto {K : Type*} {l : Filter K} [l.IsCountablyGenerated]
    {μ : K → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure} (hμ : Tendsto μ l (𝓝 ν))
    (m : ℕ) {q : K → ClockLevel} {p : ClockLevel} (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun k => Q.pairCost (μ k) m (q k)) l (𝓝 (Q.pairCost ν m p)) := by
  have h : clockTendsto l pairStarShape (fun k => (q k,((),((),())))) (p,((),((),()))) :=
    ⟨hq,trivial,trivial,trivial⟩
  have hord (x : ClockLevel) : clockOrdered 0 pairStarShape (x,((),((),()))) :=
    ⟨x.property.1,trivial,trivial,trivial⟩
  apply spinLaw_moment_tendsto Q.physicalModel hμ Q.floor pairStarShape h (fun k => hord (q k)) (hord p)
  intro z
  have hc := Q.center_continuous.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hq)
  exact ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hc)).abs).pow m

theorem pairCost_continuous (μ : Paper.ParisiMeasure) (m : ℕ) : Continuous (Q.pairCost μ m) := by
  rw [continuous_iff_continuousAt]
  intro q
  exact Q.pairCost_tendsto (tendsto_const_nhds (x := μ)) m (tendsto_id (x := 𝓝 q))

end CompactRow
end
end SKSharp.Heat
