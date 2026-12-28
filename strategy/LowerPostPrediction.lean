module
public import LowerReplicaAssembly
public import LowerLagDirections
public import LowerTailMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal InnerProductSpace

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1200000

theorem projected_residual_tail {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level}
    (hab : a < b) {V : Point D → Field D.N} (hV : Measurable[past D a] V)
    (hVb : ∀ ω, ‖V ω‖ ≤ 1) {H : ℝ} (hH : 0 < H) (k : ℕ) :
    (law D) {ω | H < |⟪V ω,residual D b ω⟫_ℝ|} ≤ ENNReal.ofReal
      (10*k.factorial*(432/elapsedClock D a b)^k/(H^2)^k) := by
  let P := law D
  let X (ω : Point D) := ⟪V ω,residual D b ω⟫_ℝ
  have hP : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure P := by unfold P law; infer_instance
  have hX : Measurable X := (hV.mono (pastLe hN hρ a) le_rfl).inner (residualMeas hN hρ b)
  have hXB (ω : Point D) : |X ω| ≤ 2 := by
    change |⟪V ω,residual D b ω⟫_ℝ| ≤ _
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hVb ω) (residualNorm D b ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hI : Integrable (fun ω => |X ω|^(2*k)) P := Integrable.of_bound
    (hX.abs.pow_const (2*k)).aestronglyMeasurable (2^(2*k)) (.of_forall fun ω =>
      (Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)).trans_le
        (pow_le_pow_left₀ (abs_nonneg _) (hXB ω) _))
  have hi := projectedMoment hN hρ hab hV (E := univ) MeasurableSet.univ k
  rw [Measure.restrict_univ,probReal_univ,mul_one] at hi
  have hm : (∫ ω, |X ω|^(2*k) ∂P) ≤ 10*k.factorial*(432/elapsedClock D a b)^k := by
    refine (integral_mono hI (projIntegrable hN hρ hV b k) (fun ω => ?_)).trans hi
    rw [pow_mul,sq_abs]
    change directionalSquare D b (V ω) ω^k ≤ _
    rw [directionalSquare_eq_mul,mul_pow]
    exact mul_le_of_le_one_left (pow_nonneg (exit_proj_bounds D b (V ω) ω).1 _)
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hVb ω)))
  apply LowerTruncation.ofReal_event
  rw [← pow_mul]
  exact (LowerTruncation.tail_le_moment hH (2*k) hI).trans
    (div_le_div_of_nonneg_right hm (pow_nonneg hH.le _))

theorem xiReplacement_tail {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a b : Level} (hab : a < b) {H : ℝ} (hH : 0 < H) (k : ℕ) {e : ℝ≥0∞}
    (hpair : (law D) {ω | atypicalMotion H (x D a ω) (x D b ω)} ≤ e) :
    (law D) {ω | 2*H < |⟪x D a ω,residual D a ω⟫_ℝ|} ≤
      e+ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b)^k/(H^2)^k) := by
  let A : Set (Point D) := {ω | atypicalMotion H (x D a ω) (x D b ω)}
  let B : Set (Point D) := {ω | H < |⟪x D a ω,residual D b ω⟫_ℝ|}
  have hsub : {ω : Point D | 2*H < |⟪x D a ω,residual D a ω⟫_ℝ|} ⊆ A ∪ B := by
    intro ω hw
    by_contra hn
    simp only [mem_union,not_or,mem_ofPred_eq,A,B,atypicalMotion,not_lt] at hn
    have he : ⟪x D a ω,residual D a ω⟫_ℝ =
        ⟪x D a ω,residual D b ω⟫_ℝ+⟪x D a ω,x D b ω-x D a ω⟫_ℝ := by
      unfold residual
      rw [inner_sub_right,inner_sub_right,inner_sub_right]
      ring
    have hInner := LowerTruncation.inner_displacement_le hn.1.1 hn.1.2
    have hle := (abs_add_le ⟪x D a ω,residual D b ω⟫_ℝ ⟪x D a ω,x D b ω-x D a ω⟫_ℝ).trans
      (add_le_add hn.2 hInner)
    rw [← he] at hle
    exact (not_lt.mpr (hle.trans_eq (by ring))) hw
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hpair
    (projected_residual_tail hN hρ hab (x_past D hN hρ le_rfl) (meanNorm D a) hH k)))

theorem elapsedClock_four {D : Trial} (hρ : 0 < D.ρ) {κ h : ℝ}
    (hκ : 0 < κ) (hh : 0 < h) (hc : ∀ z ∈ Icc (0:ℝ) 1, κ*z ≤ cdf D z)
    {a b : Level} (hab : (b:ℝ) = (a:ℝ)+4*h) :
    8*clockMass D.N D.β D.ρ*κ^2*h^3 ≤ elapsedClock D a b := by
  have ht : (a:ℝ)+2*h ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith only [a.prop.1,hh],by linarith only [b.prop.2,hab,hh]⟩
  let c : Level := ⟨(a:ℝ)+2*h,ht⟩
  have hac : (a:ℝ) ≤ (c:ℝ) := by change (a:ℝ) ≤ (a:ℝ)+2*h; linarith
  have hcb : c ≤ b := by change (a:ℝ)+2*h ≤ b; linarith only [hh,hab]
  have hm : Monotone (fun r : ℝ => cdf D r ^ 2) :=
    fun x _ hxy => pow_le_pow_left₀ (Paper.parisiCDF_nonneg _ x) (Paper.parisiCDF_monotone _ hxy) 2
  have hM : 0 < clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    have hb := D.positiveBeta
    have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
    positivity
  have hle : elapsedClock D c b ≤ elapsedClock D a b := by
    unfold elapsedClock
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hm.intervalIntegrable (μ:=volume) (a:=(a:ℝ)) (b:=(c:ℝ)))
      (hm.intervalIntegrable (μ:=volume) (a:=(c:ℝ)) (b:=(b:ℝ))),mul_add]
    exact le_add_of_nonneg_left (mul_nonneg hM.le
      (intervalIntegral.integral_nonneg hac (fun _ _ => sq_nonneg _)))
  have h₁ := elapsedClock_linear_lower D hρ.le hκ.le hc hcb
  have h₂ : (b:ℝ)-(c:ℝ) = 2*h := by dsimp [c]; linarith only [hab]
  rw [h₂] at h₁
  have h₃ : (κ*(2*h))^2 ≤ (κ*(c:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by dsimp [c]; linarith only [a.prop.1]) hκ.le) _
  have he : 8*clockMass D.N D.β D.ρ*κ^2*h^3 = clockMass D.N D.β D.ρ*(κ*(2*h))^2*(2*h) := by ring
  rw [he]
  exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hM.le) (by positivity)).trans h₁).trans hle

end
end SKSharp.Path
