module
public import LowerProjectionTail
public import SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.Main

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped InnerProductSpace Topology

namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 1000000

def branchSpin (D : Trial) (p : MomentBranch D) : Field D.N :=
  (Real.sqrt (D.N:ℝ))⁻¹ • spinVector p.2

def branchMean (D : Trial) (b : Level) (p : MomentBranch D) : Field D.N :=
  (Real.sqrt (D.N:ℝ))⁻¹ • vectorMeasureGradient D.profile.val D.β (oldTime D) b p.1.1 p.1.2

def branchResidual (D : Trial) (b : Level) (p : MomentBranch D) : Field D.N :=
  branchSpin D p-branchMean D b p

theorem branchSpin_measurable (D : Trial) : Measurable (branchSpin D) :=
  (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ)).comp
    measurable_snd

theorem branchMean_measurable (D : Trial) (b : Level) : Measurable (branchMean D b) := by
  let T : VectorState D.N → Paper.Overlap × VectorParameter D.N := fun s => (b,s)
  have hT : Continuous T := continuous_const.prodMk continuous_id
  have hp := (continuous_vectorMeasureGradient (n:=D.N) D.profile.val D.β (oldTime D)
    (oldTimeBound D)).comp hT
  have h : Continuous (fun s : VectorState D.N =>
      vectorMeasureGradient D.profile.val D.β (oldTime D) b s.1 s.2) := by
    simpa only [Function.comp_def,T] using hp
  exact ((continuous_const (y := (Real.sqrt (D.N:ℝ))⁻¹)).smul h).measurable.comp measurable_fst

theorem branchResidual_measurable (D : Trial) (b : Level) : Measurable (branchResidual D b) :=
  (branchSpin_measurable D).sub (branchMean_measurable D b)

theorem branchSpin_norm (D : Trial) (p : MomentBranch D) : ‖branchSpin D p‖ = 1 := by
  have hn : 0 < Real.sqrt (D.N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr D.positiveSize)
  unfold branchSpin
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),norm_spinVector,inv_mul_cancel₀ hn.ne']

theorem branchMean_norm (D : Trial) (b : Level) (p : MomentBranch D) : ‖branchMean D b p‖ ≤ 1 := by
  have hn : 0 < Real.sqrt (D.N:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr D.positiveSize)
  unfold branchMean
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  exact (mul_le_mul_of_nonneg_left (norm_vectorMeasureGradient_le D.profile.val D.β
    (oldTime D) (oldTimeBound D) b p.1.1 p.1.2) (inv_nonneg.mpr hn.le)).trans_eq (inv_mul_cancel₀ hn.ne')

theorem branchResidual_norm (D : Trial) (b : Level) (p : MomentBranch D) : ‖branchResidual D b p‖ ≤ 2 := by
  unfold branchResidual
  exact (norm_sub_le _ _).trans (by rw [branchSpin_norm]; linarith only [branchMean_norm D b p])

theorem branchResidual_physical (D : Trial) (b : Level) (ω : Point D) :
    branchResidual D b (physicalBranchRecord D b (show Sample D from ω)) = residual D b ω := rfl

theorem forkEntrance : MomentForkEntranceReceiptStatement :=
  SKUpper.W.K_5_5a_entrance_2e2ff65aa57a.main native.spin native.spin

theorem branchConditionalTail {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level}
    (hab : a < b) {v : Field D.N} (hv : ‖v‖ ≤ 1) {U : ℝ} (hU : 0 < U) (k : ℕ) :
    ∀ᵐ ω ∂physicalLaw D,
      (momentBranchKernel D a b ω).real {p | U < |⟪v,branchResidual D b p⟫_ℝ|} ≤
        10*k.factorial*(432/elapsedClock D a b)^k / (U^2)^k := by
  let A := {p : MomentBranch D | U < |⟪v,branchResidual D b p⟫_ℝ|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (measurable_const.inner (𝕜 := ℝ) (branchResidual_measurable D b)).abs
  have h := ((forkEntrance D hN hρ a b hab.le).2 A hA).2
  have hp := conditional_projection_tail hN hρ hab hv hU k
  let E := {ω : Point D | U < |⟪v,residual D b ω⟫_ℝ|}
  let f := E.indicator (fun _ => (1:ℝ))
  have he : (fun ω : Sample D => A.indicator (fun _ => (1:ℝ)) (physicalBranchRecord D b ω)) = f := by
    funext ω
    have hw : physicalBranchRecord D b ω ∈ A ↔ (show Point D from ω) ∈ E := by
      change (U < |⟪v,branchResidual D b (physicalBranchRecord D b ω)⟫_ℝ|) ↔
        U < |⟪v,residual D b (show Point D from ω)⟫_ℝ|
      rw [branchResidual_physical D b (show Point D from ω)]
    classical
    calc
      _ = if physicalBranchRecord D b ω ∈ A then (1:ℝ) else 0 := Set.indicator_apply _ _ _
      _ = if (show Point D from ω) ∈ E then (1:ℝ) else 0 := ite_congr (propext hw) (fun _ => rfl) (fun _ => rfl)
      _ = _ := (Set.indicator_apply E (fun _ => (1:ℝ)) (show Point D from ω)).symm
  change (fun ω : Sample D => (momentBranchKernel D a b ω).real A) =ᵐ[physicalLaw D]
    physicalProjection D a (fun ω => A.indicator (fun _ => (1:ℝ)) (physicalBranchRecord D b ω)) at h
  rw [he] at h
  change ∀ᵐ ω ∂physicalLaw D,
    physicalProjection D a f ω ≤ 10*k.factorial*(432/elapsedClock D a b)^k / (U^2)^k at hp
  exact h.le.trans hp

theorem branchUniformTail {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {a b : Level}
    (hab : a < b) {U : ℝ} (hU : 0 < U) (k : ℕ) :
    ∀ᵐ ω ∂physicalLaw D, ∀ v : Field D.N, ‖v‖ ≤ 1 →
      (momentBranchKernel D a b ω).real {p | 2*U < |⟪v,branchResidual D b p⟫_ℝ|} ≤
        10*k.factorial*(432/elapsedClock D a b)^k / (U^2)^k := by
  let V := {v : Field D.N // ‖v‖ ≤ 1}
  obtain ⟨S,hS,hDense⟩ := TopologicalSpace.exists_countable_dense V
  have : Countable S := hS.to_subtype
  have h (w : S) := branchConditionalTail hN hρ hab w.val.property hU k
  filter_upwards [ae_all_iff.mpr h] with ω hw v hv
  obtain ⟨z,hball,hz⟩ := Metric.dense_iff.mp hDense (⟨v,hv⟩ : V) (U/2) (half_pos hU)
  have hnorm : ‖z.val-v‖ < U/2 := by
    have hzdist := Metric.mem_ball.mp hball
    change dist z.val v < U/2 at hzdist
    simpa only [dist_eq_norm] using hzdist
  have hsub : {p : MomentBranch D | 2*U < |⟪v,branchResidual D b p⟫_ℝ|} ⊆
      {p | U < |⟪z.val,branchResidual D b p⟫_ℝ|} := by
    intro p hp
    have hgap : |⟪z.val-v,branchResidual D b p⟫_ℝ| < U := by
      exact (abs_real_inner_le_norm _ _).trans_lt
        ((mul_le_mul_of_nonneg_left (branchResidual_norm D b p) (norm_nonneg _)).trans_lt
          (by linarith only [hnorm]))
    rw [inner_sub_left] at hgap
    change 2*U < |⟪v,branchResidual D b p⟫_ℝ| at hp
    have hc := abs_abs_sub_abs_le_abs_sub (⟪z.val,branchResidual D b p⟫_ℝ) (⟪v,branchResidual D b p⟫_ℝ)
    have hb := (abs_le.mp (hc.trans hgap.le)).1
    change U < |⟪z.val,branchResidual D b p⟫_ℝ|
    linarith only [hb,hp]
  have : IsMarkovKernel (momentBranchKernel D a b) := (forkEntrance D hN hρ a b hab.le).1
  exact (measureReal_mono hsub).trans (hw ⟨z,hz⟩)

end
end SKSharp.Path
