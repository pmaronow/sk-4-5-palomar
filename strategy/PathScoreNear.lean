module
public import PathProjection

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {D : Trial} {a b : Level} {k j n : ℕ} {w B : ℝ}

def scoreAt (D : Trial) (a b : Level) (ω : Point D) :=
  2 * ⟪x D a ω,x D b ω⟫_ℝ - ‖x D a ω‖^2 - expectedSelfOverlap D a

lemma scoreAt_known (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) (w : ℝ) :
    StronglyMeasurable[past D b] (fun ω => scoreAt D a b ω/w) := by
  have ha := (Thermal.xAdapted hN ht a).mono (pastMono D hab) le_rfl
  have hb := Thermal.xAdapted hN ht b
  let _ : MeasurableSpace (Point D) := past D b
  exact ((((measurable_const.mul (ha.inner (𝕜 := ℝ) hb)).sub
    (ha.norm.pow_const (2:ℕ))).sub measurable_const).div_const w).stronglyMeasurable

lemma scoreError (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b) (hk : 2 ≤ k) (w : ℝ) :
    MomentBound (law D) (2*k)
      ((fun ω => Y D a ω/w) - (fun ω => scoreAt D a b ω/w)) (|2/w| * riskRadius D a b k) := by
  have h := projMoment hN ht hab (Thermal.xAdapted hN ht a) (meanNorm D a) hk
  refine (h.scale (2/w)).ae (.of_forall fun ω => ?_)
  simp only [Pi.sub_apply,Y,Energy.scoreStar,scoreAt,residual,inner_sub_right]
  ring

theorem nearY (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a < b)
    (hf : MomentBound (law D) (2*((j+1)*(n+2))) (fun ω => Y D a ω/w) B)
    {δ : ℝ} (he : |2/w| * riskRadius D a b ((j+1)*(n+2)) ≤ δ)
    {l : MeasurableSpace (Point D)} {H : Point D → ℝ}
    (hh : H =ᵐ[law D] (law D)[fun ω => |Y D a ω/w|^(j+1)|l]) :
    Delay.Near (law D) n (fun ω => |Y D a ω/w|^(j+1)) H ((B+δ)^(j+1))
      ((j+1:ℝ)*δ*(B+δ)^j) l (past D b) := by
  have hk : 2 ≤ (j+1)*(n+2) := by rw [add_mul,one_mul]; omega
  exact hf.near ((scoreError hN ht hab hk w).enlarge he) (scoreAt_known hN ht hab.le w) hh

end
end SKSharp.Path
