module
public import FlankIteration
public import FlankPair

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {D : Trial} {a b : Level} {π σ : ProbabilityMeasure Level}
  {W B C : ℝ} {p n : ℕ}

variable {k : ℕ} {q t : Level}

theorem Frame.patch (d : Frame D a b π σ W)
    (hq : q ∈ Icc a b) (ht : t ∈ Icc a b) (hqt : q < t) (hk : 2 ≤ k)
    (hd : MomentBound (law D) (2*k) (disp D a b) C)
    (hv : MomentBound (law D) (2*k) (devPeak D a b) C)
    (hp : 0 < B) (hw : W + 6*C ≤ B) (hR : 2*riskRadius D q t k ≤ B) :
    Patch D q t k B := by
  have hi : 0 < 2*k := by omega
  have h₁ := (((MomentBound.const (law D) (2*k) W).add (hd.scale 4) hi).add (hv.scale 2) hi)
  rw [abs_of_nonneg d.nonneg,abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2),show W+4*C+2*C = W+6*C by ring] at h₁
  refine ⟨d.size,d.active,hqt,hk,hp,hR,_,h₁.enlarge hw,?_⟩
  intro ω
  have hS (z) (hz : z ∈ Icc a b) :
      |‖x D z ω‖^2 - expectedSelfOverlap D z| ≤ devPeak D a b ω := by
    rw [← selfOverlap_eq_normSq]
    exact le_devPeak D ω ⟨z,hz⟩
  have hP (z) (hz : z ∈ Icc a b) : ‖x D z ω - x D a ω‖^2 ≤ disp D a b ω :=
    leDisp D ω ⟨z,hz⟩
  have hS₀ := (abs_nonneg _).trans (hS q hq)
  have hD₀ := (sq_nonneg _).trans (hP q hq)
  simp only [Pi.add_apply]
  refine ⟨by linarith only [hS q hq,hS₀,hD₀,d.nonneg],?_,?_⟩
  · have he : x D t ω - x D q ω = (x D t ω - x D a ω) - (x D q ω - x D a ω) := by abel
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    linarith only [hP t ht,hP q hq,hS₀,d.nonneg,
      sq_nonneg (‖x D t ω - x D a ω‖ - ‖x D q ω - x D a ω‖)]
  · have ha := d.bracket hq
    have hb := d.bracket ht
    rw [abs_le]
    constructor <;> linarith only [hD₀,ha.1,ha.2,hb.1,hb.2,d.width,
      (abs_le.mp (hS q hq)).1,(abs_le.mp (hS q hq)).2,
      (abs_le.mp (hS t ht)).1,(abs_le.mp (hS t ht)).2]

theorem Patch.score (d : Patch D a b k B) (w : ℝ) :
    MomentBound (law D) k (fun ω => Y D a ω / w) (|w⁻¹| * (36*B)) := by
  obtain ⟨F,hf,h⟩ := d.path
  have hx : MomentBound (law D) (2*k) (scoreAt D a b) (3*B) := by
    have hm := (scoreAt_known d.size d.active d.advance.le 1).mono
      (pastLe d.size d.active b)
    have hh : AEStronglyMeasurable (scoreAt D a b) (law D) := by
      simpa only [div_one] using hm.aestronglyMeasurable (μ := law D)
    have h₁ := hf.scale 3
    rw [abs_of_pos (by norm_num : (0:ℝ) < 3)] at h₁
    refine h₁.mono hh (.of_forall fun ω => ?_)
    have hω := h ω
    have he : scoreAt D a b ω = ‖x D b ω‖^2 - ‖x D b ω - x D a ω‖^2 -
        expectedSelfOverlap D a := by
      rw [scoreAt,norm_sub_sq_real,real_inner_comm (x D b ω)]
      ring
    rw [he]
    refine le_trans ?_ (le_abs_self (3*F ω))
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hω.1).1,(abs_le.mp hω.1).2,hω.2.1,
      (abs_le.mp hω.2.2).1,(abs_le.mp hω.2.2).2,sq_nonneg (‖x D b ω-x D a ω‖)]
  have he := scoreError d.size d.active d.advance d.order 1
  simp only [div_one,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have hi : 0 < 2*k := Nat.mul_pos (by norm_num) (zero_lt_two.trans_le d.order)
  have hz := he.add hx hi
  rw [sub_add_cancel] at hz
  have hB := d.pos
  have ha := ((hz.lower (show k ≤ 2*k by omega)).enlarge
    (show 2*riskRadius D a b k+3*B ≤ 36*B by linarith only [d.residual,hB])).scale w⁻¹
  simpa only [div_eq_inv_mul] using ha

end
end SKSharp.Flank
