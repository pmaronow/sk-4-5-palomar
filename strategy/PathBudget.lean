module
public import PathBL

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Path
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Budget where
  h : ℝ
  L : ℝ
  w : ℝ
  m : ℕ
  j : ℕ
  B : ℝ
  δ : ℝ
  a : ℝ
  v : ℝ
  γ : ℝ
  K : ℝ
  U : ℝ
  l : ℕ
  E : ℝ
  R : ℝ

namespace Budget

def delay (b : Budget) :=
  DelayData.penalty (2*b.m) b.j b.a b.h b.L b.B b.δ

def error (b : Budget) :=
  DelayData.leafLoss (2*b.m) b.j b.a b.h b.L b.B b.δ b.v b.w b.γ b.E
    (deviation (energyPrice b.w b.K b.U b.E b.B b.j b.l) b.m)

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T} [IsFiniteMeasure χ]
  {t : T → Level} {b : Budget}

structure Valid (b : Budget) (D : Trial) (χ : Measure T) (t : T → Level) : Prop where
  localEstimates : DelayData D χ t b.h b.L b.w (2*b.m) b.j b.B b.δ
  dual : 0 < b.a
  floor : 0 < b.v
  cdf : ∀ᵐ z ∂χ, b.v ≤ SKUpper.cdf D (t z)
  tolerance : 0 < b.γ
  even : Even (b.j+1)
  density : 0 ≤ b.K
  dominated : χ.map t ≤ ENNReal.ofReal b.K • freeMeasure D
  cutoff : 0 < b.U
  innovation : MomentBound (law D) (2*b.m+2) (collect χ t (Path.innovation D)) b.E
  high : ∀ᵐ z ∂χ, MomentBound (law D) ((2*b.j+b.l)*(b.m+1))
    (fun ω => Y D (t z) ω/b.w) b.B
  mean : (∫ z, ∫ ω, |Y D (t z) ω/b.w|^(b.j+1) ∂law D ∂χ) ≤ b.R

omit [IsFiniteMeasure χ] in
lemma Valid.error_pos (d : b.Valid D χ t) : 0 < b.error := by
  have hp := d.localEstimates.penalty_pos d.dual
  have he := d.innovation.nonneg
  have hv := d.floor
  have hg := d.tolerance
  have hb := d.localEstimates.hb
  unfold error DelayData.leafLoss
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hp) (by positivity)

theorem Valid.oneLeaf_ceiling (d : b.Valid D χ t) :
    Ceiling (law D) (2*b.m+2) (collect χ t fun q => oneLeaf D q b.w (b.j+1)) b.R b.error := by
  have hd := d.localEstimates
  have hs := score_ceiling hd.ht d.even hd.hm hd.marginal.mass d.density d.dominated d.cutoff
    b.m b.l (d.innovation.lower (by omega)) hd.hb d.high d.mean
  rw [show 2*(b.m+1) = 2*b.m+2 by omega] at hs
  exact hd.leaf d.dual d.floor d.cdf d.tolerance d.innovation hs

end Budget

end
end SKSharp.Path
