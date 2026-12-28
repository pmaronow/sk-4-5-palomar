module
public import MovingProjection
public import PathSpine
public import PathUnrelated

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {T : Type*} [MeasurableSpace T] {D : Trial} {χ : Measure T} [IsFiniteMeasure χ]
  {t : T → Level} {b : Budget} {u : ℝ} {G : T → Point D → ℝ}

def primary (b : Budget) (u : ℝ) := 2*b.R + (4*b.error + b.delay)/u
def secondary (b : Budget) (u : ℝ) := (4*b.error + b.delay)*u^(2*b.m+1)

def AtCut (D : Trial) (b : Budget) (t p : Level) (F : Point D → ℝ) :=
  Projected (law D) (oneLeaf D t b.w (b.j+1)) (history D ((t:ℝ)-b.h))
    (history D ((t:ℝ)+b.h)) (past D p) F

lemma oneLeaf_bounded (D : Trial) (q : Level) (w : ℝ) (k : ℕ) :
    MemLp (oneLeaf D q w k) ⊤ (law D) := by
  have hm : Measurable (fun ω : Point D => (q,ω)) := measurable_const.prodMk measurable_id
  refine MemLp.of_bound ((oneLeaf_meas D w k).comp hm).aestronglyMeasurable ((2/|w|)^k) ?_
  filter_upwards with ω
  exact (Real.norm_of_nonneg (oneLeaf_nonneg D q w k ω)).trans_le (oneLeaf_bound D q w k ω)

theorem cost_cut (d : b.Valid D χ t) (hu : 0 < u) (p : Level)
    (h : ∀ᵐ z ∂χ, AtCut D b (t z) p (G z)) :
    Cost (law D) χ G (primary b u) (secondary b u) := by
  have he := d.error_pos
  have hl : 0 < b.delay := d.localEstimates.penalty_pos d.dual
  have hr : 0 ≤ b.R := le_trans (integral_nonneg fun _ =>
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _) d.mean
  refine ⟨by unfold primary; positivity,by unfold secondary; positivity,?_,?_⟩
  · filter_upwards [h] with z hz
    exact Projected.bounded hz (oneLeaf_bounded D (t z) b.w (b.j+1))
      (.of_forall (oneLeaf_nonneg D _ _ _))
  intro Z M hz
  obtain ⟨g,hg,hg',hh⟩ := d.price_mark hu p hz
  refine ⟨g,hg,hg',?_⟩
  filter_upwards [h,hh] with z hh' hd
  exact ⟨hd.nonneg,Projected.covered hh' hd⟩

end
end SKSharp.Moving
