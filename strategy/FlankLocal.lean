module
public import FlankFrame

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

theorem dev_adapted (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    Measurable[past D q] (dev D q) := by
  have h := Thermal.xAdapted hN ht q
  let _ := past D q
  have he : dev D q = fun ω => |‖x D q ω‖^2 - expectedSelfOverlap D q| := by
    funext ω
    rw [dev,centeredSelf,selfOverlap_eq_normSq]
  rw [he]
  exact ((h.norm.pow_const 2).sub measurable_const).abs

theorem dist_adapted (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {q : Level} (hq : a ≤ q) :
    Measurable[past D q] (fun ω => ‖x D q ω - x D a ω‖^2) := by
  have h := Thermal.xAdapted hN ht q
  have h' := (Thermal.xAdapted hN ht a).mono (pastMono D hq) le_rfl
  let _ := past D q
  exact (h.sub h').norm.pow_const 2

theorem dist_range (D : Trial) (q a : Level) (ω : Point D) :
    ‖x D q ω - x D a ω‖^2 ∈ Icc (0:ℝ) 4 :=
  ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (meanNorm D q ω) (meanNorm D a ω))) 2).trans_eq (by norm_num)⟩

def devPeak (D : Trial) (a b : Level) : Point D → ℝ :=
  peak (fun q : Icc a b => dev D q)

namespace Frame

theorem maximal_bound (d : Frame D a b π σ W) {F : Level → Point D → ℝ} {G : Point D → ℝ}
    (hf : ∀ q ∈ Icc a b, Measurable[past D q] (F q))
    (hb : ∀ q ∈ Icc a b, ∀ ω, F q ω ∈ Icc (0:ℝ) C)
    (hc : ∀ ω, Continuous (fun q => F q ω)) (hg : MomentBound (law D) (n+2) G B)
    (ht : ∀ q ∈ Icc a b, ∀ᵐ ω ∂law D, F q ω ≤ (law D)[G | past D q] ω) :
    MomentBound (law D) (n+2) (peak (fun q : Icc a b => F q)) (2*B) := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,d.ordered⟩⟩
  refine Flank.maximal (m := fun q : Icc a b => past D q)
    (fun _ _ h => pastMono D h) (fun q => pastLe d.size d.active q)
    (fun q => hf _ q.2) (fun q => hb _ q.2)
    (fun ω => (hc ω).comp continuous_subtype_val) hg ?_
  intro q
  have hm := pastLe d.size d.active q
  refine tested_of_cond hm ?_ hg.bounded (ht _ q.2)
  refine MemLp.of_bound ((hf _ q.2).mono hm le_rfl).aestronglyMeasurable C
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (hb _ q.2 ω).1]
  exact (hb _ q.2 ω).2

theorem deviation (d : Frame D a b π σ W)
    (hl : MomentBound (law D) (n+2) (average D π) B)
    (hr : MomentBound (law D) (n+2) (average D σ) C) :
    MomentBound (law D) (n+2) (devPeak D a b) (2*(W+B+C)) := by
  refine d.maximal_bound (F := dev D) (fun q _ => dev_adapted d.size d.active q)
    (fun q _ ω => ⟨abs_nonneg _,centeredSelf_bound D q ω⟩)
    (fun ω => (centeredSelf_cont D d.size d.active ω).abs)
    (cover_bound (by omega) d.nonneg hl hr) ?_
  exact fun _ hq => (d.project hl.bounded hr.bounded hq).mono (fun _ h => h.1)

theorem distance (d : Frame D a b π σ W)
    (hl : MomentBound (law D) (n+2) (average D π) B)
    (hr : MomentBound (law D) (n+2) (average D σ) C) :
    MomentBound (law D) (n+2) (disp D a b) (8*(W+B+C)) := by
  have hg := cover_bound (by omega) d.nonneg hl hr
  rw [show 8*(W+B+C) = 2*(4*(W+B+C)) by ring]
  refine d.maximal_bound (F := fun q ω => ‖x D q ω - x D a ω‖^2)
    (fun _ hq => dist_adapted d.size d.active hq.1) (fun q _ => dist_range D q a)
    (fun ω => ((xCont d.size d.active ω).sub continuous_const).norm.pow 2)
    (two_times_bound (l := past D a) (by omega) hg) ?_
  intro q hq
  filter_upwards [two_times (pastLe d.size d.active q) (pastMono D hq.1) hg.bounded,
    d.project hl.bounded hr.bounded hq,d.project hl.bounded hr.bounded
      (left_mem_Icc.mpr d.ordered)] with ω he hq' ha
  rw [← he]
  exact (earlierWindow_pair_disp D d.size d.active π a q ω).trans
    (mul_le_mul_of_nonneg_left (add_le_add hq'.2 ha.2) (by norm_num))

end Frame

end
end SKSharp.Flank
