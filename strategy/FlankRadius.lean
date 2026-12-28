module
public import FlankPrice
public import FlankLocal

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

def radius (D : Trial) (W : ℝ) (p : ℕ) (a b : Level) :=
  W + lpNorm (disp D a b) p (law D) + lpNorm (devPeak D a b) p (law D)

theorem le_radius (D : Trial) (W : ℝ) (p : ℕ) (a b : Level) :
    W ≤ radius D W p a b :=
  le_trans (le_add_of_nonneg_right lpNorm_nonneg) (le_add_of_nonneg_right lpNorm_nonneg)

theorem le_devPeak (D : Trial) (ω : Point D) (i : Icc a b) :
    dev D i ω ≤ devPeak D a b ω :=
  le_ciSup (f := fun q : Icc a b => dev D q ω)
    ⟨1,forall_mem_range.mpr fun q => centeredSelf_bound D q ω⟩ i

theorem devPeak_meas (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) :
    Measurable (devPeak D a b) := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  exact peakMeas (F := fun q : Icc a b => dev D q)
    (fun ω => ((centeredSelf_cont D hN ht ω).comp continuous_subtype_val).abs)
    (fun q => (dev_adapted hN ht q).mono (pastLe hN ht q) le_rfl)

theorem trivial_disp (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) (p : ℕ) :
    MomentBound (law D) p (disp D a b) 4 := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  have hc := MomentBound.const (law D) p 4
  norm_num at hc
  refine hc.mono (dispMeas hN ht hab).aestronglyMeasurable (.of_forall fun ω => ?_)
  have hn := (sq_nonneg _).trans (leDisp D ω (⟨a,le_rfl,hab⟩ : Icc a b))
  rw [abs_of_nonneg hn,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact ciSup_le fun q => (dist_range D q a ω).2

theorem trivial_dev (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) (p : ℕ) :
    MomentBound (law D) p (devPeak D a b) 1 := by
  let _ : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
  have hc := MomentBound.const (law D) p 1
  rw [abs_one] at hc
  refine hc.mono (devPeak_meas hN ht hab).aestronglyMeasurable (.of_forall fun ω => ?_)
  have hn : 0 ≤ devPeak D a b ω := (abs_nonneg _).trans
    (le_devPeak D ω (⟨a,le_rfl,hab⟩ : Icc a b))
  rw [abs_of_nonneg hn,abs_one]
  exact ciSup_le fun q => centeredSelf_bound D q ω

theorem radius_upper (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b) (hp : 0 < p) (W : ℝ) :
    radius D W p a b ≤ W+4+1 :=
  add_le_add (add_le_add le_rfl ((trivial_disp hN ht hab p).norm hp))
    ((trivial_dev hN ht hab p).norm hp)

theorem radius_bounds (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hab : a ≤ b)
    (hp : 0 < p) (hW : 0 ≤ W) (h : radius D W p a b ≤ B) :
    MomentBound (law D) p (disp D a b) B ∧ MomentBound (law D) p (devPeak D a b) B := by
  have hd := (trivial_disp hN ht hab p).bounded
  have hv := (trivial_dev hN ht hab p).bounded
  have hB := (hW.trans (le_radius _ _ _ _ _)).trans h
  exact ⟨(MomentBound.iff_norm hp hd hB).mpr
      ((le_trans (le_add_of_nonneg_left hW) (le_add_of_nonneg_right lpNorm_nonneg)).trans h),
    (MomentBound.iff_norm hp hv hB).mpr ((le_add_of_nonneg_left
      (add_nonneg hW lpNorm_nonneg)).trans h)⟩

end
end SKSharp.Flank
