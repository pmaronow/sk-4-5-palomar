module
public import FlankProject
public import LowerFlanks
public import LowerWindowScore
public import ShortThermalPath
public import ScorePath

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

def average (D : Trial) (π : ProbabilityMeasure Level) (ω : Point D) : ℝ :=
  windowScore D (π : Measure Level) (show Sample D from ω)

def mainTerm (D : Trial) (π : ProbabilityMeasure Level) :=
  ∫ z, expectedSelfOverlap D z ∂(π : Measure Level)

def dev (D : Trial) (q : Level) (ω : Point D) :=
  |centeredSelf D q (show Sample D from ω)|

structure Frame (D : Trial) (a b : Level) (π σ : ProbabilityMeasure Level) (W : ℝ) : Prop where
  size : 2 ≤ D.N
  low : 1 < D.β
  active : 0 < D.ρ
  ordered : a ≤ b
  earlier : ∀ z ∈ (π : Measure Level).support, z ≤ a
  later : ∀ z ∈ (σ : Measure Level).support, b ≤ z
  width : mainTerm D σ - mainTerm D π ≤ W

variable {D : Trial} {a b : Level} {π σ : ProbabilityMeasure Level}
  {W B C : ℝ} {p n : ℕ}

namespace Frame

theorem bracket (d : Frame D a b π σ W) {q : Level} (hq : q ∈ Icc a b) :
    expectedSelfOverlap D q ∈ Icc (mainTerm D π) (mainTerm D σ) :=
  ⟨(expectedSelf_window_order D d.size d.low d.active π q).2
      (fun z hz => (d.earlier z hz).trans hq.1),
   (expectedSelf_window_order D d.size d.low d.active σ q).1
      (fun z hz => hq.2.trans (d.later z hz))⟩

theorem nonneg (d : Frame D a b π σ W) : 0 ≤ W :=
  let h := d.bracket (left_mem_Icc.mpr d.ordered)
  (sub_nonneg.mpr (h.1.trans h.2)).trans d.width

theorem both (d : Frame D a b π σ W) {q : Level} (hq : q ∈ Icc a b) :
    ∀ᵐ ω ∂law D,
      let Z := cover W (law D)[average D π | past D q] (law D)[average D σ | past D q] ω
      dev D q ω ≤ Z ∧ windowFlankDistance D (π : Measure Level) q ω ≤ Z := by
  let L := (law D)[average D π | past D q]
  let R := (law D)[average D σ | past D q]
  let S := fun ω : Point D => selfOverlap D q (show Sample D from ω)
  let T := fun ω : Point D => windowFlankDistance D (π : Measure Level) q (show Sample D from ω)
  have hL : ∀ᵐ ω ∂law D, T ω = S ω - mainTerm D π - L ω :=
    earlierWindow_identity D d.size d.low d.active π q (fun z hz => (d.earlier z hz).trans hq.1)
  have hR : ∀ᵐ ω ∂law D, S ω ≤ mainTerm D σ + R ω :=
    laterWindow_upper D d.size d.low d.active σ q (fun z hz => hq.2.trans (d.later z hz))
  filter_upwards [hL,hR] with ω hl hr
  have ht : 0 ≤ T ω := integral_nonneg fun _ => sq_nonneg _
  change |S ω - expectedSelfOverlap D q| ≤ W+|L ω|+|R ω| ∧ T ω ≤ W+|L ω|+|R ω|
  rw [abs_le]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [ht,hl,(d.bracket hq).2,d.width,neg_le_abs (L ω),abs_nonneg (R ω)]
  · linarith only [hr,(d.bracket hq).1,d.width,abs_nonneg (L ω),le_abs_self (R ω)]
  · linarith only [hl,hr,d.width,neg_le_abs (L ω),le_abs_self (R ω)]

theorem project (d : Frame D a b π σ W) (hl : MemLp (average D π) ⊤ (law D))
    (hr : MemLp (average D σ) ⊤ (law D)) {q : Level} (hq : q ∈ Icc a b) :
    ∀ᵐ ω ∂law D,
      let Z := (law D)[cover W (average D π) (average D σ) | past D q] ω
      dev D q ω ≤ Z ∧ windowFlankDistance D (π : Measure Level) q ω ≤ Z := by
  filter_upwards [d.both hq,cover_cond (pastLe d.size d.active q) hl hr W] with ω h ht
  exact ⟨h.1.trans ht,h.2.trans ht⟩

end Frame

end
end SKSharp.Flank
