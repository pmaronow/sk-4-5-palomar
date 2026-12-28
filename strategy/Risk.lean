module
public import Mathlib

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Risk
noncomputable section

variable {Ω : Type*} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} {d c : ℝ}

def flag (E : Set Ω) (ω : Ω) : ℝ := if ω ∈ E then 1 else 0

def loss (f : Ω → ℝ) (d c : ℝ) (ω : Ω) : ℝ := max (|f ω - c| - d) 0

def affinity (P : Measure Ω) (G : MeasurableSpace Ω) (f : Ω → ℝ) (l h : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (P[flag {x | h ≤ f x} | G] ω * P[flag {x | f x ≤ l} | G] ω)

omit m in
theorem flagBounds (E : Set Ω) (ω : Ω) : flag E ω ∈ Icc (0:ℝ) 1 := by
  unfold flag
  split <;> simp

theorem flagMeas {E : Set Ω} (h : MeasurableSet E) : Measurable (flag E) :=
  Measurable.ite h measurable_const measurable_const

theorem flagInt {E : Set Ω} (h : MeasurableSet E) : Integrable (flag E) P :=
  Integrable.of_bound (flagMeas h).aestronglyMeasurable 1 (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (flagBounds _ _).1]; exact (flagBounds _ _).2)

omit [IsFiniteMeasure P] in
theorem probBounds (E : Set Ω) :
    ∀ᵐ ω ∂P, P[flag E|G] ω ∈ Icc (0:ℝ) 1 :=
  (condExp_nonneg (.of_forall fun ω => (flagBounds E ω).1)).and
    (condExp_le_nonneg_const zero_le_one (.of_forall fun ω => (flagBounds E ω).2))

omit [IsFiniteMeasure P] in
theorem affinityBound (f : Ω → ℝ) (l h : ℝ) : ∀ᵐ ω ∂P, affinity P H f l h ω ≤ 1 := by
  filter_upwards [probBounds (G := H) {x | h ≤ f x},probBounds (G := H) {x | f x ≤ l}]
    with ω ha hb
  exact (Real.sqrt_le_sqrt ((mul_le_of_le_one_right ha.1 hb.2).trans ha.2)).trans_eq
    Real.sqrt_one

theorem affinityInt (hH : H ≤ m) (l h : ℝ) : Integrable (affinity P H f l h) P := by
  have hme (E : Set Ω) : Measurable (P[flag E|H]) :=
    (stronglyMeasurable_condExp.mono hH).measurable
  apply Integrable.of_bound (((hme _).mul (hme _)).sqrt.aestronglyMeasurable) 1
  filter_upwards [affinityBound (H := H) f l h] with ω hw
  rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem lossInt (hf : Integrable f P) (hd : 0 ≤ d) (c : ℝ) : Integrable (loss f d c) P := by
  have hi := (hf.sub (integrable_const c)).abs
  have hm : AEStronglyMeasurable (loss f d c) P :=
    (hi.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  refine hi.mono' hm (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ loss f d c ω from le_max_right _ _)]
  exact max_le (sub_le_self _ hd) (abs_nonneg _)

omit m in
theorem plus (f : Ω → ℝ) (c : ℝ) (hd : 0 ≤ d) (ω : Ω) :
    loss f d (c+d/2) ω ≤
      loss f (3*d/2) c ω + d * flag {z | f z ≤ c-d/2} ω := by
  unfold loss flag
  simp only [mem_ofPred_eq]
  split <;> apply max_le <;> try exact add_nonneg (le_max_right _ _) (by positivity)
  all_goals
    have h := le_max_left (|f ω-c|-3*d/2) 0
    have u := le_max_right (|f ω-c|-3*d/2) 0
    rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith [le_abs_self (f ω-c),neg_le_abs (f ω-c)]

omit m in
theorem minus (f : Ω → ℝ) (c : ℝ) (hd : 0 ≤ d) (ω : Ω) :
    loss f d (c-d/2) ω ≤
      loss f (3*d/2) c ω + d * flag {z | c+d/2 ≤ f z} ω := by
  simpa only [loss,flag,mem_ofPred_eq,show -c+d/2 = -(c-d/2) by ring,
    show -c-d/2 = -(c+d/2) by ring, neg_le_neg_iff, neg_sub_neg, abs_sub_comm c,
    abs_sub_comm (c-d/2)] using plus (fun z => -f z) (-c) hd ω

omit [IsFiniteMeasure P] in
theorem condBound {g F : Ω → ℝ} (a : ℝ) (hi : Integrable f P)
    (hg : Integrable g P) (hF : Integrable F P)
    (h : f ≤ᵐ[P] g + a • F) :
    ∀ᵐ ω ∂P, P[f|H] ω ≤ P[g|H] ω + a * P[F|H] ω := by
  filter_upwards [condExp_mono (m := H) hi (hg.add (hF.smul a)) h,
    condExp_add hg (hF.smul a) H,condExp_smul a F H] with ω h₁ h₂ h₃
  simpa only [h₂,Pi.add_apply,h₃,Pi.smul_apply,smul_eq_mul] using h₁

theorem shrink (hf : Integrable f P) (hm : Measurable f) (hd : 0 ≤ d) (c : ℝ) :
    ∀ᵐ ω ∂P, min (P[loss f d (c+d/2)|H] ω) (P[loss f d (c-d/2)|H] ω) ≤
      P[loss f (3*d/2) c|H] ω + d * affinity P H f (c-d/2) (c+d/2) ω := by
  have h₁ := flagInt (P := P) (measurableSet_le hm (measurable_const (a := c-d/2)))
  have h₂ := flagInt (P := P) (measurableSet_le (measurable_const (a := c+d/2)) hm)
  have hl := lossInt hf (show 0 ≤ 3*d/2 by positivity) c
  filter_upwards [condBound (H := H) d (lossInt hf hd _) hl h₁ (.of_forall (plus f c hd)),
    condBound (H := H) d (lossInt hf hd _) hl h₂ (.of_forall (minus f c hd)),
    probBounds (G := H) {z | f z ≤ c-d/2},probBounds (G := H) {z | c+d/2 ≤ f z}]
    with ω h₃ h₄ h₅ h₆
  rcases le_total (P[flag {z | f z ≤ c-d/2}|H] ω) (P[flag {z | c+d/2 ≤ f z}|H] ω) with h | h
  · exact (min_le_left _ _).trans (h₃.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_right h h₅.1)) hd)))
  exact (min_le_right _ _).trans (h₄.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul_of_nonneg_left h h₆.1)) hd)))

def Dominated (P : Measure Ω) (H : MeasurableSpace Ω)
    (f Y : Ω → ℝ) (d B : ℝ) : Prop :=
  ∀ c : ℝ, ∀ᵐ ω ∂P, P[Y|H] ω ≤ P[loss f d c|H] ω + B

theorem step {Y : Ω → ℝ} {B δ : ℝ} (hf : Integrable f P) (hm : Measurable f)
    (hH : H ≤ m) (hg : G ≤ H) (hd : 0 ≤ d)
    (hb : Dominated P H f Y d B)
    (he : ∀ c : ℝ, ∀ᵐ ω ∂P, P[affinity P H f (c-d/2) (c+d/2)|G] ω ≤ δ) :
    Dominated P G f Y (3*d/2) (B+d*δ) := by
  intro c
  let L := loss f (3*d/2) c
  let T := affinity P H f (c-d/2) (c+d/2)
  have hi : Integrable T P := affinityInt hH _ _
  have h : P[Y|H] ≤ᵐ[P] (P[L|H] + d • T) + (fun _ => B) := by
    filter_upwards [hb (c+d/2),hb (c-d/2),shrink (H := H) hf hm hd c] with ω h₁ h₂ h₃
    rw [Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (sub_le_iff_le_add.mp ((le_min (sub_le_iff_le_add.mpr h₁)
      (sub_le_iff_le_add.mpr h₂)).trans h₃))
  have hI := integrable_condExp (μ := P) (f := L) (m := H)
  filter_upwards [condExp_mono (m := G) integrable_condExp
      ((hI.add (hi.smul d)).add (integrable_const B)) h,
    condExp_add (hI.add (hi.smul d)) (integrable_const B) G,
    condExp_add hI (hi.smul d) G,condExp_smul d T G,
    condExp_condExp_of_le (μ := P) (f := L) hg hH,
    condExp_condExp_of_le (μ := P) (f := Y) hg hH,he c]
    with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₂,Pi.add_apply,h₃,h₄,h₅,h₆,Pi.smul_apply,smul_eq_mul,
    condExp_const (hg.trans hH)] at h₁
  change P[Y|G] ω ≤ P[L|G] ω + (B + d * δ)
  change P[T|G] ω ≤ δ at h₇
  linarith only [h₁,mul_le_mul_of_nonneg_left h₇ hd]

theorem condLoss (hH : H ≤ m) (hf : Integrable f P) (hd : 0 ≤ d) (c : ℝ) :
    ∀ᵐ ω ∂P, loss (P[f|H]) d c ω ≤ P[loss f d c|H] ω := by
  have hi := lossInt hf hd c
  have hm : (fun ω => ‖(f - (fun _ : Ω => c)) ω‖) ≤ᵐ[P] loss f d c + fun _ => d := by
    filter_upwards with ω
    rw [Pi.add_apply,Pi.sub_apply,Real.norm_eq_abs]
    exact sub_le_iff_le_add.mp (le_max_left _ _)
  filter_upwards [norm_condExp_le (μ := P) (m := H) (f - (fun _ : Ω => c)),
    condExp_sub hf (integrable_const c) H,condExp_add hi (integrable_const d) H,
    condExp_mono (m := H) (hf.sub (integrable_const c)).norm (hi.add (integrable_const d)) hm,
    condExp_nonneg (μ := P) (m := H) (f := loss f d c)
      (.of_forall fun _ => le_max_right _ _)] with ω h₁ h₂ h₃ h₄ h₅
  have h := h₁.trans h₄
  simp only [h₂,h₃,Pi.add_apply,Pi.sub_apply,condExp_const hH,Real.norm_eq_abs] at h
  exact max_le (sub_le_iff_le_add.mpr h) h₅

def failure (P : Measure Ω) (H : MeasurableSpace Ω) (f : Ω → ℝ) (d : ℝ) :=
  flag {ω | 3*d < |f ω - P[f|H] ω|}

omit [IsFiniteMeasure P] in
theorem failureMeas (hH : H ≤ m) (hm : Measurable f) (d : ℝ) :
    Measurable (failure P H f d) :=
  flagMeas (measurableSet_lt measurable_const
    (hm.sub (stronglyMeasurable_condExp.mono hH).measurable).abs)

theorem initial (hH : H ≤ m) (hf : Integrable f P) (hm : Measurable f) (hd : 0 ≤ d) :
    Dominated P H f ((d/2) • failure P H f d) d 0 := by
  intro c
  have hI := lossInt hf hd c
  have hJ := lossInt (integrable_condExp (μ := P) (f := f) (m := H)) hd c
  have hF : Integrable (failure P H f d) P :=
    Integrable.of_bound (failureMeas hH hm d).aestronglyMeasurable 1 (.of_forall fun ω => by
      unfold failure
      rw [Real.norm_of_nonneg (flagBounds _ _).1]; exact (flagBounds _ _).2)
  have hh : d • failure P H f d ≤ᵐ[P] loss f d c + loss P[f|H] d c := by
    filter_upwards with ω
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    unfold failure flag loss
    simp only [mem_ofPred_eq]
    split
    · linarith only [abs_sub_le (f ω) c (P[f|H] ω),
        abs_sub_comm c (P[f|H] ω),le_max_left (|f ω-c|-d) 0,
        le_max_left (|P[f|H] ω-c|-d) 0,‹3*d < |f ω-P[f|H] ω|›]
    rw [mul_zero]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have ht : StronglyMeasurable[H] (loss P[f|H] d c) := by
    have h : Measurable[H] (P[f|H]) := stronglyMeasurable_condExp.measurable
    let _ : MeasurableSpace Ω := H
    unfold loss
    exact (((h.sub measurable_const).abs.sub measurable_const).sup measurable_const).stronglyMeasurable
  filter_upwards [condExp_mono (m := H) (hF.smul d) (hI.add hJ) hh,
    condExp_add hI hJ H,condExp_smul d (failure P H f d) H,
    condExp_smul (d/2) (failure P H f d) H,condLoss hH hf hd c]
    with ω h₁ h₂ h₃ h₄ h₅
  simp only [h₂,h₃,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    condExp_of_stronglyMeasurable hH ht hJ] at h₁
  rw [h₄,Pi.smul_apply,smul_eq_mul]
  linarith only [h₁,h₅]

end
end SKSharp.Risk
