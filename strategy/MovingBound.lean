module
public import MovingCurve
public import MovingDecay

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
  {H : T → Ω → ℝ} {Z : Ω → ℝ} {t : T → ℝ} {a b c L K C E : ℝ}
variable {F : ℝ → Ω → ℝ} {R M : ℝ → ℝ}

def rough (C L E : ℝ) (R : ℝ → ℝ) (v : ℝ) := (C+L+E) * R v
def fine (C L E : ℝ) (R M : ℝ → ℝ) (v : ℝ) := 5*((C+L)*M v+E*R v)

theorem Curve.base (d : Curve P F R M) (h : Weight P χ H C E)
    (m : Delay.Marginal χ t L) (ht : Measurable t) (hab : a < b) :
    Majorant χ (moving P H F t a b) (√(b-a)*(rough C L E R b - rough C L E R a)) := by
  have hR := sub_pos.mpr (d.bound hab)
  have hz : Delay.Mark P (fun _ => R b-R a) (R b-R a) :=
    ⟨hR,aestronglyMeasurable_const,.of_forall fun _ => ⟨hR.le,le_rfl⟩⟩
  have hi := h.restrict m ht hab hz
  rw [integral_const,probReal_univ,one_smul] at hi
  refine (hi.mono ?_).enlarge (le_of_eq ?_)
  · filter_upwards [h.bounded] with z hh
    unfold moving
    by_cases he : z ∈ t ⁻¹' Ioc a b
    · rw [Set.indicator_of_mem he,Set.indicator_of_mem he]
      exact d.uniform hh.1 hh.2 he.1 he.2
    rw [Set.indicator_of_notMem he,Set.indicator_of_notMem he]
  unfold rough
  ring

theorem Curve.cross (d : Curve P F R M) (h : Weight P χ H C E)
    (m : Delay.Marginal χ t L) (ht : Measurable t) (hab : a < b) (hbc : b < c) :
    Majorant χ (fun z => 5*(t ⁻¹' Ioc b c).indicator (square P H F a b) z)
      (√(c-a)*(fine C L E R M c - fine C L E R M a)) := by
  have hi := (h.restrict m ht hbc (d.mark hab)).scale (by norm_num : (0:ℝ) ≤ 5)
  refine hi.enlarge ?_
  have hc := add_nonneg h.main m.bound
  have hr := sub_nonneg.mpr (d.bound hab).le
  have hp := (d.mark hab).nonneg
  have hq := (d.second hab).trans (sub_le_sub_right (d.mean hbc.le) _)
  have hx := add_le_add (mul_le_mul_of_nonneg_left hq hc)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (d.bound hbc).le (R a)) h.error)
  have hu := mul_le_mul (Real.sqrt_le_sqrt (sub_le_sub_left hab.le c)) hx
    (add_nonneg (mul_nonneg hc hp) (mul_nonneg h.error hr)) (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_
  unfold fine
  ring

theorem Curve.price (d : Curve P F R M) (h : Weight P χ H C E)
    (m : Delay.Marginal χ t L) (ht : Measurable t) (hab : a < b)
    {ε : ℝ} (hε : 0 < ε) :
    Majorant χ (moving P H F t a b)
      (50*√(b-a)*((C+L)*(M b-M a)+E*(R b-R a))+ε) := by
  have hc := add_nonneg h.main m.bound
  have hr : Monotone (rough C L E R) :=
    fun _ _ he => mul_le_mul_of_nonneg_left (d.bound.monotone he) (add_nonneg hc h.error)
  have hm : Monotone (fine C L E R M) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (d.mean hxy) hc)
      (mul_le_mul_of_nonneg_left (d.bound.monotone hxy) h.error)) (by norm_num)
  rw [show 50*√(b-a)*((C+L)*(M b-M a)+E*(R b-R a)) =
    10*√(b-a)*(fine C L E R M b-fine C L E R M a) by unfold fine; ring]
  refine contract (P := fun u v x => Majorant χ (moving P H F t u v) x)
    hr hm (fun _ _ _ _ _ hf hl => hf.enlarge hl) (fun _ _ => d.base h m ht)
    ?_ hab hε
  intro u v w x y huv hvw hx hy
  have hg := ((hx.add hy).scale (by norm_num : (0:ℝ) ≤ 5/4)).add (d.cross h m ht huv hvw)
  refine hg.mono ?_
  filter_upwards [h.bounded] with z hz
  exact d.step hz.1 hz.2 t huv hvw

end
end SKSharp.Moving
