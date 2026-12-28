module
public import MovingPhysical

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open scoped Topology NNReal
variable {L : StieltjesFunction Level} {ν : Measure Level} [IsFiniteMeasure ν]
  {B : ℝ} {a f : Level → ℝ}

lemma bot_lim (f : Level → ℝ) : Tendsto f atBot (𝓝 (f ⊥)) :=
  (tendsto_atBot_pure f).mono_right (pure_le_nhds _)

lemma top_lim (f : Level → ℝ) : Tendsto f atTop (𝓝 (f ⊤)) :=
  (tendsto_atTop_pure f).mono_right (pure_le_nhds _)

scoped instance stFinite (L : StieltjesFunction Level) : IsFiniteMeasure L.measure :=
  L.isFiniteMeasure (bot_lim _) (top_lim _)

lemma variation_mass (L : StieltjesFunction Level) :
    L.measure.real univ = L ⊤ - L ⊥ := by
  rw [Measure.real,L.measure_univ (bot_lim _) (top_lim _),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (L.mono bot_le))]

structure Change (L : StieltjesFunction Level) (B : ℝ) (a : Level → ℝ) : Prop where
  pos : 0 ≤ B
  size : ∀ x, |a x| ≤ B
  inc : ∀ x y, x ≤ y → |a y-a x| ≤ B*(L y-L x)

namespace Change

theorem right (h : Change L B a) (x : Level) : ContinuousWithinAt a (Ici x) x := by
  have h₀ : Tendsto (fun y => B*(L y-L x)) (𝓝[≥] x) (𝓝 0) := by
    simpa using ((L.right_continuous x).tendsto.sub_const (L x)).const_mul B
  have h₁ := tendsto_const_nhds (x := a x) (f := 𝓝[≥] x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using h₁.sub h₀ : Tendsto (fun y => a x-B*(L y-L x)) _ (𝓝 (a x)))
    (by simpa using h₁.add h₀ : Tendsto (fun y => a x+B*(L y-L x)) _ (𝓝 (a x))) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    linarith only [(abs_le.mp (h.inc x y hy)).1]
  filter_upwards [self_mem_nhdsWithin] with y hy
  linarith only [(abs_le.mp (h.inc x y hy)).2]

def rising (h : Change L B a) : StieltjesFunction Level where
  toFun x := B*L x + a x
  mono' x y hxy := by linarith only [(abs_le.mp (h.inc x y hxy)).1]
  right_continuous' x := ((L.right_continuous x).const_mul B).add (h.right x)

def falling (h : Change L B a) : StieltjesFunction Level where
  toFun x := B*L x - a x
  mono' x y hxy := by linarith only [(abs_le.mp (h.inc x y hxy)).2]
  right_continuous' x := ((L.right_continuous x).const_mul B).sub (h.right x)

def twice (h : Change L B a) : ℝ≥0 := ⟨2*B, mul_nonneg (by norm_num) h.pos⟩

theorem total (h : Change L B a) :
    h.rising.measure + h.falling.measure =
      h.twice • L.measure := by
  rw [← StieltjesFunction.measure_add,← StieltjesFunction.measure_smul]
  congr 1
  ext x
  change B*L x+a x+(B*L x-a x) = 2*B*L x
  ring

theorem measurable (h : Change L B a) : Measurable a := by
  have he : a = fun x => h.rising x - B*L x := by
    ext x
    change _ = B*L x+a x-B*L x
    ring
  rw [he]
  exact h.rising.mono.measurable.sub (L.mono.measurable.const_mul B)

end Change

end
end SKSharp.Moving
