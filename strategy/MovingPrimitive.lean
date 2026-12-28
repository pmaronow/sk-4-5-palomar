module
public import MovingBound
public import ScorePath

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {ν : Measure Level} [IsFiniteMeasure ν] {a b : ℝ}

def below (a : ℝ) : Set Level := {q | (q:ℝ) ≤ a}
def span (a b : ℝ) := below b \ below a

lemma meas_below (a : ℝ) : MeasurableSet (below a) :=
  measurableSet_le continuous_subtype_val.measurable measurable_const

lemma span_meas (a b : ℝ) : MeasurableSet (span a b) :=
  (meas_below _).diff (meas_below _)

def primitive (ν : Measure Level) (f : Level → ℝ) (a : ℝ) := ∫ z in below a, f z ∂ν

omit [IsFiniteMeasure ν] in
lemma increment {f : Level → ℝ} (hi : Integrable f ν) (hab : a ≤ b) :
    primitive ν f b - primitive ν f a = ∫ z in span a b, f z ∂ν :=
  (setIntegral_sdiff (meas_below a) hi.integrableOn (fun _ h => le_trans h hab)).symm

def reach (ν : Measure Level) (a : ℝ) := a + 16*ν.real (below a)

lemma reach_strict (ν : Measure Level) [IsFiniteMeasure ν] : StrictMono (reach ν) := by
  intro x y hxy
  exact add_lt_add_of_lt_of_le hxy (mul_le_mul_of_nonneg_left
    (measureReal_mono (show below x ⊆ below y from fun _ h => le_trans h hxy.le)) (by norm_num))

lemma reach_diff (ν : Measure Level) [IsFiniteMeasure ν] (hab : a ≤ b) :
    reach ν b - reach ν a = (b-a)+16*ν.real (span a b) := by
  have he := increment (integrable_const (μ:=ν) (1:ℝ)) hab
  simp only [primitive,setIntegral_const,smul_eq_mul,mul_one] at he
  unfold reach
  linarith only [he]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Level → Ω → ℝ} {Q : Level → ℝ}

def curve (ν : Measure Level) (Y : Level → Ω → ℝ) (a : ℝ) (ω : Ω) :=
  primitive ν (fun z => Y z ω) a

structure Control (P : Measure Ω) (ν : Measure Level) (Y : Level → Ω → ℝ)
    (Q : Level → ℝ) : Prop where
  mass : ν.real univ ≤ 1
  measurable : Measurable (Function.uncurry Y)
  bounded : ∀ z ω, |Y z ω| ≤ 4
  integrable : Integrable Q ν
  nonneg : ∀ z, 0 ≤ Q z
  test : ∀ s : Set Level,
    (∫ ω, (∫ z in s, Y z ω ∂ν)^2 ∂P) ≤ ∫ z in s, Q z ∂ν

namespace Control

lemma path_int (h : Control P ν Y Q) (ω : Ω) :
    Integrable (fun z => Y z ω) ν := by
  have hm : Measurable (fun z => Y z ω) :=
    h.measurable.comp (measurable_id.prodMk (measurable_const (a := ω)))
  exact Integrable.of_bound hm.aestronglyMeasurable 4
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (h.bounded z ω))

omit [IsFiniteMeasure ν] in
lemma curve_meas (h : Control P ν Y Q) [SFinite ν] (a : ℝ) :
    Measurable (curve ν Y a) :=
  (h.measurable.stronglyMeasurable.integral_prod_left' (μ := ν.restrict (below a))).measurable

theorem toCurve (h : Control P ν Y Q) :
    Curve P (curve ν Y) (reach ν) (primitive ν Q) := by
  refine ⟨reach_strict ν,?_,?_,?_⟩
  · intro x y hxy
    exact sub_nonneg.mp ((integral_nonneg h.nonneg).trans_eq (increment h.integrable hxy).symm)
  · intro x y hxy
    refine ⟨sub_pos.mpr (reach_strict ν hxy),
      ((h.curve_meas y).sub (h.curve_meas x) |>.pow_const 2).aestronglyMeasurable,?_⟩
    refine .of_forall fun ω => ⟨sq_nonneg _,?_⟩
    rw [curve,curve,increment (h.path_int ω) hxy.le,reach_diff ν hxy.le]
    have h₁ : ν.real (span x y) ≤ 1 := (measureReal_mono (subset_univ _)).trans h.mass
    have he : |∫ z in span x y, Y z ω ∂ν| ≤ ν.real (span x y)*4 := by
      refine abs_integral_le_integral_abs.trans ?_
      have hb := integral_mono ((h.path_int ω).abs.integrableOn (s := span x y))
        (integrable_const (4:ℝ)) (fun z => h.bounded z ω)
      rwa [setIntegral_const,smul_eq_mul] at hb
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
    have hl := mul_le_of_le_one_right (measureReal_nonneg (μ := ν) (s := span x y)) h₁
    linarith only [hl,hxy]
  intro x y hxy
  simp_rw [curve,increment (h.path_int _) hxy.le,increment h.integrable hxy.le]
  exact h.test _

end Control

end
end SKSharp.Moving
