module
public import SKUpper.Assemblies.II.RestartConditionalProductLimit
public import SKUpper.Statements.II.RestartStrictFuturePairingsV3

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory QuantitativePaper Set
open scoped ENNReal Topology

namespace SKUpper

theorem tendsto_setIntegral_covariance_of_probability_limits
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (A : Set Ω) (c : ℝ) (p q r : Ω → ℝ) (pn qn rn : ℕ → Ω → ℝ)
    (hp : MemLp p 2 P) (hq : MemLp q 2 P) (hr : MemLp r 2 P)
    (hpn : ∀ n, MemLp (pn n) 2 P) (hqn : ∀ n, MemLp (qn n) 2 P)
    (hrn : ∀ n, MemLp (rn n) 2 P)
    (hbd : ∀ n, ∀ᵐ x ∂P, ‖pn n x‖ ≤ 1)
    (hlimp : Tendsto (fun n => ∫ x, (pn n x - p x)^2 ∂P) atTop (𝓝 0))
    (hlimq : Tendsto (fun n => ∫ x, (qn n x - q x)^2 ∂P) atTop (𝓝 0))
    (hlimr : Tendsto (fun n => ∫ x, (rn n x - r x)^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in A, c * (rn n x - pn n x * qn n x) ∂P) atTop
      (𝓝 (∫ x in A, c * (r x - p x * q x) ∂P)) := by
  have hir := tendsto_setIntegral_mul_of_integral_sq_sub_tendsto_zero P A (fun _ => 1) r rn
    (memLp_const _) hr hrn hlimr
  simp only [one_mul] at hir
  have hmul := tendsto_setIntegral_mul_of_two_integral_sq_sub_limits P A p q pn qn
    hp hq hpn hqn hbd hlimp hlimq
  have integralSplit (u v w : Ω → ℝ) (hu : MemLp u 2 P) (hv : MemLp v 2 P)
      (hw : MemLp w 2 P) :
      (∫ x in A, c * (w x - u x * v x) ∂P) =
        c * ((∫ x in A, w x ∂P) - ∫ x in A, u x * v x ∂P) := by
    let P' := P.restrict A
    have hi : Integrable (fun x => u x * v x) P' :=
      (hu.integrable_mul hv).restrict
    have hi' : Integrable w P' := (hw.integrable one_le_two).restrict
    rw [integral_const_mul, integral_sub hi' hi]
  simp_rw [integralSplit _ _ _ (hpn _) (hqn _) (hrn _)]
  rw [integralSplit p q r hp hq hr]
  exact tendsto_const_nhds.mul (hir.sub hmul)

section ActualCovariance

variable {D : Trial} {Ω : Type} [m : MeasurableSpace Ω] (X : ElapsedExperiment D Ω)

def restartPositiveSpin (i : Fin D.N) (_ : Ω) (σ : Configuration D.N) : Bool := σ i

def restartSelectedPositiveSpin (E : Ω → Configuration D.N → Bool) (i : Fin D.N)
    (ω : Ω) (σ : Configuration D.N) : Bool := E ω σ && σ i

theorem event_restartPositiveSpin (i : Fin D.N) : X.Event (restartPositiveSpin i) := by
  intro σ
  exact measurable_const

theorem event_restartSelectedPositiveSpin (E : Ω → Configuration D.N → Bool)
    (hE : X.Event E) (i : Fin D.N) : X.Event (restartSelectedPositiveSpin E i) := by
  intro σ
  exact (measurable_of_finite (fun x : Bool => x && σ i)).comp (hE σ)

private theorem eventIndicator_integrable_completed {a : Level} (hX : X.IsCompatible a)
    {E : Ω → Configuration D.N → Bool} (hE : X.Event E) :
    Integrable (X.eventIndicator E) (X.law : Measure Ω).completion := by
  let Q := (X.law : Measure Ω).completion
  let : IsProbabilityMeasure Q := ⟨X.law.prop.measure_univ⟩
  have hsel : Measurable (Function.uncurry E) :=
    measurable_from_prod_countable_left fun σ => (hE σ).mono hX.2.2.2.1 le_rfl
  have hM : Measurable (X.eventIndicator E) :=
    (measurable_of_finite (fun x : Bool => if x then (1 : ℝ) else 0)).comp
      (hsel.comp (measurable_id.prodMk hX.1.snd))
  refine (integrable_const (μ := Q) (1 : ℝ)).mono'
      hM.nullMeasurable.measurable'.aestronglyMeasurable (.of_forall fun ω => ?_)
  unfold ElapsedExperiment.eventIndicator
  split <;> norm_num

set_option maxHeartbeats 450000 in

theorem restart_eventCovariance_eq_probability_covariance {a q : Level}
    (hX : X.IsCompatible a) {E : Ω → Configuration D.N → Bool} (hE : X.Event E)
    (hle : X.past a q ≤ NullMeasurableSpace.instMeasurableSpace
      (μ := (X.law : Measure Ω))) (i : Fin D.N) :
    X.eventCovariance a q E i =ᵐ[(X.law : Measure Ω)]
      fun ω => (2 / Real.sqrt D.N) *
        (X.project a q (X.eventIndicator (restartSelectedPositiveSpin E i)) ω -
          X.project a q (X.eventIndicator E) ω *
            X.project a q (X.eventIndicator (restartPositiveSpin i)) ω) := by
  let Q := (X.law : Measure Ω).completion
  let : IsFiniteMeasure Q := ⟨show (X.law : Measure Ω) univ < ⊤ from measure_lt_top _ _⟩
  let s := (Real.sqrt D.N)⁻¹
  let U := X.eventIndicator E
  let V := X.eventIndicator (restartPositiveSpin i)
  let UV := X.eventIndicator (restartSelectedPositiveSpin E i)
  have hU : Integrable U Q := eventIndicator_integrable_completed X hX hE
  have hV : Integrable V Q := eventIndicator_integrable_completed X hX (event_restartPositiveSpin X i)
  have hUV : Integrable UV Q :=
    eventIndicator_integrable_completed X hX (event_restartSelectedPositiveSpin X E hE i)
  have hSpin : X.spinCoordinate i = fun ω => (2 * s) * V ω - s := by
    funext ω
    unfold ElapsedExperiment.spinCoordinate Paper.spinSign
    cases h : (X.sample ω).2 i <;>
      simp [V, restartPositiveSpin, ElapsedExperiment.eventIndicator, h, s, div_eq_mul_inv] <;> ring
  have hEV : (fun ω => U ω * X.spinCoordinate i ω) = fun ω => (2 * s) * UV ω - s * U ω := by
    funext ω
    rw [hSpin]
    cases h : (X.sample ω).2 i <;> cases hh : E ω (X.sample ω).2 <;>
      simp [V, U, UV, restartPositiveSpin, restartSelectedPositiveSpin,
        ElapsedExperiment.eventIndicator, h, hh] <;> ring
  have hs1 :
      X.project a q (X.spinCoordinate i) =ᵐ[Q] fun ω => (2 * s) * X.project a q V ω - s := by
    rw [hSpin]
    change Q[(fun ω => (2 * s) * V ω - s) | X.past a q] =ᵐ[Q] _
    refine (condExp_sub ((hV.const_mul _) : Integrable (fun ω => (2 * s) * V ω) Q)
      (integrable_const (μ := Q) s) (X.past a q)).trans ?_
    have hsm := condExp_smul (μ := Q) (2 * s) V (X.past a q)
    have hc : Q[(fun _ : NullMeasurableSpace Ω (X.law : Measure Ω) => s) | X.past a q] =ᵐ[Q]
        (fun _ => s) :=
      Filter.EventuallyEq.of_eq (condExp_const (μ := Q) hle s)
    filter_upwards [hsm, hc] with ω hω hcω
    exact congrArg₂ (· - ·) hω hcω
  have hs2 :
      X.project a q (fun ω => U ω * X.spinCoordinate i ω) =ᵐ[Q]
        fun ω => (2 * s) * X.project a q UV ω - s * X.project a q U ω := by
    rw [hEV]
    change Q[(fun ω => (2 * s) * UV ω - s * U ω) | X.past a q] =ᵐ[Q] _
    refine (condExp_sub (hUV.const_mul _) (hU.const_mul _) (X.past a q)).trans ?_
    have hsm₁ := condExp_smul (μ := Q) (2 * s) UV (X.past a q)
    have hsm₂ := condExp_smul (μ := Q) s U (X.past a q)
    filter_upwards [hsm₁, hsm₂] with ω hω₁ hω₂
    exact congrArg₂ (· - ·) hω₁ hω₂
  change _ =ᵐ[Q] _
  filter_upwards [hs1, hs2] with ω hω₁ hω₂
  change X.project a q (fun ω => U ω * X.spinCoordinate i ω) ω -
    X.project a q U ω * X.project a q (X.spinCoordinate i) ω = _
  rw [hω₁, hω₂]
  change _ = (2 / Real.sqrt D.N) * (X.project a q UV ω - X.project a q U ω * X.project a q V ω)
  rw [div_eq_mul_inv]
  change _ = (2 * s) * _
  ring

end ActualCovariance
end SKUpper
