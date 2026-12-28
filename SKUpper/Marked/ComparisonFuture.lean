module
public import SKUpper.Definitions.Physical
public import QuantitativeFollowup.FollowupCavityScalarCovarianceReduction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Set Filter MeasureTheory QuantitativeFollowup FourPapersCommon
open scoped Topology

namespace SKUpper

theorem nativeScalarStrictFutureSquare (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) :
    let F := fun (r z : Level) ω => if r < z then cavityScalarFutureSquare β μ r z ω else 0
    Measurable (fun u : Level × Level × Paper.BrownianSample => F u.1 u.2.1 u.2.2) ∧
    (∀ r z ω, F r z ω ∈ Icc (0 : ℝ) 1 ∧ (z ≤ r → F r z ω = 0)) ∧
    ∀ r z : Level, r < z →
      Paper.canonicalBrownianMeasure[(fun ω => FRSB.M β μ z ω ^ 2) |
        Paper.canonicalBrownianFiltration (r : ℝ).toNNReal] =ᵐ[Paper.canonicalBrownianMeasure] F r z := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply Measurable.ite (measurableSet_lt
      (f := fun u : Level × Level × Paper.BrownianSample => u.1)
      (g := fun u => u.2.1) measurable_fst (measurable_fst.comp measurable_snd))
    · exact (measurable_cavityScalarFutureSquare β μ).comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
    · exact measurable_const
  · intro r z ω
    by_cases h : r < z
    · exact ⟨by simpa only [ite_eq_left h] using cavityScalarFutureSquare_mem_unit β μ r z ω,
        fun hn => (h.not_ge hn).elim⟩
    · simp [h]
  · intro r z hrz
    convert cavityScalarFutureSquare_condExp β hβ μ r z hrz.le using 1
    funext ω
    simp [hrz]

theorem nativeRestStrictFutureSquare {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (a : ℝ) :
    let P := anisotropicMeasureSampleLaw D μ a
    let F := fun (r z : Level) ω => if r < z then cavityRestFutureSquare D μ r z ω else 0
    Measurable (fun u : Level × Level × AnisotropicDisorderBrownianSample n => F u.1 u.2.1 u.2.2) ∧
    (∀ r z ω, F r z ω ∈ Icc (0 : ℝ) 1 ∧ (z ≤ r → F r z ω = 0)) ∧
    ∀ r z : Level, r < z →
      P[cavityRestSelfOverlap D μ z | anisotropicBrownianFiltration n (r : ℝ).toNNReal]
        =ᵐ[P] F r z := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_lt
      (f := fun u : Level × Level × AnisotropicDisorderBrownianSample n => u.1)
      (g := fun u => u.2.1) measurable_fst (measurable_fst.comp measurable_snd))
      (measurable_cavityRestFutureSquare D μ) measurable_const
  · intro r z ω
    by_cases h : r < z
    · exact ⟨by simpa only [ite_eq_left h] using cavityRestFutureSquare_mem_unit D μ r z ω,
        fun hn => (h.not_ge hn).elim⟩
    · simp [h]
  · intro r z hrz
    convert cavityRestFutureSquare_condExp D μ a r z hrz.le using 1
    funext ω
    simp [hrz]

theorem condExp_of_rightLimitKernel {Ω : Type} [full : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {past : MeasurableSpace Ω} (hpast : past ≤ full)
    (later : ℕ → MeasurableSpace Ω) (hlater : ∀ n, later n ≤ full)
    (hle : ∀ n, past ≤ later n) (Y V : Ω → ℝ) (Vn : ℕ → Ω → ℝ)
    (hY : Integrable Y P) (hV : Integrable V P) (hVmeas : AEStronglyMeasurable[past] V P)
    (hmeas : ∀ n, AEStronglyMeasurable[full] (Vn n) P)
    (hcond : ∀ n, Vn n =ᵐ[P] P[Y | later n])
    (C : ℝ) (hb : ∀ n, ∀ᵐ x ∂P, ‖Vn n x‖ ≤ C)
    (hlim : ∀ᵐ x ∂P, Tendsto (fun n => Vn n x) atTop (𝓝 (V x))) :
    V =ᵐ[P] P[Y | past] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hpast hY (fun s _ _ => hV.integrableOn)
    ?_ hVmeas
  intro s hs _
  have hset : ∀ n, (∫ x in s, Vn n x ∂P) = ∫ x in s, Y x ∂P := by
    intro n
    calc
      (∫ x in s, Vn n x ∂P) = ∫ x in s, P[Y | later n] x ∂P :=
        integral_congr_ae (ae_restrict_of_ae (hcond n))
      _ = _ := setIntegral_condExp (hlater n) hY (hle n s hs)
  have hlim' : Tendsto (fun n => ∫ x in s, Vn n x ∂P) atTop (𝓝 (∫ x in s, V x ∂P)) :=
    tendsto_integral_of_dominated_convergence (μ := P.restrict s) (fun _ => C)
      (fun n => (hmeas n).mono_measure Measure.restrict_le_self) (integrable_const C)
      (fun n => ae_restrict_of_ae (hb n)) (ae_restrict_of_ae hlim)
  simp_rw [hset] at hlim'
  exact tendsto_nhds_unique tendsto_const_nhds hlim' |>.symm

end SKUpper
