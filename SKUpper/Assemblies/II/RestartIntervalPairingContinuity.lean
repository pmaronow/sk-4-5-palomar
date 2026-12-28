module
public import SKUpper.Statements.II.RestartInnovationParts
public import FourPapersCommon.L2CauchySchwarz
public import QuantitativePaper.VectorBrownianMoments

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set FourPapersCommon QuantitativePaper
open scoped ENNReal NNReal Topology

namespace SKUpper

theorem tendsto_setIntegral_mul_wiener_increment {Ω τ : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (Y : Ω → ℝ) (W : τ → Ω → ℝ)
    (hY : MemLp Y 2 P) (hW : ∀ t, MemLp (W t) 2 P)
    (F : Filter τ) (s b : τ)
    (hvar : Tendsto (fun t => ∫ ω, (W t ω - W s ω)^2 ∂P) F (𝓝 0)) :
    Tendsto (fun t => ∫ ω in A, Y ω * (W b ω - W t ω) ∂P) F
      (𝓝 (∫ ω in A, Y ω * (W b ω - W s ω) ∂P)) := by
  let Q := P.restrict A
  let C := ∫ ω, Y ω ^ 2 ∂Q
  let V (t : τ) := ∫ ω, (W t ω - W s ω)^2 ∂P
  have hYQ : MemLp Y 2 Q := hY.mono_measure Measure.restrict_le_self
  have hprod (t : τ) : Integrable (fun ω => Y ω * (W b ω - W t ω)) Q :=
    hYQ.integrable_mul (((hW b).sub (hW t)).mono_measure Measure.restrict_le_self)
  have he (t : τ) :
      ‖(∫ ω, Y ω * (W b ω - W t ω) ∂Q) - (∫ ω, Y ω * (W b ω - W s ω) ∂Q)‖ ≤
        Real.sqrt (C * V t) := by
    have hD : MemLp (fun ω => W s ω - W t ω) 2 P := (hW s).sub (hW t)
    have hDQ : MemLp (fun ω => W s ω - W t ω) 2 Q := hD.mono_measure Measure.restrict_le_self
    have hV : (∫ ω, (W s ω - W t ω)^2 ∂Q) ≤ V t := by
      have hswap (ω : Ω) : (W s ω - W t ω)^2 = (W t ω - W s ω)^2 := by ring
      simp_rw [hswap]
      exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _)
        ((hW t).sub (hW s)).integrable_sq
    rw [← integral_sub (hprod t) (hprod s), Real.norm_eq_abs]
    have hswap (ω : Ω) :
        Y ω * (W b ω - W t ω) - Y ω * (W b ω - W s ω) =
          Y ω * (W s ω - W t ω) := by ring
    simp_rw [hswap]
    exact integral_mul_abs_le_sqrt_moment_bounds Y (fun ω => W s ω - W t ω)
      hYQ hDQ C (V t) le_rfl hV
  have hlim : Tendsto (fun t => Real.sqrt (C * V t)) F (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := C)).mul hvar).sqrt
    simpa only [mul_zero, Real.sqrt_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) he hlim

theorem hasLaw_fieldIncrementLaw_coordinate (n : ℕ) (v : ℝ≥0) (i : Fin n) :
    HasLaw (fun x : Field n => x i) (gaussianReal 0 v) (fieldIncrementLaw n v) := by
  let L : Field n →L[ℝ] ℝ := PiLp.proj _ _ i
  have hm : Measurable (fun x : Field n => x i) := L.continuous.measurable
  refine ⟨hm.aemeasurable, ?_⟩
  rw [fieldIncrementLaw_eq_pi, Measure.map_map hm (WithLp.measurable_toLp 2 _)]
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v) i).map_eq

theorem innovation_coord_increment_square {D : Trial} {Ω : Type} [MeasurableSpace Ω]
    (X : ElapsedExperiment D Ω) (a : Level)
    (hW : ∀ q r : Level, a ≤ q → q ≤ r →
      HasLaw (fun ω => X.innovation a r ω - X.innovation a q ω)
        (fieldIncrementLaw D.N ((r : ℝ).toNNReal - (q : ℝ).toNNReal))
        (X.law : Measure Ω).completion)
    {q r : Level} (haq : a ≤ q) (hqr : q ≤ r) (i : Fin D.N) :
    (∫ ω, (X.innovation a r ω i - X.innovation a q ω i)^2
      ∂(X.law : Measure Ω).completion) = (r : ℝ) - (q : ℝ) := by
  have h := (hasLaw_fieldIncrementLaw_coordinate _ _ i).comp (hW q r haq hqr)
  have he := h.integral_comp (by fun_prop : AEStronglyMeasurable (fun z : ℝ => z^2) _)
  change (∫ ω, (X.innovation a r ω i - X.innovation a q ω i)^2
    ∂(X.law : Measure Ω).completion) = ∫ z : ℝ, z^2 ∂gaussianReal 0 _ at he
  rw [he, FRSB.integral_square_centered_gaussian,
    NNReal.coe_sub (Real.toNNReal_le_toNNReal hqr),
    Real.coe_toNNReal _ r.property.1, Real.coe_toNNReal _ q.property.1]

end SKUpper
