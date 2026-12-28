module
public import SKUpper.MarkedAdapters.ClockFiniteEntryOnMeshV5
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
public import SKUpper.Marked.Normalization
import all SKUpper.MarkedAdapters.ClockVarianceCovariance
import all SKUpper.MarkedAdapters.CompensatingClockPotentialV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativePaper
open scoped Topology

namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked SKUpper.Marked.ClockRetained

open private clockRow_annealed_le from SKUpper.MarkedAdapters.ClockVarianceCovariance
open private compensatingOnlyRow_zero_incidentVariance compensatingClockEntryScore_norm_le
  from SKUpper.MarkedAdapters.CompensatingClockPotentialV4
open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

set_option maxHeartbeats 1600000

theorem roundedClockOnlyRoot_hasDerivAt (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) {k : ℕ} (H : HistoryTree k)
    (ζ : SourceParameters) (color : Fin 2) (j : ℕ)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    let M := sourceMesh H.original
    let R := fun t => M.row (compensatingOnlyRow D ζ color t) j
    HasDerivAt (fun t => rootNormalizer (R t))
      (rootNormalizer (R x) * (D.s *
        ∫ g, compensatingClockEntryScore D (R x) color g 0 0 ∂rowRoot (R x))) x := by
  intro M R
  let m := (D.N-1)+2
  let U := fun (t : ℝ) (g : Couplings m) => rowPotential (R t) g 0 0
  let dU := fun t g => compensatingClockEntryScore D (R t) color g 0 0
  let E := fun t g => Real.exp (D.s * U t g)
  let dE := fun t g => E t g * (D.s * dU t g)
  let P := couplingLaw m
  have hR (t : ℝ) : AdmissibleRow (R t) :=
    admissible_rounded _ (PartialVarianceDirection.clock.admissible D K tag dom ζ color t) M j
  have hU (g : Couplings m) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      HasDerivAt (fun v => U v g) (dU t g) t := by
    rcases (incidentVariance_nonneg D).eq_or_lt with hα | hα
    · have hf : (fun v => U v g) = fun _ => rowPotential (M.row (twoProbeRow D ζ) j) g 0 0 := by
        funext v
        simp only [U,R,compensatingOnlyRow_zero_incidentVariance D hα.symm ζ color v]
      rw [hf]
      simp only [dU,compensatingClockEntryScore, ← hα, neg_zero, zero_div, zero_mul]
      exact hasDerivAt_const _ _
    have h0 : (0 : Level) ∈ range (fun p : Fin (H.original.depth+1) => H.original.level p.val) :=
      ⟨⟨H.original.depth, Nat.lt_succ_self _⟩, H.original.schedule.2.2⟩
    exact (finiteClockEntryHeat_onRetainedMeshV5 D K tag dom ζ color g 0 0 hα M h0 j).2 t ht
  have hd (t : ℝ) (ht : t ∈ Ioo 0 1) (g : Couplings m) :
      HasDerivWithinAt (fun v => E v g) (dE t g) (Ioo 0 1) t :=
    (((hU g t ht).const_mul D.s).exp).hasDerivWithinAt
  have hEm (t : ℝ) : Measurable (E t) := by
    have hUmeas : Measurable (U t) := (measurable_rowPotential (R t) (hR t)).comp
        (f := fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ)))
        (measurable_id.prodMk measurable_const)
    exact (measurable_const.mul hUmeas).exp
  have hdm (t : ℝ) (ht : t ∈ Ioo 0 1) : Measurable (dE t) := by
    let l := 𝓝[Ioo (0 : ℝ) 1 \ {t}] t
    have : l.NeBot := by
      dsimp [l]
      rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
      exact isOpen_Ioo.uniqueDiffOn t ht
    have hs (v : ℝ) : Measurable (fun g => slope (fun u => E u g) t v) := by
      simp only [slope_def_field]
      exact ((hEm v).sub (hEm t)).div_const _
    exact measurable_of_tendsto_metrizable' l hs <|
      tendsto_pi_nhds.mpr fun g => hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht g)
  let B₀ := fun g => Real.exp (D.s * rowAnnealedTail (R 0) g 0 0)
  let B₁ := Real.exp (D.s * Classical.choice (inferInstance : Nonempty ℝ))
  let B := fun g => B₀ g + B₁
  let C := |-incidentVariance D / 2| * 4
  have hB : Integrable B P :=
    (rowAnnealed_root_integrable (R 0) (fun i => ((hR 0).2.2.2 i).2.1)
      (D.floorRange.2.trans (by norm_num))).add (integrable_const _)
  have hEe (t : ℝ) (ht : t ∈ Ioo 0 1) (g : Couplings m) : E t g ≤ B g := by
    have hcap := rowPotential_root_cap (R t) g (rowAnnealedTail (R 0) g 0 0) fun p =>
      (gridPotential_root_annealed_bound (R t) (fun i => ((hR t).2.2.2 i).2.1) g p).trans
        (clockRow_annealed_le D ζ color (Ioo_subset_Icc_self ht) g)
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcap D.floorRange.1.le)
    rcases le_total (rowAnnealedTail (R 0) g 0 0)
        (Classical.choice (inferInstance : Nonempty ℝ)) with h | h
    · rw [max_eq_right h] at he
      exact he.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [max_eq_left h] at he
      exact he.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hdiff := hasDerivWithinAt_integral_of_uniform_derivative
    (P := P) E dE (fun g => B g * (D.s * C)) (Ioo 0 1) (convex_Ioo 0 1) x hx
    (fun t _ => (hEm t).aestronglyMeasurable) (rootTilt m (R x) (hR x))
    (fun t ht => (hdm t ht).aestronglyMeasurable) (hB.mul_const _)
    (Eventually.of_forall fun g t ht => by
      rw [show dE t g = E t g * (D.s * dU t g) from rfl, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg D.floorRange.1.le]
      exact mul_le_mul (hEe t ht g)
        (mul_le_mul_of_nonneg_left
          (compensatingClockEntryScore_norm_le D (R t) (hR t) color g 0 0) D.floorRange.1.le)
        (mul_nonneg D.floorRange.1.le (norm_nonneg _))
        (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    (Eventually.of_forall fun g t ht => hd t ht g)
  have hZ : rootNormalizer (R x) ≠ 0 := (rootNormalizer_pos (R x) (rootTilt m (R x) (hR x))).ne'
  refine (hdiff.hasDerivAt (isOpen_Ioo.mem_nhds hx)).congr_deriv ?_
  change (∫ g, dE x g ∂P) =
    rootNormalizer (R x) * (D.s * ∫ g, dU x g ∂P.tilted (fun y => D.s * U x y))
  rw [integral_tilted, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  change E x g * (D.s * dU x g) =
    rootNormalizer (R x) * (D.s * ((E x g / rootNormalizer (R x)) * dU x g))
  field_simp [hZ]

end SKUpper.Route.MarkedHeat
