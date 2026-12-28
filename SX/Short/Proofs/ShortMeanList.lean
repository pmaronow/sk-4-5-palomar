module
public import SX.Short.Statements.Readout

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKUpper
open scoped ENNReal

private theorem sched_le_volume (ζ : Measure SKUpper.Level) (r A : ℝ) (d j : ℕ) :
    SKSharp.UpperFlank.scheduledRankLaw ζ r A d j ≤ volume := by
  unfold SKSharp.UpperFlank.scheduledRankLaw
  exact Measure.restrict_le_self

private theorem span_of_eq (D : SKUpper.Trial) (H : ℝ) (hH : 0 ≤ H)
    (hatom : ∀ q : SKUpper.Level, freeMeasure D {q} = 0)
    (w z : SKUpper.Level) (hw : w = z) :
    z ≤ w ∧ (w : ℝ) - (z : ℝ) ≤ H ∧
      (varianceMap D w : ℝ) - (varianceMap D z : ℝ) ≤ H ∧
      (freeMeasure D).real (Icc z w) ≤ H := by
  subst hw
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · rw [sub_self]; exact hH
  · rw [sub_self]; exact hH
  · rw [Icc_self, measureReal_def, hatom _, ENNReal.toReal_zero]; exact hH

private theorem mean_valid {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    (ζ : Measure SKUpper.Level) (j : ℕ) (b : ℝ) (hcap : x.Caps ζ j b) :
    (x.meanRun ζ j).Valid := by
  have := x.finiteBase
  have hfin : IsFiniteMeasure ζ := isFiniteMeasure_of_le x.η₀ hcap.sub
  have hζK := hcap.sub.trans x.geometry.2.2.2.2.1
  have hA0 : 0 ≤ x.A := by linarith [x.one]
  have hr0 : 0 ≤ x.r := (SKSharp.radius_pos x.D.positiveSize).le
  have hK0 : 0 ≤ SKSharp.UpperFlank.fineDensity x.A x.v := by
    unfold SKSharp.UpperFlank.fineDensity
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA0 _)) (Real.sqrt_nonneg _)
  have hH : 0 ≤ x.H := by
    show 0 ≤ SKSharp.rankWidth x.r x.A
    unfold SKSharp.rankWidth
    exact mul_nonneg hr0 (Real.rpow_nonneg hA0 _)
  have hatom : ∀ q : SKUpper.Level, freeMeasure x.D {q} = 0 :=
    fun q => SKSharp.trialCenterAtomless x.O x.D
      (by rw [x.time.1, x.time.2.2.1]; exact x.hρ) x.penalty q
  obtain ⟨hx, hsched, hrec⟩ :=
    SKSharp.UpperFlank.shortMeanSelected_rank (K := SKSharp.UpperFlank.fineDensity x.A x.v)
      hK0 hζK x.r x.A x.d j
  have hdom : SKSharp.UpperFlank.shortMeanSelected ζ x.r x.A x.d j ≤ ζ :=
    SKSharp.UpperFlank.shortMeanSelected_dom ζ x.r x.A x.d j
  have hmark := SKSharp.UpperFlank.rankMark_retainedRank hK0 hζK
  have hgood : ∀ᵐ z ∂(SKSharp.UpperFlank.shortMeanSelected ζ x.r x.A x.d j),
      SKSharp.UpperFlank.retainedRank ζ z ∈ Ioo 0 (ζ.real univ) :=
    (hmark.mono fun _ h => h.1).filter_mono (ae_mono hdom)
  have hgrowth : SKSharp.ShortGrowthList ζ (x.θ ζ j) (SKSharp.UpperFlank.retainedRank ζ) id x.W :=
    { rankMeas := hx
      markMeas := measurable_id
      rankDom := hsched.trans (sched_le_volume ζ x.r x.A x.d j)
      markDom := by rw [Measure.map_id]; exact hdom
      good := hgood
      linked := hrec.mono fun z h => by
        show SKSharp.UpperFlank.cellIndex x.W z =
          SKSharp.UpperFlank.cellIndex x.W (SKSharp.UpperFlank.rankMark ζ 0 (SKSharp.UpperFlank.retainedRank ζ z))
        rw [h] }
  have hm : (x.meanRun ζ j).mixed = false := rfl
  have hl : (x.meanRun ζ j).later = false := rfl
  refine ⟨hfin, isFiniteMeasure_of_le ζ hdom, ⟨b, hcap⟩, hgrowth, hsched,
    ⟨fun h => ?_, fun h => ?_⟩, hrec.mono fun z h => span_of_eq x.D x.H hH hatom _ z h⟩
  · rw [hm] at h; exact absurd h (by decide)
  · rw [hl] at h; exact absurd h (by decide)

public theorem ShortMeanList : SKSharp.ShortMeanListStatement := by
  intro s n x ζ j b hcap
  exact mean_valid x ζ j b hcap

end SKSharp.Short.Proofs
