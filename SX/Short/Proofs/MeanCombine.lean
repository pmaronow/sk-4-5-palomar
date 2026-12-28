module
public import SX.Short.Statements.Mean

namespace SKSharp.Short.Proofs

open MeasureTheory

private lemma meanAbsSum {T : Type*} [MeasurableSpace T] {χ : Measure T} {f g : T → ℝ}
    (hf : Integrable f χ) (hg : Integrable g χ) :
    SKSharp.UpperFlank.listAbs χ (fun z => f z + g z) ≤
      SKSharp.UpperFlank.listAbs χ f + SKSharp.UpperFlank.listAbs χ g := by
  unfold SKSharp.UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_add_le (f z) (g z))

private lemma meanAbsMono {T : Type*} [MeasurableSpace T] {χ ν : Measure T} {f : T → ℝ}
    (hle : χ ≤ ν) (hf : Integrable f ν) :
    SKSharp.UpperFlank.listAbs χ f ≤ SKSharp.UpperFlank.listAbs ν f := by
  unfold SKSharp.UpperFlank.listAbs
  exact integral_mono_measure hle (.of_forall fun _ => abs_nonneg _) hf.abs

private lemma meanAbsNeg {T : Type*} [MeasurableSpace T] (χ : Measure T) (g : T → ℝ) :
    SKSharp.UpperFlank.listAbs χ (fun z => -g z) = SKSharp.UpperFlank.listAbs χ g := by
  simp only [SKSharp.UpperFlank.listAbs, abs_neg]

public theorem MeanCombine : SKSharp.Mean.CombineStatement := by
  intro s n x f y k hL hH hR
  obtain ⟨hLi, hLa⟩ := hL
  obtain ⟨hRi, hRa⟩ := hR
  obtain ⟨h3i, h3a⟩ := hH 3 (by simp)
  obtain ⟨h4i, h4a⟩ := hH 4 (by simp)

  have hle : y.μ ≤ x.η₀ :=
    (SKSharp.UpperFlank.shortMeanSelected_dom y.ζ x.r x.A x.d y.j).trans y.caps.sub
  have hH3m : Integrable (f.meanHigh 3) y.μ := h3i.mono_measure hle
  have hH4m : Integrable (f.meanHigh 4) y.μ := h4i.mono_measure hle
  have b3 : SKSharp.UpperFlank.listAbs y.μ (f.meanHigh 3) ≤ SKSharp.Mean.cash x k :=
    (meanAbsMono hle h3i).trans h3a
  have b4 : SKSharp.UpperFlank.listAbs y.μ (f.meanHigh 4) ≤ SKSharp.Mean.cash x k :=
    (meanAbsMono hle h4i).trans h4a
  have hCi : Integrable f.meanC y.μ := ((hH3m.add hH4m).add hRi).neg
  have hC_le : SKSharp.UpperFlank.listAbs y.μ f.meanC ≤
      SKSharp.UpperFlank.listAbs y.μ (f.meanHigh 3) +
        SKSharp.UpperFlank.listAbs y.μ (f.meanHigh 4) +
        SKSharp.UpperFlank.listAbs y.μ f.meanRest := by
    have e : f.meanC = fun z => -((f.meanHigh 3 z + f.meanHigh 4 z) + f.meanRest z) := rfl
    have h34 := meanAbsSum hH3m hH4m
    have h34R := meanAbsSum (hH3m.add hH4m) hRi
    rw [e, meanAbsNeg]
    exact h34R.trans (add_le_add h34 le_rfl)
  refine ⟨hCi, ?_⟩
  have hcash : SKSharp.shortMeanJ x k = 4 * SKSharp.Mean.cash x k := by
    unfold SKSharp.shortMeanJ SKSharp.Mean.cash
    ring
  rw [hcash]
  linarith [hLa, hC_le, b3, b4, hRa]

end SKSharp.Short.Proofs
