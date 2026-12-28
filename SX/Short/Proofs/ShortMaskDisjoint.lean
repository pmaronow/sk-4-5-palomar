module
public import SX.Short.Statements.Mask

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open UpperFlank BudgetScale

private theorem split_integral {α : Type*} [MeasurableSpace α] (ζ ν : Measure α)
    [IsFiniteMeasure ζ] (h : ν ≤ ζ) (f : α → ℝ) (hf : Integrable f ζ) :
    ∫ q, f q ∂ζ = ∫ q, f q ∂(ζ - ν) + ∫ q, f q ∂ν := by
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le ζ h
  have hadd : ζ - ν + ν = ζ := Measure.sub_add_cancel_of_le h
  have hI := integral_add_measure (μ := ζ - ν) (ν := ν)
    (hf.mono_measure Measure.sub_le) (hf.mono_measure h)
  rw [hadd] at hI
  exact hI

private theorem iv_eq (D : Trial) (ν : Measure Level) :
    integratedVariance D ν = ∫ q, varianceIntegrand D q ∂ν := rfl

private theorem rho_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.D.ρ := by
  have hA : 1 ≤ x.D.ρ / hardStart x.D.N := x.one
  have hh : 0 ≤ hardStart x.D.N := by
    unfold hardStart
    positivity
  have hpos : 0 < hardStart x.D.N := by
    rcases hh.lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hA
      linarith
  have h1 := (le_div_iff₀ hpos).mp hA
  linarith

private theorem baseLoss_nonneg {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 ≤ x.baseLoss := by
  have hA : 1 ≤ x.A := x.one
  unfold ShortCase.baseLoss
  apply mul_nonneg
  · unfold pressureBudget
    positivity
  · exact Real.rpow_nonneg (by linarith) _

private theorem var_int {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    Integrable (varianceIntegrand x.D) x.η₀ := by
  have hle : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  exact (physicalTraceDecompositionV3 x.D (rho_pos x)).varianceIntegrable.mono_measure hle

private theorem pv_split {s : ShortScope} {n : ℕ} (x : ShortCase s n) (ζ ν : Measure Level)
    (hζ : ζ ≤ x.η₀) (hν : ν ≤ ζ) : x.pv ζ = x.pv (ζ - ν) + x.pv ν := by
  have : IsFiniteMeasure x.η₀ := x.finiteBase
  have : IsFiniteMeasure ζ := isFiniteMeasure_of_le x.η₀ hζ
  have hi : Integrable (varianceIntegrand x.D) ζ := (var_int x).mono_measure hζ
  unfold ShortCase.pv
  simp only [iv_eq]
  rw [split_integral ζ ν hν (varianceIntegrand x.D) hi, mul_add]

public theorem ShortMaskDisjoint : SKSharp.ShortMaskDisjointStatement := by
  intro s n x T J B C k hT hP hR hTail hPaid hEx
  have hbl : 0 ≤ x.baseLoss := baseLoss_nonneg x
  have hρ : 0 ≤ x.D.ρ := (rho_pos x).le
  obtain ⟨hclipI, hTailBd⟩ :
      Integrable (clipTailAt x.D x.H) x.η₀ ∧
        x.D.ρ * (∫ q, clipTailAt x.D x.H q ∂x.η₀) ≤ T * x.baseLoss := hTail
  have hclipN : ∀ q, 0 ≤ clipTailAt x.D x.H q := clipTailAt_nonneg x.D x.H

  have hstep : ∀ m ∈ x.shells, x.pv (x.slice m) ≤ x.pv (x.piece m) + x.rankLoss T m := by
    intro m hm
    have hcap := hP.caps m hm
    have hdom : x.piece m ≤ x.slice m :=
      SKSharp.UpperFlank.shortMeanSelected_dom (x.slice m) x.r x.A x.d m
    have hsplit := pv_split x (x.slice m) (x.piece m) hcap.sub hdom
    have hrank : x.pv (x.slice m - x.piece m) ≤ x.rankLoss T m :=
      hR (x.slice m) hcap.sub m hcap.index
    linarith

  have hClipSum : ∑ m ∈ x.shells, ∫ q, clipTailAt x.D x.H q ∂(x.slice m)
      = ∫ q, clipTailAt x.D x.H q ∂(x.η₀.restrict x.removed) :=
    (integral_biUnion_finset x.shells (fun m _ => (hP.meas m).1)
      (fun a _ b _ hab => hP.disj hab) (fun m _ => hclipI.integrableOn)).symm
  have hClipLe : ∀ m ∈ x.shells,
      ∫ q, clipTailAt x.D x.H q ∂(x.piece m) ≤ ∫ q, clipTailAt x.D x.H q ∂(x.slice m) := by
    intro m _
    have hdom : x.piece m ≤ x.slice m :=
      SKSharp.UpperFlank.shortMeanSelected_dom (x.slice m) x.r x.A x.d m
    exact integral_mono_measure hdom (Filter.Eventually.of_forall hclipN)
      (hclipI.mono_measure Measure.restrict_le_self)
  have hClipTot : ∑ m ∈ x.shells, ∫ q, clipTailAt x.D x.H q ∂(x.piece m)
      ≤ ∫ q, clipTailAt x.D x.H q ∂x.η₀ := by
    calc ∑ m ∈ x.shells, ∫ q, clipTailAt x.D x.H q ∂(x.piece m)
        ≤ ∑ m ∈ x.shells, ∫ q, clipTailAt x.D x.H q ∂(x.slice m) :=
          Finset.sum_le_sum hClipLe
      _ = ∫ q, clipTailAt x.D x.H q ∂(x.η₀.restrict x.removed) := hClipSum
      _ ≤ ∫ q, clipTailAt x.D x.H q ∂x.η₀ :=
          setIntegral_le_integral hclipI (Filter.Eventually.of_forall hclipN)

  have hVarSum : ∑ m ∈ x.shells, x.pv (x.slice m) = x.pv (x.η₀.restrict x.removed) := by
    unfold ShortCase.pv
    rw [← Finset.mul_sum]
    congr 1
    simp only [iv_eq]
    exact (integral_biUnion_finset x.shells (fun m _ => (hP.meas m).1)
      (fun a _ b _ hab => hP.disj hab) (fun m _ => (var_int x).integrableOn)).symm

  have hPaidSum : ∑ m ∈ x.shells, x.pv (x.piece m)
      ≤ 2 * (x.D.ρ * ∑ m ∈ x.shells, ∫ q, clipTailAt x.D x.H q ∂(x.piece m))
        + ∑ m ∈ x.shells, x.excess B C k m := by
    have h : ∑ m ∈ x.shells, x.pv (x.piece m) ≤
        ∑ m ∈ x.shells, (2 * (x.D.ρ * ∫ q, clipTailAt x.D x.H q ∂(x.piece m))
          + x.excess B C k m) :=
      Finset.sum_le_sum (fun m hm => hPaid m hm)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    exact h
  have hRhoI : x.D.ρ * ∑ m ∈ x.shells, ∫ q, clipTailAt x.D x.H q ∂(x.piece m)
      ≤ T * x.baseLoss :=
    (mul_le_mul_of_nonneg_left hClipTot hρ).trans hTailBd

  have hRankSum : ∑ m ∈ x.shells, x.rankLoss T m ≤ 2 * (T * x.baseLoss) := by
    have hEq : ∑ m ∈ x.shells, x.rankLoss T m
        = (T * x.baseLoss) * ∑ m ∈ x.shells, 1 / ((m:ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      unfold ShortCase.rankLoss
      ring
    rw [hEq]
    have hs := SKSharp.UpperFlank.finite_inverse_square_sum x.shells
    have hTb : 0 ≤ T * x.baseLoss := mul_nonneg hT hbl
    have := mul_le_mul_of_nonneg_left hs hTb
    linarith
  have hSum1 : ∑ m ∈ x.shells, x.pv (x.slice m)
      ≤ ∑ m ∈ x.shells, (x.pv (x.piece m) + x.rankLoss T m) :=
    Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at hSum1
  rw [← hVarSum, show (4 * T + J) * x.baseLoss = 4 * (T * x.baseLoss) + J * x.baseLoss by ring]
  linarith [hSum1, hPaidSum, hRhoI, hRankSum, hEx]

end SKSharp.Short.Proofs
