module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open MeasureTheory Set ProbabilityTheory SKUpper QuantitativePaper
open SKSharp.UpperFlank SKSharp.Long
open scoped ENNReal

private theorem cellIndex_one_zero : cellIndex 1 0 = 0 := by
  simp [cellIndex]

private theorem level_pieces {N n : ℕ} (hN : N ≤ 1) :
    Pieces (fun a : Fin N × Fin (2 ^ n) => cutLevelRect 1 n a.1.val a.2.val) := by
  unfold Pieces
  refine ⟨fun a => ?_, ?_⟩
  · unfold cutLevelRect cutHalf
    exact measurableSet_Ico
  · intro a b hab
    have h1 : a.1.val = 0 := by have := a.1.isLt; omega
    have h2 : b.1.val = 0 := by have := b.1.isLt; omega
    have hne : (a.1.val, a.2.val) ≠ (b.1.val, b.2.val) :=
      fun h => hab (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
    exact cutLevelRect_disjoint_same_parity one_pos a.2.isLt b.2.isLt
      (by simp [h1, h2]) hne

private theorem list_pieces {N n : ℕ} {x : LongList → ℝ} (hx : Measurable x) :
    Pieces (fun a : Fin N × Fin (2 ^ n) => cutListRect 1 (fun _ : LongList => (0:ℝ)) x n a.1.val a.2.val) := by
  unfold Pieces
  refine ⟨fun a => cutListRect_measurable 1 measurable_const hx n _ _, ?_⟩
  intro a b hab
  have hne : (a.1.val, a.2.val) ≠ (b.1.val, b.2.val) :=
    fun h => hab (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  exact cutListRect_disjoint 1 (fun _ : LongList => (0:ℝ)) x n hne

private theorem sqrt_product {t L M : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L) (hM : 0 < M) :
    Real.sqrt (t ^ 8 * L ^ 2 / M) * Real.sqrt (t ^ 6 / M) = t ^ 7 * L / M := by
  rw [← Real.sqrt_mul (div_nonneg (by positivity) hM.le)]
  have hid : t ^ 8 * L ^ 2 / M * (t ^ 6 / M) = (t ^ 7 * L / M) ^ 2 := by ring
  rw [hid]
  exact Real.sqrt_sq (div_nonneg (mul_nonneg (pow_nonneg ht 7) hL) hM.le)

private theorem cut_last_mass (χ : Measure LongList) [IsFiniteMeasure χ] (hχ : χ.real univ ≤ 1)
    {x : LongList → ℝ} (hx : Measurable x) (hx01 : ∀ z, x z ∈ Icc (0:ℝ) 1) (J : ℕ) {M : ℝ}
    (hM : 0 < M) (hmesh : 2 * M ≤ (2:ℝ) ^ J) (s : ℝ) :
    (χ.prod (freeRanks s)).real (cutLast 1 (fun _ : LongList => (0:ℝ)) x J) ≤ 1 / M := by
  have : IsFiniteMeasure (freeRanks s) := by unfold freeRanks; infer_instance
  have hS : MeasurableSet (cutLast 1 (fun _ : LongList => (0:ℝ)) x J) :=
    cutLast_measurable 1 measurable_const hx J
  have hmesh1 : cutMesh (2 * 1) J ≤ 1 / M := by
    unfold cutMesh
    rw [div_le_div_iff₀ (by positivity) hM]
    linarith
  have hsec (z : LongList) :
      freeRanks s (Prod.mk z ⁻¹' cutLast 1 (fun _ : LongList => (0:ℝ)) x J)
        ≤ ENNReal.ofReal (1 / M) := by
    have hz : x z ∈ Icc (0:ℝ) (0 + 1) := by rw [zero_add]; exact hx01 z
    have hcv := cut_last_vertical (R := 1) (t := 0) (x := x z) one_pos le_rfl hz J
    have hsub : Prod.mk z ⁻¹' cutLast 1 (fun _ : LongList => (0:ℝ)) x J
        = Ico (cutPoint (cutAnchor 1 0) (2 * 1) J (x z)) (x z) := rfl
    calc freeRanks s (Prod.mk z ⁻¹' cutLast 1 (fun _ : LongList => (0:ℝ)) x J)
        ≤ volume (Prod.mk z ⁻¹' cutLast 1 (fun _ : LongList => (0:ℝ)) x J) := by
          unfold freeRanks; exact Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (x z - cutPoint (cutAnchor 1 0) (2 * 1) J (x z)) := by
          rw [hsub, Real.volume_Ico]
      _ ≤ ENNReal.ofReal (1 / M) := ENNReal.ofReal_le_ofReal (hcv.trans hmesh1)
  have hprod : (χ.prod (freeRanks s)) (cutLast 1 (fun _ : LongList => (0:ℝ)) x J)
      ≤ ENNReal.ofReal (1 / M) * χ univ := by
    rw [Measure.prod_apply hS]
    calc ∫⁻ z, freeRanks s (Prod.mk z ⁻¹' cutLast 1 (fun _ : LongList => (0:ℝ)) x J) ∂χ
        ≤ ∫⁻ _z, ENNReal.ofReal (1 / M) ∂χ := lintegral_mono hsec
      _ = ENNReal.ofReal (1 / M) * χ univ := lintegral_const _
  have hχe : χ univ = ENNReal.ofReal (χ.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top χ univ)).symm
  have hnn : 0 ≤ 1 / M := div_nonneg zero_le_one hM.le
  have hfinal : (χ.prod (freeRanks s)) (cutLast 1 (fun _ : LongList => (0:ℝ)) x J)
      ≤ ENNReal.ofReal (1 / M) := by
    refine hprod.trans ?_
    rw [hχe, ← ENNReal.ofReal_mul hnn]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hnn hχ)
  exact ENNReal.toReal_le_of_le_ofReal hnn hfinal

public theorem Staircase : SKSharp.Long.StaircaseStatement := by
  intro hFresh D i t hB χ hχ L hL U hU b hSq x hxm hx01
  obtain ⟨hUm, hUb, hUsq⟩ := hU
  obtain ⟨-, -, hRm, hRb⟩ := hFresh D hB.moment b
  have hMpos : 0 < mass D := hB.pos
  have ht0 : 0 ≤ t := by linarith [hB.large]
  have : IsFiniteMeasure χ := hχ.finite
  have hχ1 : χ.real univ ≤ 1 := hχ.small.trans hB.v.2
  have hPhys : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hPL : IsProbabilityMeasure (SKSharp.Path.law D) :=
    ⟨(Measure.completion_apply (physicalLaw D) Set.univ).trans measure_univ⟩
  have hfreeFin : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance

  have hF16 : ∀ p : LongList × ℝ,
      |cutCovKernel (SKSharp.Path.law D) U (ranked D b) p| ≤ 16 * L := by
    intro p
    have h4L : (0:ℝ) ≤ 4 * L := by linarith
    have h := cutCovKernel_bound (F := U) (G := ranked D b) (U := 4 * L) (V := 4)
      (SKSharp.Path.law D) h4L hUb hRb p
    have h1 : (SKSharp.Path.law D).real univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [h1, mul_one] at h
    linarith
  have hFm : Measurable (cutCovKernel (SKSharp.Path.law D) U (ranked D b)) :=
    cutCovKernel_measurable (SKSharp.Path.law D) hUm hRm
  have hint : Integrable (cutCovKernel (SKSharp.Path.law D) U (ranked D b))
      (χ.prod (freeRanks D.s)) :=
    Integrable.of_bound hFm.aestronglyMeasurable (16 * L) (.of_forall fun p => hF16 p)

  have hdepth : ∀ n : Fin (depth D.N),
      (∑ a : Fin (cellIndex 1 0 + 1) × Fin (2 ^ n.val),
        |∫ p in cutRect 1 (fun _ : LongList => (0:ℝ)) x
            (⟨n, a⟩ : CutAddress (depth D.N) (cellIndex 1 0 + 1)),
          cutCovKernel (SKSharp.Path.law D) U (ranked D b) p ∂(χ.prod (freeRanks D.s))|)
        ≤ t ^ 7 * L / mass D := by
    intro n
    have hSumF := hUsq (Fin (cellIndex 1 0 + 1) × Fin (2 ^ n.val))
      (fun a => cutListRect 1 (fun _ : LongList => (0:ℝ)) x n.val a.1.val a.2.val)
      (list_pieces hxm)
    have hSumG := hSq (Fin (cellIndex 1 0 + 1) × Fin (2 ^ n.val))
      (fun a => cutLevelRect 1 n.val a.1.val a.2.val)
      (level_pieces (by simp [cellIndex_one_zero]))
    have hcov := cut_depth_covariance_price χ (freeRanks D.s) (SKSharp.Path.law D)
      (F := U) (G := ranked D b) (U := 4 * L) (V := 4)
      hUm hRm (by linarith : (0:ℝ) ≤ 4 * L) hUb hRb
      (cellIndex 1 0 + 1) n.val hSumF.2 hSumG.2
    rw [← sqrt_product ht0 hL hMpos]
    exact hcov

  have hlast : |∫ p in cutLast 1 (fun _ : LongList => (0:ℝ)) x (depth D.N),
      cutCovKernel (SKSharp.Path.law D) U (ranked D b) p ∂(χ.prod (freeRanks D.s))|
        ≤ 16 * L / mass D := by
    have hfin : (χ.prod (freeRanks D.s))
        (cutLast 1 (fun _ : LongList => (0:ℝ)) x (depth D.N)) < ⊤ :=
      measure_lt_top _ _
    have hb : ‖∫ p in cutLast 1 (fun _ : LongList => (0:ℝ)) x (depth D.N),
        cutCovKernel (SKSharp.Path.law D) U (ranked D b) p ∂(χ.prod (freeRanks D.s))‖
          ≤ 16 * L * (χ.prod (freeRanks D.s)).real
              (cutLast 1 (fun _ : LongList => (0:ℝ)) x (depth D.N)) :=
      norm_setIntegral_le_of_norm_le_const hfin (fun p _ => by
        rw [Real.norm_eq_abs]; exact hF16 p)
    have hm := cut_last_mass χ hχ1 hxm hx01 (depth D.N) hMpos hB.mesh D.s
    rw [← Real.norm_eq_abs]
    calc _ ≤ 16 * L * (χ.prod (freeRanks D.s)).real
              (cutLast 1 (fun _ : LongList => (0:ℝ)) x (depth D.N)) := hb
      _ ≤ 16 * L * (1 / mass D) :=
          mul_le_mul_of_nonneg_left hm (by linarith)
      _ = 16 * L / mass D := by ring
  unfold PrefixData
  dsimp only
  exact ⟨hint, hdepth, hlast⟩

end SKSharp.Long.Proofs
