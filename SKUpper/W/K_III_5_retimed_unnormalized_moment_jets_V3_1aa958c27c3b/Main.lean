module
public import SKUpper.Marked.DyadicRowLimit
public import SKUpper.Definitions.Tree
public import SKUpper.Assemblies.III.ColumnRetimedHeatInputsV3
public import SKUpper.Assemblies.III.ColumnHeatRecordV3
public import SKUpper.Assemblies.III.ColumnMovingHeatV3
public import SKUpper.Marked.ActualRow
public import SKUpper.MarkedAdapters.RowLawsV3
import all SKUpper.Marked.DyadicRowLimit
import all SKUpper.Assemblies.III.ColumnHeatRecordV3
import all SKUpper.Marked.PotentialComparisonLimit
import all SKUpper.Marked.PotentialComparisonRefinement
import all SKUpper.Marked.PotentialComparisonMesh
import SKUpper.Marked.Clocks
import FourPapersCommon.FiniteStateCascadeAllJets
import FourPapersCommon.SmoothUniformLimit
import FourPapersCommon.GenericFiniteStateCascadeEndpointContinuity
import FourPapersCommon.FiniteCascadeTreeFeatureLaw
import QuantitativeFollowup.VectorMeanOverlap
import QuantitativeFollowup.FollowupCavityMixtureCompactHeatData
import QuantitativePaper.NormalizedExponentialObservableJets
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Probability.Kernel.Composition.WithDensity
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
  FourPapersCommon FiniteTerminalGenealogy
open scoped Topology ContDiff BigOperators NNReal ENNReal Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace SKUpper.ColumnHeat

open private scalarClock_unclipped sourceTestDomain_positiveTime from
  SKUpper.Assemblies.III.ColumnHeatRecordV3
open private finiteStatePotential_refinement_abs_sub_le from SKUpper.Marked.PotentialComparisonRefinement
open private exists_markedGrid_common_refinement from SKUpper.Marked.PotentialComparisonMesh
open private rowGridLevel_antitone' rowGridLevel_zero' rowGridLevel_last rowGridLevel_gap_le
  rowClockIncrement_le_of_gap from SKUpper.Marked.PotentialComparisonLimit

private theorem retimedClock (D : Trial) (hρ : 0 < D.ρ) (b : ℝ) (x : Field D.N)
    (i : Fin (D.N + 1)) (a : Level) :
    (retimedShiftRow D b x).clock i a =
      fieldSpeed D.β D.ρ * (a : ℝ) +
        if i.val = D.N then (incidentVariance D - b) * extendedMean D a else 0 := by
  unfold retimedShiftRow columnRow
  by_cases hi : i.val = D.N
  · simp only [hi, ite_true, lt_self_iff_false, ite_false]
    rw [scalarClock_unclipped D hρ]
    ring
  · have hlt : i.val < D.N := by have := i.isLt; omega
    simp [hi, hlt]

private theorem monotoneOn_gapInterpolation {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (fun x => if x ∈ A then f x else
      f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) / (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))) (Icc (0 : ℝ) 1) := by
  let l := fun x => sSup (A ∩ Iic x)
  let r := fun x => sInf (A ∩ Ici x)
  let E := fun x => if x ∈ A then f x else f (l x) + (x - l x) / (r x - l x) * (f (r x) - f (l x))
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsGreatest (A ∩ Iic x) (l x) :=
    (hA.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, hx.1⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsLeast (A ∩ Ici x) (r x) :=
    (hA.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, hx.2⟩
  have hspan (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f (l x) ≤ E x ∧ E x ≤ f (r x) := by
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    by_cases hxA : x ∈ A
    · simpa only [E, ite_eq_left hxA] using
        And.intro (hf hleft.1 hxA hleft.2) (hf hxA hright.1 hright.2)
    · have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
      have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
      have hratio : (x - l x) / (r x - l x) ≤ 1 :=
        div_le_one_of_le₀ (sub_le_sub_right hright.2 _) hden
      simp only [E, ite_eq_right hxA]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hleft.2) hden) hf')
      · have hh := mul_le_mul_of_nonneg_right hratio hf'
        linarith
  change MonotoneOn E (Icc 0 1)
  intro x hx y hy hxy
  by_cases h : ∃ a ∈ A, a ∈ Icc x y
  · obtain ⟨a, ha, haxy⟩ := h
    have hxle : r x ≤ a := (hr x hx).2 ⟨ha, haxy.1⟩
    have hyle : a ≤ l y := (hl y hy).2 ⟨ha, haxy.2⟩
    exact (hspan x hx).2.trans ((hf (hr x hx).1.1 (hl y hy).1.1 (hxle.trans hyle)).trans
      (hspan y hy).1)
  · have hxA : x ∉ A := fun h' => h ⟨x, h', le_rfl, hxy⟩
    have hyA : y ∉ A := fun h' => h ⟨y, h', hxy, le_rfl⟩
    have hL : A ∩ Iic x = A ∩ Iic y := by
      refine le_antisymm (fun a ha => ⟨ha.1, ha.2.trans hxy⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, h', ha.2⟩)⟩
    have hR : A ∩ Ici y = A ∩ Ici x := by
      refine le_antisymm (fun a ha => ⟨ha.1, hxy.trans ha.2⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, ha.2, h'⟩)⟩
    have hl' : l x = l y := congrArg sSup hL
    have hr' : r y = r x := congrArg sInf hR
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
    have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
    simp only [E, ite_eq_right hxA, ite_eq_right hyA, ← hl', hr']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden) hf')

private theorem anchorMean_monotoneOn (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hmem (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · rfl
  have hx₁ : x ≠ 1 := ne_of_lt (hxy.trans_le hy.2)
  have hy₀ : y ≠ 0 := ne_of_gt (hx.1.trans_lt hxy)
  by_cases h₀ : x = 0 <;> by_cases h₁ : y = 1
  · simp [anchorMean, h₀, h₁]
  · simp [anchorMean, h₀, h₁, hy₀, (hmem _).1]
  · simp [anchorMean, h₀, h₁, hx₁, (hmem _).2]
  · simpa only [anchorMean, ite_eq_right hx₁, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hy₀] using
      hmono (monotone_projIcc (show (0 : ℝ) ≤ 1 by norm_num) hxy.le)

private theorem extendedMean_monotone (D : Trial) (hρ : 0 < D.ρ) : Monotone (extendedMean D) := by
  have hclosed : IsClosed (clockAnchors D) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hm := monotoneOn_gapInterpolation hcompact (by simp [clockAnchors]) (by simp [clockAnchors])
    ((anchorMean_monotoneOn D hρ).mono hsub)
  exact fun q r hqr => hm q.property r.property hqr

private theorem incidentVariance_pos (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hd : sourceTestDomain D K tag) : 0 < incidentVariance D := by
  have hρ : D.ρ < 1 := by
    have ht := hd.2.2.2.2
    cases tag with
    | ordinary => exact ht.2.2.1
    | hard => exact (ht.2.1.2.trans (ht.1.2.2.2.2.1.le.trans ht.1.2.2.2.2.2.1)).trans_lt (by norm_num)
    | middle => exact (ht.2.1.2.trans ht.1.2.2.2.2.2.1).trans_lt (by norm_num)
  have hn : (2 : ℝ) ≤ D.N := by exact_mod_cast hd.2.1
  unfold incidentVariance oldTime
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos D.positiveBeta) (sub_pos.mpr hρ))
    (by linarith)) (by positivity)

private theorem extendedMean_regularity (D : Trial) (hρ : 0 < D.ρ)
    (hα : 0 < incidentVariance D) (h : AdmissibleRow (columnRow D (fun _ => 0))) :
    Monotone (extendedMean D) ∧ ∃ L : ℝ≥0, LipschitzWith L (extendedMean D) := by
  let i := Fin.last D.N
  obtain ⟨M, hM⟩ := (h.2.2.2 i).2.2
  have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
  have he : extendedMean D = fun q =>
      (incidentVariance D)⁻¹ * ((columnRow D (fun _ => 0)).clock i q - fieldSpeed D.β D.ρ * (q : ℝ)) := by
    funext q
    simp only [i, columnRow, Fin.val_last, lt_self_iff_false, ite_false, scalarClock_unclipped D hρ,
      add_sub_cancel_left, inv_mul_cancel_left₀ hα.ne']
  have h := (lipschitzWith_smul (β := ℝ) (incidentVariance D)⁻¹).comp
    (hM.sub ((lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp hlin))
  refine ⟨extendedMean_monotone D hρ, ‖(incidentVariance D)⁻¹‖₊ *
    (M + ‖fieldSpeed D.β D.ρ‖₊ * 1), ?_⟩
  rw [he]
  simpa only [Function.comp_def, smul_eq_mul, Pi.sub_apply] using h

private theorem retimedBand (rows : Marked.TrialRowsAdmissibleStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hd : sourceTestDomain D K tag) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0, ∀ (b : Icc (-δ) δ) (x : Field D.N),
      AdmissibleRow (retimedShiftRow D b x) ∧
      ∀ i, LipschitzWith M ((retimedShiftRow D b x).clock i) := by
  have hρ := sourceTestDomain_positiveTime D K tag hd
  obtain ⟨hm, L, hL⟩ := extendedMean_regularity D hρ (incidentVariance_pos D K tag hd)
    ((rows D K tag hd.2.1 hd.2.2).2 (fun _ => 0))
  let c := fieldSpeed D.β D.ρ
  have hc : 0 < c := mul_pos (sq_pos_of_pos D.positiveBeta) hρ
  have hα := incidentVariance_pos D K tag hd
  let δ := incidentVariance D / 2
  have hδ : 0 < δ := half_pos hα
  let M : ℝ≥0 := ‖c‖₊ + (‖incidentVariance D‖₊ + δ.toNNReal) * L
  refine ⟨δ, hδ, M, fun b x => ?_⟩
  have hb : |(b : ℝ)| ≤ δ := abs_le.mpr b.property
  have hLip (i : Fin (D.N + 1)) : LipschitzWith M ((retimedShiftRow D b x).clock i) := by
    have hl : LipschitzWith 1 (fun a : Level => (a : ℝ)) := LipschitzWith.subtype_val _
    have hlin : LipschitzWith ‖c‖₊ (fun a : Level => c * (a : ℝ)) := by
      simpa only [mul_one, smul_eq_mul, Function.comp_def] using
        (lipschitzWith_smul (β := ℝ) c).comp hl
    have hn : ‖incidentVariance D - (b : ℝ)‖₊ ≤ ‖incidentVariance D‖₊ + δ.toNNReal := by
      apply (nnnorm_sub_le _ _).trans
      gcongr
      simpa only [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs,
        Real.coe_toNNReal _ hδ.le] using hb
    rw [show (retimedShiftRow D b x).clock i = _ from funext (retimedClock D hρ b x i)]
    by_cases hi : i.val = D.N
    · simp only [hi, ite_true]
      have he : LipschitzWith (‖incidentVariance D - (b : ℝ)‖₊ * L)
          (fun a => (incidentVariance D - (b : ℝ)) * extendedMean D a) := by
        simpa only [Function.comp_def, smul_eq_mul] using
          (lipschitzWith_smul (β := ℝ) (incidentVariance D - (b : ℝ))).comp hL
      exact (hlin.add he).weaken (by dsimp only [M]; gcongr)
    · simp only [hi, ite_false, add_zero]
      exact hlin.weaken (le_self_add ..)
  have hbase := (rows D K tag hd.2.1 hd.2.2).2 (fun i => x i)
  refine ⟨⟨hbase.1, hbase.2.1, hbase.2.2.1, fun i => ⟨?_, ?_, M, hLip i⟩⟩, hLip⟩
  · simp [retimedClock D hρ, Marked.extendedMean_zero]
  · intro a a' haa'
    have hlev : (a : ℝ) ≤ a' := haa'
    simp only [retimedClock D hρ]
    by_cases hi : i.val = D.N
    · simp only [hi, ite_true]
      exact add_le_add (mul_le_mul_of_nonneg_left hlev hc.le)
        (mul_le_mul_of_nonneg_left (hm haa') (by linarith [show (b : ℝ) ≤ incidentVariance D / 2 from b.property.2]))
    · simp only [hi, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left hlev hc.le

private def shiftEnergy (D : Trial) : Field D.N →L[ℝ] FiniteStateField (Configuration (D.N + 1)) :=
  ∑ e : Edge (D.N + 1), if h : e.val.1.val < D.N ∧ e.val.2.val = D.N then
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨e.val.1.val, h.1⟩ : Fin D.N)).smulRight
      (WithLp.toLp 2 fun σ : Configuration (D.N + 1) =>
        Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))
    else 0

private theorem retimedEnergy (D : Trial) (b : ℝ) (x : Field D.N) (g : Couplings (D.N + 1))
    (y : Fin (D.N + 1) → ℝ) :
    WithLp.toLp 2 (rowEnergy (retimedShiftRow D b x) g y) =
      (WithLp.toLp 2 (rowEnergy (retimedShiftRow D b 0) g y)) + shiftEnergy D x := by
  classical
  ext σ
  change rowEnergy (retimedShiftRow D b x) g y σ =
    rowEnergy (retimedShiftRow D b 0) g y σ + (EuclideanSpace.proj σ) (shiftEnergy D x)
  simp only [shiftEnergy, sum_apply, map_sum, rowEnergy, retimedShiftRow, columnRow]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp [ContinuousLinearMap.smulRight_apply, add_mul, mul_assoc]

open Marked

private abbrev Energy (m : ℕ) := FiniteStateField (Configuration m)

private def energyGrid {m : ℕ} (R : CascadeRow m) (a : Level) (n j : ℕ) : Energy m → ℝ :=
  let q := rowGridLevel a n
  finiteStateGaussianTerminalCascade (fun _ => 0) (fun i => Paper.parisiCDF R.μ (q (i + 1)))
    (fun i => rowGaussianInput R (q (i + 1)) (q i)) j

private def energyLimit {m : ℕ} (R : CascadeRow m) (a : Level) (H : Energy m) :=
  limUnder atTop fun k : ℕ => energyGrid R a (2 ^ k) (2 ^ k) H

private theorem grid_eq_energyGrid {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (y : Fin m → ℝ) :
    gridPotential R g a n j y = energyGrid R a n j (WithLp.toLp 2 (rowEnergy R g y)) := by
  rw [gridPotential_eq_markedGridPotential, markedGridPotential_eq_finiteStateGaussianTerminalCascade]
  have he : rowGaussianEnergy m (WithLp.toLp 2 y) + WithLp.toLp 2 (rowEnergy R g 0) =
      WithLp.toLp 2 (rowEnergy R g y) := by
    ext σ
    simp [rowEnergy, PiLp.add_apply]
  rw [show rowEnergy R g 0 = fun σ => 0 + (WithLp.toLp 2 (rowEnergy R g 0) : Energy m) σ by
    funext σ; simp]
  rw [finiteStateGaussianTerminalCascade_terminal_add, he]
  rfl

private theorem row_eq_energyLimit {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (y : Fin m → ℝ) :
    rowPotential R g a y = energyLimit R a (WithLp.toLp 2 (rowEnergy R g y)) := by
  simp only [rowPotential, energyLimit, grid_eq_energyGrid]

private theorem energyLimit_congr {m : ℕ} {R S : CascadeRow m}
    (hμ : R.μ = S.μ) (hclock : R.clock = S.clock) : energyLimit R = energyLimit S := by
  unfold energyLimit energyGrid rowGaussianInput
  rw [hμ, hclock]

private theorem energyGrid_compare {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (M : ℝ≥0) (hM : ∀ i, LipschitzWith M (R.clock i))
    (a : Level) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (H : Energy m) :
    |energyGrid R a n n H - energyGrid R a k k H| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * ((m : ℝ) * M) * (1 / (n : ℝ) + 1 / (k : ℝ)) := by
  let p := rowGridLevel a n
  let q := rowGridLevel a k
  let B (j : ℕ) := ((m : ℝ) * M) * (1 / (j : ℝ))
  have hm (i : Fin m) := (hR.2.2.2 i).2.1
  have hb {j : ℕ} (hj : 0 < j) (i : ℕ) :
      rowClockIncrement R (rowGridLevel a j (i + 1)) (rowGridLevel a j i) ≤ B j := by
    simpa only [B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      rowClockIncrement_le_of_gap R hm (fun _ => M) hM
        (rowGridLevel_antitone' a j (Nat.le_succ i)) (rowGridLevel_gap_le a hj i)
  obtain ⟨Q, N, e, f, hQ, he₀, hen, he, hep, hf₀, hfk, hf, hfq⟩ :=
    exists_markedGrid_common_refinement p q n k
      (rowGridLevel_antitone' _ _) (rowGridLevel_antitone' _ _) a
      (rowGridLevel_zero' _ _) (rowGridLevel_zero' _ _)
      (rowGridLevel_last _ hn) (rowGridLevel_last _ hk)
  let U := finiteStateGaussianTerminalCascade (fun _ : Configuration m => 0)
    (fun i => Paper.parisiCDF R.μ (Q (i + 1))) (fun i => rowGaussianInput R (Q (i + 1)) (Q i)) N H
  have H₁ := finiteStatePotential_refinement_abs_sub_le R hm (fun _ => 0) p Q
    (rowGridLevel_antitone' _ _) hQ n e he₀ he hep (B n) (fun i _ => hb hn i) H
  have H₂ := finiteStatePotential_refinement_abs_sub_le R hm (fun _ => 0) q Q
    (rowGridLevel_antitone' _ _) hQ k f hf₀ hf hfq (B k) (fun i _ => hb hk i) H
  simp only [hen, hfk] at H₁ H₂
  have hmass (u v : Level) : Paper.parisiCDF R.μ u - Paper.parisiCDF R.μ v ≤ 1 := by
    linarith [Paper.parisiCDF_nonneg R.μ v, Paper.parisiCDF_le_one R.μ u]
  have h₁ : |energyGrid R a n n H - U| ≤ ‖rowGaussianEnergy m‖ ^ 2 * B n :=
    H₁.trans (mul_le_of_le_one_right (by dsimp only [B]; positivity) (hmass (p 0) (p n)))
  have h₂ : |U - energyGrid R a k k H| ≤ ‖rowGaussianEnergy m‖ ^ 2 * B k := by
    rw [abs_sub_comm]
    exact H₂.trans (mul_le_of_le_one_right (by dsimp only [B]; positivity) (hmass (q 0) (q k)))
  exact ((abs_sub_le _ U _).trans (add_le_add h₁ h₂)).trans_eq (by dsimp only [B]; ring)

private theorem dyadic_inv_tendsto :
    Tendsto (fun j : ℕ => 1 / ((2 ^ j : ℕ) : ℝ)) atTop (𝓝 0) := by
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← one_div_pow]
  exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)

private theorem energyGrid_tendsto {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (M : ℝ≥0) (hM : ∀ i, LipschitzWith M (R.clock i)) (a : Level) (H : Energy m) :
    Tendsto (fun j : ℕ => energyGrid R a (2 ^ j) (2 ^ j) H) atTop (𝓝 (energyLimit R a H)) := by
  apply CauchySeq.tendsto_limUnder
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let C := ‖rowGaussianEnergy m‖ ^ 2 * ((m : ℝ) * M)
  have h := dyadic_inv_tendsto.const_mul C
  rw [mul_zero] at h
  obtain ⟨j, hj⟩ := eventually_atTop.mp (h.eventually_lt_const (half_pos hε))
  refine ⟨j, fun n hn k hk => ?_⟩
  rw [Real.dist_eq]
  refine (energyGrid_compare R hR M hM a (by positivity) (by positivity) H).trans_lt ?_
  change C * (1 / ((2 ^ n : ℕ) : ℝ) + 1 / ((2 ^ k : ℕ) : ℝ)) < ε
  rw [mul_add]
  linarith only [hj n hn, hj k hk]

private theorem energyGrid_error {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (M : ℝ≥0) (hM : ∀ i, LipschitzWith M (R.clock i)) (a : Level) (H : Energy m) {n : ℕ}
    (hn : 0 < n) :
    |energyGrid R a n n H - energyLimit R a H| ≤
      ‖rowGaussianEnergy m‖ ^ 2 * ((m : ℝ) * M) * (1 / (n : ℝ)) := by
  have h := ((tendsto_const_nhds (x := 1 / (n : ℝ))).add dyadic_inv_tendsto).const_mul
    (‖rowGaussianEnergy m‖ ^ 2 * ((m : ℝ) * M))
  rw [add_zero] at h
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub (energyGrid_tendsto R hR M hM a H)).abs) h
    (.of_forall fun k => energyGrid_compare R hR M hM a hn (by positivity) H)

private theorem energyLimit_smooth {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (M : ℝ≥0) (hM : ∀ i, LipschitzWith M (R.clock i)) (a : Level) :
    ContDiff ℝ ∞ (energyLimit R a) ∧
    ∀ j : ℕ, 1 ≤ j → ∀ H,
      ‖iteratedFDeriv ℝ j (energyLimit R a) H‖ ≤ finiteStateSpatialJetBound (Configuration m) m j := by
  let f (k : ℕ) := energyGrid R a (2 ^ k) (2 ^ k)
  let C := finiteStateSpatialJetBound (Configuration m) m
  have hs k : ContDiff ℝ ∞ (f k) :=
    contDiff_finiteStateGaussianTerminalCascade _ _ (fun _ => Paper.parisiCDF_nonneg _ _) _ _
  have hb j (hj : 1 ≤ j) k H : ‖iteratedFDeriv ℝ j (f k) H‖ ≤ C j :=
    norm_finiteStateCascade_jet_le_uniform _ _ (fun _ => Paper.parisiCDF_nonneg _ _)
      (Paper.parisiCDF_le_one _ _) (fun i j hij =>
        Paper.parisiCDF_monotone _ (rowGridLevel_antitone' a _ (Nat.succ_le_succ hij))) _ _ j hj H
  have hu : TendstoUniformly f (energyLimit R a) atTop := by
    rw [Metric.tendstoUniformly_iff]
    have h := dyadic_inv_tendsto.const_mul (‖rowGaussianEnergy m‖ ^ 2 * ((m : ℝ) * M))
    rw [mul_zero] at h
    intro ε hε
    filter_upwards [h.eventually_lt_const hε] with k hk H
    rw [Real.dist_eq, abs_sub_comm]
    exact (energyGrid_error R hR M hM a H (n := 2 ^ k) (by positivity)).trans_lt hk
  obtain ⟨hs', hu'⟩ := contDiff_uniformLimit_of_uniform_jet_bounds f _ hs C
    (finiteStateSpatialJetBound_nonneg _ _) (fun j hj => hb j (by omega)) hu
  exact ⟨hs', fun j hj H => le_of_tendsto
    ((hu' j).tendsto_at H).norm (.of_forall fun k => hb j hj k H)⟩

private theorem continuous_diagonal {m : ℕ} : Continuous (@rowGaussianDiagonal m) := by
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap
  let L (i : Fin m) := (ContinuousLinearMap.single ℝ (fun _ : Fin m => ℝ) i).comp
    (EuclideanSpace.proj (𝕜 := ℝ) i)
  have he (v : Fin m → ℝ≥0) :
      rowGaussianDiagonal v = A.comp (∑ i, Real.sqrt (v i : ℝ) • L i) := by
    ext x j
    rw [rowGaussianDiagonal_apply]
    change _ = ((∑ i, Real.sqrt (v i : ℝ) • L i) x) j
    simp [L, ContinuousLinearMap.single_apply, Pi.single_apply]
  change Continuous (fun v => rowGaussianDiagonal v)
  simp only [he]
  exact continuous_const.clm_comp (continuous_finsetSum _ fun i _ =>
    (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp (continuous_apply i))).smul continuous_const)

private theorem energyGrid_continuous {m : ℕ} {P : Type} [TopologicalSpace P] [FirstCountableTopology P]
    (R : P → CascadeRow m) (μ : Paper.ParisiMeasure) (hμ : ∀ b, (R b).μ = μ)
    (hc : ∀ i a, Continuous (fun b => (R b).clock i a)) (a : Level) (n j : ℕ) :
    Continuous (fun z : P × Energy m => energyGrid (R z.1) a n j z.2) := by
  let q := rowGridLevel a n
  let w : ℕ → ℝ := fun i => Paper.parisiCDF μ (q (i + 1))
  let L (i : ℕ) (b : P) := rowGaussianInput (R b) (q (i + 1)) (q i)
  let f (k : ℕ) (b : P) := finiteStateGaussianTerminalCascade (fun _ => 0) w (fun i => L i b) k
  have he b k : energyGrid (R b) a n k = f k b := by simp only [energyGrid, hμ, w, L, f, q]
  simp only [he]
  induction j with
  | zero => exact (SpinGlass.AT.contDiff_gtStateLogPartition _).continuous.comp continuous_snd
  | succ j ih =>
    have hL : Continuous (L j) := by
      apply continuous_const.clm_comp
      exact continuous_diagonal.comp (continuous_pi fun i =>
        continuous_real_toNNReal.comp ((hc i (q j)).sub (hc i (q (j+1)))))
    exact continuous_finiteStateGaussianStep_family (w j) (fun z : P × Energy m => f j z.1)
      (ih.comp (continuous_fst.fst.prodMk continuous_snd)) 1
      (fun z => finiteStateGaussianTerminalCascade_lipschitz _ _
        (fun _ => Paper.parisiCDF_nonneg _ _) _ _) _ (hL.comp continuous_fst) _ continuous_snd

private theorem energyLimit_continuous {m : ℕ} {P : Type} [TopologicalSpace P] [FirstCountableTopology P]
    (R : P → CascadeRow m) (μ : Paper.ParisiMeasure) (hμ : ∀ b, (R b).μ = μ)
    (hc : ∀ i a, Continuous (fun b => (R b).clock i a))
    (hR : ∀ b, AdmissibleRow (R b)) (M : ℝ≥0) (hM : ∀ b i, LipschitzWith M ((R b).clock i))
    (a : Level) :
    Continuous (fun z : P × Energy m => energyLimit (R z.1) a z.2) := by
  have hu : TendstoUniformly (fun k : ℕ => fun z : P × Energy m => energyGrid (R z.1) a (2^k) (2^k) z.2)
      (fun z : P × Energy m => energyLimit (R z.1) a z.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have h := dyadic_inv_tendsto.const_mul (‖rowGaussianEnergy m‖ ^ 2 * ((m : ℝ) * M))
    rw [mul_zero] at h
    filter_upwards [h.eventually_lt_const hε] with k hk z
    rw [Real.dist_eq, abs_sub_comm]
    exact (energyGrid_error (R z.1) (hR z.1) M (hM z.1) a z.2 (n := 2^k) (by positivity)).trans_lt hk
  exact hu.continuous (Eventually.of_forall (fun _ => energyGrid_continuous R μ hμ hc a _ _)).frequently

private theorem energyLimit_value_bound {m : ℕ} (M : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : CascadeRow m), AdmissibleRow R →
      (∀ i, LipschitzWith M (R.clock i)) → ∀ a H, ‖energyLimit R a H‖ ≤ C + ‖H‖ := by
  let V : Energy m → ℝ := SpinGlass.AT.gtStateLogPartition (fun _ => 0)
  let A := ‖rowGaussianEnergy m‖ ^ 2 * ((m : ℝ) * M)
  let B := ‖rowGaussianEnergy m‖ * Real.sqrt ((m : ℝ) * M) *
    (∫ z : Field m, ‖z‖ ∂stdGaussian (Field m))
  have hi : 0 ≤ ∫ z : Field m, ‖z‖ ∂stdGaussian (Field m) := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨A + A + B + ‖V 0‖, by dsimp only [A]; positivity, fun R hR hM a H => ?_⟩
  have hm i := (hR.2.2.2 i).2.1
  have hclock : rowClockIncrement R a 1 ≤ (m : ℝ) * M := by
    have ht := rowClockIncrement_le_of_gap R hm (fun _ => M) hM
      (show a ≤ 1 from a.2.2) (show (1 : ℝ) - a ≤ 1 by linarith [a.2.1])
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using ht
  have hgrid : energyGrid R a 1 1 H =
      finiteStateGaussianStep (Paper.parisiCDF R.μ a) (rowGaussianInput R a 1) V H := by
    unfold energyGrid finiteStateGaussianTerminalCascade
    rw [finiteStateGaussianCascade]
    simp only [rowGridLevel_zero' a 1, rowGridLevel_last a (Nat.zero_lt_succ 0)]
    rfl
  have h₁ := energyGrid_error R hR M hM a H (n := 1) (by decide)
  rw [hgrid, Nat.cast_one, div_one, mul_one, abs_sub_comm] at h₁
  have h₀ : LipschitzWith 1 V := finiteStateGaussianTerminal_lipschitz _
  have h₂ := rowGaussianStep_mass_abs_sub_le R hm (show a ≤ 1 from a.2.2) V h₀
    ((SpinGlass.AT.contDiff_gtStateLogPartition _).of_le (by norm_num))
    H (Paper.parisiCDF R.μ a) 0 (Paper.parisiCDF_nonneg _ _) le_rfl
  rw [sub_zero, abs_of_nonneg (Paper.parisiCDF_nonneg _ _)] at h₂
  have h₂' : _ ≤ A := h₂.trans
    ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg _)
        (rowClockIncrement_nonneg R hm (show a ≤ 1 from a.2.2))) (Paper.parisiCDF_le_one _ _)).trans
      (mul_le_mul_of_nonneg_left hclock (sq_nonneg _)))
  have h₃ := (rowGaussianStep_zero_mass_abs_sub_le R hm (show a ≤ 1 from a.2.2) V h₀ H).trans
    (show _ ≤ B by unfold B; gcongr)
  have h₄ := h₀.norm_sub_le H 0
  simp only [sub_zero, NNReal.coe_one, one_mul, Real.norm_eq_abs] at h₄
  change _ ≤ A at h₁
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have ht₁ := abs_sub_le (energyLimit R a H)
    (finiteStateGaussianStep (Paper.parisiCDF R.μ a) (rowGaussianInput R a 1) V H) 0
  have ht₂ := abs_sub_le (finiteStateGaussianStep (Paper.parisiCDF R.μ a) (rowGaussianInput R a 1) V H)
    (finiteStateGaussianStep 0 (rowGaussianInput R a 1) V H) 0
  have ht₃ := abs_sub_le (finiteStateGaussianStep 0 (rowGaussianInput R a 1) V H) (V H) 0
  have ht₄ := abs_sub_le (V H) (V 0) 0
  simp only [sub_zero] at ht₁ ht₂ ht₃ ht₄
  linarith only [h₁, h₂', h₃, h₄, ht₁, ht₂, ht₃, ht₄]

section Calculus

variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private structure UniformSpatial (f : P → E → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (f p)
  bound : ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 ≤ C ∧ ∀ p x, ‖iteratedFDeriv ℝ j (f p) x‖ ≤ C

private theorem UniformSpatial.reindex {Q : Type} {f : P → E → ℝ} (hf : UniformSpatial f)
    (g : Q → P) : UniformSpatial (fun q => f (g q)) :=
  ⟨fun q => hf.smooth (g q), fun j hj => by
    obtain ⟨C, hC, h⟩ := hf.bound j hj
    exact ⟨C, hC, fun q => h (g q)⟩⟩

private theorem UniformSpatial.add {f g : P → E → ℝ} (hf : UniformSpatial f) (hg : UniformSpatial g) :
    UniformSpatial (fun p x => f p x + g p x) := by
  refine ⟨fun p => (hf.smooth p).add (hg.smooth p), fun j hj => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.bound j hj
  obtain ⟨B, hB, hb⟩ := hg.bound j hj
  refine ⟨C + B, add_nonneg hC hB, fun p x => ?_⟩
  rw [fun_iteratedFDeriv_add_apply ((hf.smooth p).of_le (by simp)).contDiffAt
    ((hg.smooth p).of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h p x) (hb p x))

private theorem UniformSpatial.scale {f : P → E → ℝ} (hf : UniformSpatial f)
    (c : ℝ) : UniformSpatial (fun p x => c * f p x) := by
  refine ⟨fun p => contDiff_const.mul (hf.smooth p), fun j hj => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.bound j hj
  refine ⟨‖c‖ * C, by positivity, fun p x => ?_⟩
  change ‖iteratedFDeriv ℝ j (fun x => c • f p x) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hf.smooth p).of_le (by simp)).contDiffAt, norm_smul]
  exact mul_le_mul_of_nonneg_left (h p x) (norm_nonneg _)

private theorem UniformSpatial.sub {f g : P → E → ℝ} (hf : UniformSpatial f) (hg : UniformSpatial g) :
    UniformSpatial (fun p x => f p x - g p x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

private theorem UniformSpatial.affine {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → F → ℝ} (hf : UniformSpatial f)
    (L : E →L[ℝ] F) (u : P → F) :
    UniformSpatial (fun p x => f p (L x + u p)) := by
  refine ⟨fun p => (hf.smooth p).comp (L.contDiff.add contDiff_const), fun j hj => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.bound j hj
  refine ⟨C * ‖L‖ ^ j, by positivity, fun p x => ?_⟩
  let g := fun y => f p (y + u p)
  have hg : ContDiff ℝ ∞ g := (hf.smooth p).comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ j (g ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hh : iteratedFDeriv ℝ j g (L x) = iteratedFDeriv ℝ j (f p) (L x + u p) :=
    iteratedFDeriv_comp_add_right j (u p) (L x)
  rw [hh]
  exact mul_le_mul_of_nonneg_right (h p _) (by positivity)

private theorem UniformSpatial.linear (L : E →L[ℝ] ℝ) :
    UniformSpatial (fun _ : P => L) := by
  have h := boundedPositiveJets_linear L
  exact ⟨fun _ => h.1, fun j hj => by
    obtain ⟨C, hC, hb⟩ := h.2 j hj
    exact ⟨C, hC, fun _ => hb⟩⟩

private theorem UniformSpatial.zero : UniformSpatial (fun (_ : P) (_ : E) => 0) :=
  UniformSpatial.linear (0 : E →L[ℝ] ℝ)

variable [FiniteDimensional ℝ E]

private theorem stronglyMeasurable_spatialDeriv {Ω F : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Ω → E → F)
    (hd : ∀ sample, Differentiable ℝ (f sample)) (hm : ∀ x, StronglyMeasurable (fun sample => f sample x)) (x : E) :
    StronglyMeasurable (fun sample => fderiv ℝ (f sample) x) := by
  let v := Module.finBasis ℝ E
  let t (n : ℕ) : ℝ := 1 / (n + 1)
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, .of_forall fun n => by
      have hp : 0 < t n := by dsimp only [t]; positivity
      exact hp.ne'⟩
    have h := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    simpa only [t, Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using h
  have hdir (w : E) : StronglyMeasurable (fun sample => fderiv ℝ (f sample) x w) := by
    apply stronglyMeasurable_of_tendsto atTop
      (f := fun n sample => (t n)⁻¹ • (f sample (x + t n • w) - f sample x))
    · exact fun n => ((hm _).sub (hm _)).const_smul _
    · apply tendsto_pi_nhds.mpr
      intro sample
      have h : HasDerivAt (fun u : ℝ => f sample (x + u • w)) (fderiv ℝ (f sample) x w) 0 := by
        have hi := (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
        have ho : HasFDerivAt (f sample) (fderiv ℝ (f sample) x) (x + id (0 : ℝ) • w) := by
          simpa only [id_eq, zero_smul, add_zero] using (hd sample x).hasFDerivAt
        simpa [Function.comp_def] using ho.comp_hasDerivAt 0 hi
      simpa only [zero_add, zero_smul, add_zero, Function.comp_def] using h.tendsto_slope_zero.comp ht
  let L (i : Fin (Module.finrank ℝ E)) :=
    ContinuousLinearMap.smulRightL ℝ E F ((v.coord i).toContinuousLinearMap)
  have he (sample : Ω) : fderiv ℝ (f sample) x = ∑ i, L i (fderiv ℝ (f sample) x (v i)) := by
    ext y
    change fderiv ℝ (f sample) x y =
      (∑ i, L i (fderiv ℝ (f sample) x (v i))) y
    rw [sum_apply]
    conv_lhs => rw [← v.sum_repr y]
    rw [map_sum]
    rw [show (fun i => fderiv ℝ (f sample) x (v.repr y i • v i)) =
      (fun i => (L i (fderiv ℝ (f sample) x (v i))) y) by
        funext i
        rw [map_smul]
        rfl]
  rw [funext he]
  have hmSum := Finset.stronglyMeasurable_sum Finset.univ (fun i _ =>
    (L i).continuous.comp_stronglyMeasurable (hdir (v i)))
  convert hmSum using 1
  funext sample
  rw [Finset.sum_apply]

private theorem stronglyMeasurable_spatialJet {Ω : Type} [MeasurableSpace Ω]
    (f : Ω → E → ℝ) (hs : ∀ sample, ContDiff ℝ ∞ (f sample))
    (hm : ∀ x, StronglyMeasurable (fun sample => f sample x)) (j : ℕ) (x : E) :
    StronglyMeasurable (fun sample => iteratedFDeriv ℝ j (f sample) x) := by
  induction j generalizing x with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] using
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp_stronglyMeasurable (hm x)
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℝ).symm.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_spatialDeriv (fun sample => iteratedFDeriv ℝ j (f sample))
        (fun sample y => (hs sample).differentiable_iteratedFDeriv (m := j)
          (by exact_mod_cast WithTop.coe_lt_top j) (x := y)) ih x)

private theorem integral_spatial_jets {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : E → Ω → ℝ) (hs : ∀ sample, ContDiff ℝ ∞ (fun x => f x sample))
    (hm : ∀ x, StronglyMeasurable (f x))
    (hb : ∀ x, ∃ s ∈ 𝓝 x, ∃ B : ℕ → Ω → ℝ,
      (∀ j, Integrable (B j) μ) ∧
      ∀ j y, y ∈ s → ∀ sample, ‖iteratedFDeriv ℝ j (fun u => f u sample) y‖ ≤ B j sample) :
    ContDiff ℝ ∞ (fun x => ∫ sample, f x sample ∂μ) ∧
    ∀ j x, iteratedFDeriv ℝ j (fun y => ∫ sample, f y sample ∂μ) x =
      ∫ sample, iteratedFDeriv ℝ j (fun y => f y sample) x ∂μ := by
  have hmeas j x := (stronglyMeasurable_spatialJet (fun sample x => f x sample) hs hm j x).aestronglyMeasurable (μ := μ)
  have hbound N x : ∃ s ∈ 𝓝 x, ∃ B : ℕ → Ω → ℝ,
      (∀ j, j ≤ N → Integrable (B j) μ) ∧
      ∀ j, j ≤ N → ∀ y ∈ s, ∀ sample, ‖iteratedFDeriv ℝ j (fun u => f u sample) y‖ ≤ B j sample := by
    obtain ⟨s, hx, B, hi, h⟩ := hb x
    exact ⟨s, hx, B, fun j _ => hi j, fun j _ => h j⟩
  refine ⟨contDiff_infty.mpr (fun N => ?_), fun j x => ?_⟩
  · exact contDiff_integral_of_dominated_derivatives N μ f (fun sample => (hs sample).of_le (by simp))
      (fun j _ => hmeas j) (hbound N)
  · exact iteratedFDeriv_integral_of_dominated_derivatives j μ f (fun sample => (hs sample).of_le (by simp))
      (fun i _ => hmeas i) (hbound j) j le_rfl x

end Calculus

private def edgeLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) (w : VectorBrownianSample m) : ℝ :=
  if a = b then 0 else
    (R.μ : Measure Level).real (Iio b) * rowPotential R g b (edgeField R a x w b) -
      Paper.parisiCDF R.μ a * rowPotential R g a x -
      ∫ q in Ioo a b, rowPotential R g q (edgeField R a x w q) ∂
        QuantitativeFollowup.parisiFreeMeasure R.μ R.s

set_option maxHeartbeats 500000 in
private theorem measurable_edgeLogDensity {m : ℕ} (R : CascadeRow m) (a b : Level)
    (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : RowEntrance m × VectorBrownianSample m =>
      edgeLogDensity R z.1.1 a b z.1.2 z.2) := by
  let ψ : RowEntrance m × VectorBrownianSample m → RowEdgeParameters m × VectorBrownianSample m :=
    fun z => ((z.1.1, a, b, z.1.2), z.2)
  have hψ : Measurable ψ := by dsimp only [ψ]; fun_prop
  have h := (measurable_rowEdgeDensity R hc (Marked.measurable_rowPotential R hc)).comp hψ
  have he (z : RowEntrance m × VectorBrownianSample m) :
      Real.log ((Function.uncurry (rowEdgeDensity R) (ψ z)).toReal) =
        edgeLogDensity R z.1.1 a b z.1.2 z.2 := by
    change Real.log (ENNReal.ofReal (Real.exp (edgeLogDensity R z.1.1 a b z.1.2 z.2))).toReal = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hm : Measurable (fun z => Real.log ((Function.uncurry (rowEdgeDensity R) (ψ z)).toReal)) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp h)
  exact (funext he) ▸ hm

private def terminalLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) : ℝ :=
  rowEnergy R g x σ - Real.log (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ))

private theorem terminalLogDensity_exp {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (x : Fin m → ℝ) (σ : Configuration m) :
    Real.exp (terminalLogDensity R g x σ) =
      Real.exp (rowEnergy R g x σ) / (∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)) := by
  rw [terminalLogDensity, Real.exp_sub, Real.exp_log]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem measurable_terminalLogDensity {m : ℕ} (R : CascadeRow m) :
    Measurable (fun z : RowEntrance m × Configuration m => terminalLogDensity R z.1.1 z.1.2 z.2) := by
  apply measurable_from_prod_countable_left
  intro σ
  exact (measurable_rowEnergy R σ).sub (Real.measurable_log.comp
    (Finset.measurable_sum _ fun τ _ => (measurable_rowEnergy R τ).exp))

private def continuationLogDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) : (Fin m → ℝ) → RowRecords m T → ℝ :=
  match T with
  | .leaf => fun x σ => terminalLogDensity R g x σ
  | .fork U V => fun x z => continuationLogDensity R g q U x z.1 + continuationLogDensity R g q V x z.2
  | @FiniteTerminalGenealogy.advance j U => fun x z => edgeLogDensity R g (q (j+1)) (q j) x z.1 +
      continuationLogDensity R g q U (edgeField R (q (j+1)) x z.1 (q j)) z.2
termination_by structural T

private theorem measurable_continuationLogDensity {m j : ℕ} (R : CascadeRow m)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (fun z : RowEntrance m × RowRecords m T =>
      continuationLogDensity R z.1.1 q T z.1.2 z.2) := by
  induction T with
  | leaf => exact measurable_terminalLogDensity R
  | fork U V ihU ihV =>
    simp only [continuationLogDensity]
    exact (ihU.comp (measurable_fst.prodMk measurable_snd.fst)).add
      (ihV.comp (measurable_fst.prodMk measurable_snd.snd))
  | @advance j U ih =>
    simp only [continuationLogDensity]
    have hm := measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : RowEntrance m × RowRecords m (.advance U) => z.2.1))
    exact ((measurable_edgeLogDensity R (q (j+1)) (q j) hc).comp hm).add
      (ih.comp (((measurable_advanceRowEntrance R (q (j+1)) (q j)).comp hm).prodMk measurable_snd.snd))

private theorem referenceContinuation_finite (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (referenceContinuation m T) := by
  induction T with
  | leaf => rw [referenceContinuation]; infer_instance
  | fork U V ihU ihV => rw [referenceContinuation]; infer_instance
  | advance U ih => rw [referenceContinuation]; infer_instance

set_option maxHeartbeats 900000 in
private theorem continuation_reference_density {m j : ℕ} (R : CascadeRow m)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i))
    (g : Couplings m) (x : Fin m → ℝ) :
    treeContinuation R g q T x = (referenceContinuation m T).withDensity
      (fun z => ENNReal.ofReal (Real.exp (continuationLogDensity R g q T x z))) := by
  induction T generalizing x with
  | leaf =>
    simp only [treeContinuation, referenceContinuation, continuationLogDensity, rowGibbs,
      terminalLogDensity_exp]
  | fork U V ihU ihV =>
    have := referenceContinuation_finite m U
    have := referenceContinuation_finite m V
    have hm (j : ℕ) (W : FiniteTerminalGenealogy j) :
        Measurable (fun z => ENNReal.ofReal (Real.exp (continuationLogDensity R g q W x z))) :=
      ((measurable_continuationLogDensity R q W hc).comp
        (measurable_prodMk_left (x := (g,x)))).exp.ennreal_ofReal
    rw [treeContinuation, ihU, ihV, prod_withDensity (hm _ U) (hm _ V)]
    simp only [referenceContinuation, continuationLogDensity, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  | @advance j U ih =>
    let b := q j
    let a := q (j+1)
    let μ := vectorBrownianMeasure m
    let ν := referenceContinuation m U
    have : IsFiniteMeasure ν := referenceContinuation_finite m U
    let f := fun w => ENNReal.ofReal (Real.exp (edgeLogDensity R g a b x w))
    let F := fun (w : VectorBrownianSample m) (z : RowRecords m U) =>
      ENNReal.ofReal (Real.exp (continuationLogDensity R g q U (edgeField R a x w b) z))
    have hf : Measurable f :=
      ((measurable_edgeLogDensity R a b hc).comp
        (measurable_prodMk_left (x := (g,x)))).exp.ennreal_ofReal
    have harg : Measurable (fun z : VectorBrownianSample m × RowRecords m U => ((g,x),z.1)) :=
      measurable_const.prodMk measurable_fst
    have hF : Measurable (Function.uncurry F) :=
      ((measurable_continuationLogDensity R q U hc).comp
        (((measurable_advanceRowEntrance R a b).comp harg).prodMk measurable_snd)).exp.ennreal_ofReal
    let κ := Kernel.const (VectorBrownianSample m) ν
    have : IsSFiniteKernel (κ.withDensity F) :=
      Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)
    have h : treeContinuation R g q (.advance U) x = (μ.withDensity f) ⊗ₘ (κ.withDensity F) := by
      rw [measure_compProd_eq_bind_record, treeContinuation]
      change Measure.bind (μ.withDensity f) _ = Measure.bind (μ.withDensity f) _
      congr 1
      funext w
      rw [Kernel.withDensity_apply _ hF, Kernel.const_apply, ih]
    rw [h, Measure.withDensity_compProd_withDensity hf hF, Measure.compProd_const]
    simp only [μ, ν, f, F, a, b, referenceContinuation, continuationLogDensity,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private def rawLogDensity {m j : ℕ} (R : CascadeRow m) (Q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (z : Couplings m × RowRecords m T) : ℝ :=
  R.s * rowPotential R z.1 0 0 + continuationLogDensity R z.1 Q T 0 z.2

private theorem measurable_rawLogDensity {m j : ℕ} (R : CascadeRow m) (Q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (rawLogDensity R Q T) := by
  exact (((Marked.measurable_rowPotential R hc).comp
    (measurable_fst.prodMk (measurable_const (a := ((0 : Level), (0 : Fin m → ℝ)))))).const_mul _).add
    ((measurable_continuationLogDensity R Q T hc).comp
      ((measurable_fst.prodMk (measurable_const (a := (0 : Fin m → ℝ)))).prodMk measurable_snd))

private theorem raw_reference_density {m j : ℕ} (R : CascadeRow m) (Q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i)) :
    rawLaw R Q T = ((couplingLaw m).prod (referenceContinuation m T)).withDensity
      (fun z => ENNReal.ofReal (Real.exp (rawLogDensity R Q T z) / rootNormalizer R)) := by
  let μ := couplingLaw m
  let ν := referenceContinuation m T
  have : IsFiniteMeasure ν := referenceContinuation_finite m T
  let f : Couplings m → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)
  let F : Couplings m → RowRecords m T → ℝ≥0∞ := fun g w =>
    ENNReal.ofReal (Real.exp (continuationLogDensity R g Q T 0 w))
  have hf : Measurable f :=
    ((((Marked.measurable_rowPotential R hc).comp
      (measurable_id.prodMk (measurable_const (a := ((0 : Level), (0 : Fin m → ℝ)))))).const_mul _).exp.div_const _).ennreal_ofReal
  have hF : Measurable (Function.uncurry F) :=
    ((measurable_continuationLogDensity R Q T hc).comp
      ((measurable_fst.prodMk (measurable_const (a := (0 : Fin m → ℝ)))).prodMk measurable_snd)).exp.ennreal_ofReal
  let κ := Kernel.const (Couplings m) ν
  have : IsSFiniteKernel (κ.withDensity F) :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun _ _ => ENNReal.ofReal_ne_top)
  have he : rawLaw R Q T = (μ.withDensity f) ⊗ₘ (κ.withDensity F) := by
    rw [measure_compProd_eq_bind_record, rawLaw]
    change Measure.bind (μ.withDensity f) _ = Measure.bind (μ.withDensity f) _
    congr 1
    funext g
    rw [Kernel.withDensity_apply _ hF, Kernel.const_apply, continuation_reference_density R Q T hc]
  rw [he, Measure.withDensity_compProd_withDensity hf hF, Measure.compProd_const]
  congr 1
  funext z
  simp only [f, F, rawLogDensity, Real.exp_add]
  rw [mul_comm _ (ENNReal.ofReal (Real.exp (continuationLogDensity _ _ _ _ _ _))),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

private theorem unnormalized_integral {m j : ℕ} (R : CascadeRow m) (Q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i)) (hpos : 0 < rootNormalizer R)
    (F : Couplings m × RowRecords m T → ℝ) :
    rootNormalizer R * (∫ w, F w ∂rawLaw R Q T) =
      ∫ w, Real.exp (rawLogDensity R Q T w) * F w
        ∂(couplingLaw m).prod (referenceContinuation m T) := by
  rw [raw_reference_density R Q T hc, integral_withDensity_eq_integral_toReal_smul
    ((measurable_rawLogDensity R Q T hc).exp.div_const _).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun w => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hpos.le), smul_eq_mul]
    field_simp

private theorem unnormalized_density_integrable {m j : ℕ} (R : CascadeRow m) (Q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (hc : ∀ i, Measurable (R.clock i)) (hpos : 0 < rootNormalizer R)
    [IsProbabilityMeasure (rawLaw R Q T)] :
    Integrable (fun w => Real.exp (rawLogDensity R Q T w))
      ((couplingLaw m).prod (referenceContinuation m T)) := by
  let μ := (couplingLaw m).prod (referenceContinuation m T)
  let f := fun w => Real.exp (rawLogDensity R Q T w) / rootNormalizer R
  have hμ : μ.withDensity (fun w => ENNReal.ofReal (f w)) Set.univ < ⊤ := by
    rw [← raw_reference_density R Q T hc]
    simp
  have hi : Integrable f μ := by
    refine ⟨((measurable_rawLogDensity R Q T hc).exp.div_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hpos.le), f] using hμ
  convert hi.const_mul (rootNormalizer R) using 1
  funext w
  exact (mul_div_cancel₀ _ hpos.ne').symm

private abbrev ClockBand (δ : ℝ) := Icc (-δ) δ
private abbrev EnteringField (m : ℕ) := Fin m → ℝ

private def fieldLinear (m : ℕ) : EnteringField m →L[ℝ] Energy m :=
  (rowGaussianEnergy m).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap

private def disorderEnergy (D : Trial) : Couplings (D.N + 1) →L[ℝ] Energy (D.N + 1) :=
  ∑ e : Edge (D.N + 1), (ContinuousLinearMap.proj e).smulRight
    (WithLp.toLp 2 fun σ : Configuration (D.N + 1) =>
      Real.sqrt ((columnRow D (fun _ => 0)).bondVar e) *
        Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))

private theorem retimedEnergy_eq (D : Trial) (b : ℝ) (x : Field D.N) (g : Couplings (D.N + 1))
    (y : EnteringField (D.N + 1)) :
    WithLp.toLp 2 (rowEnergy (retimedShiftRow D b x) g y) =
      shiftEnergy D x + (fieldLinear _ y + disorderEnergy D g) := by
  rw [retimedEnergy, add_comm (WithLp.toLp 2 (rowEnergy (retimedShiftRow D b 0) g y)) (shiftEnergy D x)]
  congr 1
  ext σ
  change rowEnergy (retimedShiftRow D b 0) g y σ =
    rowGaussianEnergy (D.N+1) (WithLp.toLp 2 y) σ + EuclideanSpace.proj σ (disorderEnergy D g)
  simp only [rowEnergy, rowGaussianEnergy_apply, disorderEnergy, sum_apply, map_sum,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have he : (retimedShiftRow D b 0).bondShift e = 0 := by
    simp only [retimedShiftRow, columnRow, PiLp.zero_apply, dite_eq_ite, ite_self]
  rw [he, add_zero]
  change _ = g e * (Real.sqrt ((columnRow D (fun _ => 0)).bondVar e) *
    Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))
  change ((Real.sqrt ((columnRow D (fun _ => 0)).bondVar e) * g e) * _ * _) = _
  ring

private theorem retimedPotential_eq (D : Trial) (b : ℝ) (x : Field D.N)
    (g : Couplings (D.N + 1)) (a : Level) (y : EnteringField (D.N + 1)) :
    rowPotential (retimedShiftRow D b x) g a y =
      energyLimit (retimedShiftRow D b 0) a (shiftEnergy D x + (fieldLinear _ y + disorderEnergy D g)) := by
  rw [row_eq_energyLimit, retimedEnergy_eq D b x g y]
  rw [energyLimit_congr (R := retimedShiftRow D b x) (S := retimedShiftRow D b 0) rfl rfl]

private theorem retimedShiftRow_profile (D : Trial) (b : ℝ) (x : Field D.N) :
    (retimedShiftRow D b x).μ = D.profile.val := rfl

private theorem retimedShiftRow_floor (D : Trial) (b : ℝ) (x : Field D.N) :
    (retimedShiftRow D b x).s = D.s := rfl

private theorem retimedShiftRow_edgeField (D : Trial) (b : ℝ) (x : Field D.N) :
    edgeField (retimedShiftRow D b x) = edgeField (retimedShiftRow D b 0) := rfl

private theorem retimedClock_continuous (D : Trial) {δ : ℝ} (i : Fin (D.N+1)) (a : Level) :
    Continuous (fun b : ClockBand δ => (retimedShiftRow D b 0).clock i a) := by
  by_cases hi : i.val = D.N
  · simp only [retimedShiftRow, hi, ite_true]
    exact continuous_const.sub (continuous_subtype_val.mul continuous_const)
  · simp only [retimedShiftRow, hi, ite_false]
    exact continuous_const

private theorem continuous_retimedEdgeField {D : Trial} {δ : ℝ} (a q : Level)
    (w : VectorBrownianSample (D.N+1)) :
    Continuous (fun z : ClockBand δ × EnteringField (D.N+1) =>
      edgeField (retimedShiftRow D z.1 0) a z.2 w q) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_snd).add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp (((retimedClock_continuous D i q).sub
      (retimedClock_continuous D i a)).comp continuous_fst)))

open private uniform_grid_at_one from SKUpper.Marked.DyadicRowLimit

private theorem rowPotential_one {m : ℕ} (R : CascadeRow m) (g : Couplings m) (y : EnteringField m) :
    rowPotential R g 1 y = Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g y σ)) := by
  unfold rowPotential
  simp only [uniform_grid_at_one, gridPotential]
  exact tendsto_const_nhds.limUnder_eq

private theorem uniform_integral {P E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : P × Ω → E → ℝ) (hf : UniformSpatial f)
    (hm : ∀ p x, Measurable (fun q => f (p,q) x))
    (hzero : ∀ p, ∃ C : ℝ, ∀ q, ‖f (p,q) 0‖ ≤ C) :
    UniformSpatial (fun p x => ∫ q, f (p,q) x ∂μ) := by
  choose B hB hb using fun j : ℕ => hf.bound (j+1) (by omega)
  have hLip (p : P) (q : Ω) : LipschitzWith (B 0).toNNReal (f (p,q)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hf.smooth (p,q)).differentiable (by simp))
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (hB 0), ← norm_iteratedFDeriv_one]
    exact hb 0 (p,q) x
  have hI (p : P) := integral_spatial_jets μ (fun x q => f (p,q) x) (fun q => hf.smooth (p,q))
    (fun x => (hm p x).stronglyMeasurable)
  have hdom (p : P) (x : E) : ∃ s ∈ 𝓝 x, ∃ K : ℕ → Ω → ℝ,
      (∀ j, Integrable (K j) μ) ∧ ∀ j y, y ∈ s → ∀ q,
        ‖iteratedFDeriv ℝ j (f (p,q)) y‖ ≤ K j q := by
    obtain ⟨C, hC⟩ := hzero p
    let F : ℕ → ℝ | 0 => C + B 0 * (‖x‖ + 1) | j+1 => B j
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, fun j _ => F j,
      fun j => integrable_const _, ?_⟩
    intro j y hy q
    cases j with
    | succ j => exact hb j (p,q) y
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hh := (hLip p q).norm_sub_le y 0
      rw [Real.coe_toNNReal _ (hB 0), sub_zero] at hh
      have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
        have h := (Metric.mem_ball.mp hy).le
        rw [dist_eq_norm] at h
        have ht := norm_add_le (y - x) x
        rw [sub_add_cancel] at ht
        linarith
      exact (norm_le_norm_sub_add _ _).trans ((add_le_add
        (hh.trans (mul_le_mul_of_nonneg_left hy' (hB 0))) (hC q)).trans_eq (add_comm _ _))
  have he p := hI p (hdom p)
  refine ⟨fun p => (he p).1, fun j hj => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  refine ⟨μ.real univ * B j, mul_nonneg ENNReal.toReal_nonneg (hB j), fun p x => ?_⟩
  rw [(he p).2]
  have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) (B j))
    (.of_forall fun q => hb j (p,q) x)
  simpa only [integral_const, smul_eq_mul] using h

section RowJets

variable {D : Trial} {δ : ℝ} {M : ℝ≥0}
variable (band : ∀ b : ClockBand δ, AdmissibleRow (retimedShiftRow D b 0) ∧
  ∀ i, LipschitzWith M ((retimedShiftRow D b 0).clock i))

include band

private theorem retimedPotential_jets :
    UniformSpatial (fun (p : ClockBand δ × Couplings (D.N+1) × Level × EnteringField (D.N+1)) x =>
      rowPotential (retimedShiftRow D p.1 x) p.2.1 p.2.2.1 p.2.2.2) := by
  let U (p : ClockBand δ × Level) := energyLimit (retimedShiftRow D p.1 0) p.2
  have hu : UniformSpatial U := by
    have h (p : ClockBand δ × Level) := energyLimit_smooth (retimedShiftRow D p.1 0) (band p.1).1 M (band p.1).2 p.2
    refine ⟨fun p => (h p).1, fun j hj => ⟨_, finiteStateSpatialJetBound_nonneg _ _ _, fun p => (h p).2 j hj⟩⟩
  simpa only [retimedPotential_eq] using
    (hu.reindex (fun p : ClockBand δ × Couplings (D.N+1) × Level × EnteringField (D.N+1) =>
      (p.1,p.2.2.1))).affine (shiftEnergy D)
        (fun p => fieldLinear _ p.2.2.2 + disorderEnergy D p.2.1)

private theorem continuous_retimedPotential (g : Couplings (D.N+1)) (a : Level) :
    Continuous (fun z : ClockBand δ × EnteringField (D.N+1) × Field D.N =>
      rowPotential (retimedShiftRow D z.1 z.2.2) g a z.2.1) := by
  simp only [retimedPotential_eq]
  have h := energyLimit_continuous (fun b : ClockBand δ => retimedShiftRow D b 0)
    D.profile.val (fun _ => rfl) (retimedClock_continuous D)
    (fun b => (band b).1) M (fun b => (band b).2) a
  let L (z : ClockBand δ × EnteringField (D.N+1) × Field D.N) : ClockBand δ × Energy (D.N+1) :=
    (z.1, shiftEnergy D z.2.2 + (fieldLinear _ z.2.1 + disorderEnergy D g))
  have hL : Continuous L := continuous_fst.prodMk (((shiftEnergy D).continuous.comp continuous_snd.snd).add
    (((fieldLinear (D.N+1)).continuous.comp continuous_snd.fst).add continuous_const))
  refine (h.comp hL).congr fun z => ?_
  rfl

private theorem retimedPotential_value_bound :
    ∃ C, 0 ≤ C ∧ ∀ (b : ClockBand δ) x g a y,
      ‖rowPotential (retimedShiftRow D b x) g a y‖ ≤
        C + (‖shiftEnergy D x‖ + (‖fieldLinear (D.N+1)‖ * ‖y‖ + ‖disorderEnergy D g‖)) := by
  obtain ⟨C, hC, h⟩ := energyLimit_value_bound (m := D.N+1) M
  refine ⟨C, hC, fun b x g a y => ?_⟩
  rw [retimedPotential_eq]
  let A := shiftEnergy D x
  let B := fieldLinear (D.N+1) y
  let G := disorderEnergy D g
  refine (h _ (band b).1 (band b).2 a _).trans (add_le_add le_rfl ?_)
  change ‖A + (B + G)‖ ≤ ‖A‖ + (‖fieldLinear (D.N+1)‖ * ‖y‖ + ‖G‖)
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ((fieldLinear (D.N+1)).le_opNorm y) le_rfl)))

private theorem retimedNoise_bound (w : VectorBrownianSample (D.N+1)) :
    ∃ C, 0 ≤ C ∧ ∀ (b : ClockBand δ) a q,
      ‖edgeField (retimedShiftRow D b 0) a 0 w q‖ ≤ C := by
  let F (t : Fin (D.N+1) → Icc (0 : ℝ≥0) M) : EnteringField (D.N+1) :=
    fun i => Paper.canonicalBrownian (t i) (w i)
  have hF : Continuous F := continuous_pi fun i =>
    (Paper.continuous_canonicalBrownian (w i)).comp (continuous_subtype_val.comp (continuous_apply i))
  have : CompactSpace (Icc (0 : ℝ≥0) M) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨C,hC⟩ := (isCompact_range hF.norm).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun b a q => ?_⟩
  let R := retimedShiftRow D b 0
  have hclock (i) (v : Level) : R.clock i v ∈ Icc (0 : ℝ) (M : ℝ) := by
    have h0 := ((band b).1.2.2.2 i).1
    have hmono := ((band b).1.2.2.2 i).2.1
    have hnon := hmono (show (0 : Level) ≤ v from v.2.1)
    rw [h0] at hnon
    have hh := ((band b).2 i).dist_le_mul v 0
    rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg hnon] at hh
    have hd : dist v 0 ≤ 1 := by
      simpa only [Subtype.dist_eq, Real.dist_eq, show ((0 : Level) : ℝ) = 0 from rfl,
        sub_zero, abs_of_nonneg v.2.1] using v.2.2
    exact ⟨hnon, hh.trans (mul_le_of_le_one_right M.coe_nonneg hd)⟩
  let t : Fin (D.N+1) → Icc (0 : ℝ≥0) M := fun i =>
    ⟨(R.clock i q - R.clock i a).toNNReal, zero_le, by
      rw [← Real.toNNReal_coe (r := M)]
      exact Real.toNNReal_mono ((sub_le_self _ (hclock i a).1).trans (hclock i q).2)⟩
  have he : edgeField R a 0 w q = F t := by ext i; simp [F, t, edgeField]
  rw [he]
  exact (hC ⟨t, rfl⟩).trans (le_max_right _ _)

private theorem retimedEdgeField_bound (w : VectorBrownianSample (D.N+1)) :
    ∃ C, 0 ≤ C ∧ ∀ (b : ClockBand δ) a q y,
      ‖edgeField (retimedShiftRow D b 0) a y w q‖ ≤ ‖y‖ + C := by
  obtain ⟨C, hC, h⟩ := retimedNoise_bound band w
  refine ⟨C, hC, fun b a q y => ?_⟩
  have he : edgeField (retimedShiftRow D b 0) a y w q =
      y + edgeField (retimedShiftRow D b 0) a 0 w q := by
    ext i
    simp [edgeField]
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (h b a q))

private theorem measurable_retimedEdgePotential
    (b : ClockBand δ) (g : Couplings (D.N+1)) (y : EnteringField (D.N+1)) (x : Field D.N)
    (a : Level) (w : VectorBrownianSample (D.N+1)) :
    Measurable (fun q => rowPotential (retimedShiftRow D b x) g q
      (edgeField (retimedShiftRow D b 0) a y w q)) := by
  let R := retimedShiftRow D b x
  have hc i : Measurable (R.clock i) := ((band b).2 i).continuous.measurable
  exact (Marked.measurable_rowPotential R hc).comp (measurable_const.prodMk
    (measurable_id.prodMk ((measurable_edgeField R hc).comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))))))

private theorem retimedEdgeLog_jets (a a' : Level) :
    UniformSpatial (fun (p : ClockBand δ × Couplings (D.N+1) × EnteringField (D.N+1) ×
      VectorBrownianSample (D.N+1)) x =>
      edgeLogDensity (retimedShiftRow D p.1 x) p.2.1 a a' p.2.2.1 p.2.2.2) := by
  by_cases h : a = a'
  · simpa only [edgeLogDensity, ite_eq_left h] using UniformSpatial.zero
  let P := ClockBand δ × Couplings (D.N+1) × EnteringField (D.N+1) × VectorBrownianSample (D.N+1)
  let f (z : P × Level) (x : Field D.N) :=
    rowPotential (retimedShiftRow D z.1.1 x) z.1.2.1 z.2
      (edgeField (retimedShiftRow D z.1.1 0) a z.1.2.2.1 z.1.2.2.2 z.2)
  have hU := retimedPotential_jets band
  have hf : UniformSpatial f := hU.reindex (fun z : P × Level =>
    (z.1.1,z.1.2.1,z.2,edgeField (retimedShiftRow D z.1.1 0) a z.1.2.2.1 z.1.2.2.2 z.2))
  let ν := freeMeasure D
  have : IsFiniteMeasure ν := parisiFreeMeasure_finite _ _
  have hI : UniformSpatial (fun p x => ∫ q in Ioo a a', f (p,q) x ∂ν) := by
    apply uniform_integral (ν.restrict (Ioo a a')) f hf
    · intro p x
      exact measurable_retimedEdgePotential band p.1 p.2.1 p.2.2.1 x a p.2.2.2
    · intro p
      obtain ⟨A, hA, hbound⟩ := retimedPotential_value_bound band
      obtain ⟨C, hC, hfield⟩ := retimedEdgeField_bound band p.2.2.2
      refine ⟨A + (‖fieldLinear (D.N+1)‖ * (‖p.2.2.1‖ + C) + ‖disorderEnergy D p.2.1‖), fun q => ?_⟩
      refine (hbound p.1 0 p.2.1 q _).trans ?_
      simp only [map_zero, norm_zero, zero_add]
      exact add_le_add le_rfl (add_le_add
        (mul_le_mul_of_nonneg_left (hfield p.1 a q p.2.2.1) (norm_nonneg _)) le_rfl)
  have hh := ((hf.reindex (fun p : P => (p,a'))).scale ((D.profile.val : Measure Level).real (Iio a'))).sub
    ((hU.reindex (fun p : P => (p.1,p.2.1,a,p.2.2.1))).scale (Paper.parisiCDF D.profile.val a))
  simpa only [edgeLogDensity, ite_eq_right h, f, ν, freeMeasure,
    retimedShiftRow_profile, retimedShiftRow_floor, retimedShiftRow_edgeField] using hh.sub hI

private theorem continuous_retimedEdgeLog (g : Couplings (D.N+1)) (a a' : Level)
    (w : VectorBrownianSample (D.N+1)) :
    Continuous (fun z : ClockBand δ × EnteringField (D.N+1) × Field D.N =>
      edgeLogDensity (retimedShiftRow D z.1 z.2.2) g a a' z.2.1 w) := by
  by_cases ha : a = a'
  · simpa only [edgeLogDensity, ite_eq_left ha] using continuous_const
  let P := ClockBand δ × EnteringField (D.N+1) × Field D.N
  let f (z : P) q := rowPotential (retimedShiftRow D z.1 z.2.2) g q
    (edgeField (retimedShiftRow D z.1 0) a z.2.1 w q)
  have hf q : Continuous (fun z => f z q) := (continuous_retimedPotential band g q).comp
    (continuous_fst.prodMk
      (((continuous_retimedEdgeField a q w).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        continuous_snd.snd))
  have : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite _ _
  have hi : Continuous (fun z => ∫ q in Ioo a a', f z q ∂freeMeasure D) := by
    obtain ⟨A, hA, hb⟩ := retimedPotential_value_bound band
    obtain ⟨C, hC, hc⟩ := retimedEdgeField_bound band w
    rw [continuous_iff_continuousAt]
    intro z
    let B := A + (‖shiftEnergy D z.2.2‖ + 1 +
      (‖fieldLinear (D.N+1)‖ * (‖z.2.1‖ + 1 + C) + ‖disorderEnergy D g‖))
    refine continuousAt_of_dominated (bound := fun _ => B) ?_ ?_ (integrable_const B)
      (.of_forall fun q => (hf q).continuousAt)
    · exact .of_forall fun p => (measurable_retimedEdgePotential band p.1 g p.2.1 p.2.2 a w).aestronglyMeasurable
    · have hS : Continuous (fun p : P => ‖shiftEnergy D p.2.2‖) :=
        ((shiftEnergy D).continuous.comp continuous_snd.snd).norm
      have hY : Continuous (fun p : P => ‖p.2.1‖) := continuous_snd.fst.norm
      filter_upwards [(hS.tendsto z).eventually_lt_const (lt_add_one _),
        (hY.tendsto z).eventually_lt_const (lt_add_one _)] with p hp hy
      exact .of_forall fun q => (hb p.1 p.2.2 g q _).trans (by
        dsimp only [B]
        gcongr
        exact (hc p.1 a q p.2.1).trans (add_le_add hy.le le_rfl))
  simpa only [edgeLogDensity, ite_eq_right ha, f, freeMeasure, Pi.sub_def,
    retimedShiftRow_profile, retimedShiftRow_floor, retimedShiftRow_edgeField] using
    (((hf a').const_mul ((D.profile.val : Measure Level).real (Iio a'))).sub
      ((continuous_retimedPotential band g a).const_mul (Paper.parisiCDF D.profile.val a))).sub hi

private theorem retimedTerminalLog_jets :
    UniformSpatial (fun (p : ClockBand δ × Couplings (D.N+1) × EnteringField (D.N+1) × Configuration (D.N+1)) x =>
      terminalLogDensity (retimedShiftRow D p.1 x) p.2.1 p.2.2.1 p.2.2.2) := by
  let L (σ : Configuration (D.N+1)) : Energy (D.N+1) →L[ℝ] ℝ := EuclideanSpace.proj σ
  have hL : UniformSpatial (fun σ => L σ) := by
    refine ⟨fun σ => (L σ).contDiff, fun j hj => ⟨1, zero_le_one, fun σ x => ?_⟩⟩
    have hh : ‖L σ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      change ‖x σ‖ ≤ 1 * ‖x‖
      rw [one_mul]
      exact PiLp.norm_apply_le x σ
    simpa only [one_pow] using norm_iteratedFDeriv_linear_le (L σ) 1 le_rfl hh hj x
  let P := ClockBand δ × Couplings (D.N+1) × EnteringField (D.N+1) × Configuration (D.N+1)
  have h := (hL.reindex (fun p : P => p.2.2.2)).affine (shiftEnergy D)
    (fun p => fieldLinear _ p.2.2.1 + disorderEnergy D p.2.1)
  have he (p : P) (x : Field D.N) :
      rowEnergy (retimedShiftRow D p.1 x) p.2.1 p.2.2.1 p.2.2.2 =
      L p.2.2.2 (shiftEnergy D x + (fieldLinear _ p.2.2.1 + disorderEnergy D p.2.1)) :=
    congrArg (fun v : Energy (D.N+1) => v p.2.2.2) (retimedEnergy_eq D p.1 x p.2.1 p.2.2.1)
  simp only [terminalLogDensity, ← rowPotential_one, he]
  exact h.sub ((retimedPotential_jets band).reindex (fun p : P => (p.1,p.2.1,1,p.2.2.1)))

private theorem retimedContinuationLog_jets (Q : ℕ → Level) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    UniformSpatial (fun (p : ClockBand δ × Couplings (D.N+1) × EnteringField (D.N+1) × RowRecords (D.N+1) T) x =>
      continuationLogDensity (retimedShiftRow D p.1 x) p.2.1 Q T p.2.2.1 p.2.2.2) := by
  induction T with
  | leaf => exact retimedTerminalLog_jets band
  | fork S T hS hT =>
    let P := ClockBand δ × Couplings (D.N+1) × EnteringField (D.N+1) × RowRecords (D.N+1) (.fork S T)
    exact (hS.reindex (fun p : P => (p.1,p.2.1,p.2.2.1,p.2.2.2.1))).add
      (hT.reindex (fun p : P => (p.1,p.2.1,p.2.2.1,p.2.2.2.2)))
  | @advance j T ih =>
    let P := ClockBand δ × Couplings (D.N+1) × EnteringField (D.N+1) × RowRecords (D.N+1) (.advance T)
    exact ((retimedEdgeLog_jets band (Q (j+1)) (Q j)).reindex
      (fun p : P => (p.1,p.2.1,p.2.2.1,p.2.2.2.1))).add
      (ih.reindex (fun p : P => (p.1,p.2.1,
        edgeField (retimedShiftRow D p.1 0) (Q (j+1)) p.2.2.1 p.2.2.2.1 (Q j),p.2.2.2.2)))

private theorem continuous_retimedContinuationLog (g : Couplings (D.N+1)) (Q : ℕ → Level)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (w : RowRecords (D.N+1) T) :
    Continuous (fun z : ClockBand δ × EnteringField (D.N+1) × Field D.N =>
      continuationLogDensity (retimedShiftRow D z.1 z.2.2) g Q T z.2.1 w) := by
  induction T with
  | leaf =>
    simp only [continuationLogDensity, terminalLogDensity, ← rowPotential_one]
    have he (z : ClockBand δ × EnteringField (D.N+1) × Field D.N) :
        rowEnergy (retimedShiftRow D z.1 z.2.2) g z.2.1 w =
        EuclideanSpace.proj w (shiftEnergy D z.2.2 + (fieldLinear _ z.2.1 + disorderEnergy D g)) :=
      congrArg (fun v : Energy (D.N+1) => v w) (retimedEnergy_eq D z.1 z.2.2 g z.2.1)
    simp only [he]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) w).continuous.comp
      (((shiftEnergy D).continuous.comp continuous_snd.snd).add
        (((fieldLinear (D.N+1)).continuous.comp continuous_snd.fst).add continuous_const))).sub
      (continuous_retimedPotential band g 1)
  | fork S T hS hT => exact (hS w.1).add (hT w.2)
  | @advance j T ih =>
    exact (continuous_retimedEdgeLog band g (Q (j+1)) (Q j) w.1).add
      ((ih w.2).comp (continuous_fst.prodMk
        (((continuous_retimedEdgeField (Q (j+1)) (Q j) w.1).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
          continuous_snd.snd)))

private theorem retimedRawLog_jets (Q : ℕ → Level) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    UniformSpatial (fun (p : ClockBand δ × (Couplings (D.N+1) × RowRecords (D.N+1) T)) x =>
      rawLogDensity (retimedShiftRow D p.1 x) Q T p.2) := by
  let P := ClockBand δ × (Couplings (D.N+1) × RowRecords (D.N+1) T)
  have h₁ := ((retimedPotential_jets band).reindex (fun p : P => (p.1,p.2.1,0,0))).scale D.s
  have h₂ := (retimedContinuationLog_jets band Q T).reindex (fun p : P => (p.1,p.2.1,0,p.2.2))
  simpa only [rawLogDensity, retimedShiftRow_floor] using h₁.add h₂

private theorem continuous_retimedRawLog (Q : ℕ → Level) {j : ℕ} (T : FiniteTerminalGenealogy j)
    (w : Couplings (D.N+1) × RowRecords (D.N+1) T) :
    Continuous (fun z : ClockBand δ × Field D.N => rawLogDensity (retimedShiftRow D z.1 z.2) Q T w) := by
  let H (z : ClockBand δ × Field D.N) : ClockBand δ × EnteringField (D.N+1) × Field D.N :=
    (z.1,0,z.2)
  have hH : Continuous H := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have h₁ := (continuous_retimedPotential band w.1 0).comp hH
  have h₂ := (continuous_retimedContinuationLog band w.1 Q T w.2).comp hH
  simpa only [rawLogDensity, H, Function.comp_def, Pi.add_def, retimedShiftRow_floor] using (h₁.const_mul D.s).add h₂

end RowJets

private theorem integrable_exp_couplings (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun g : Couplings m => Real.exp (c * ‖g‖)) (couplingLaw m) := by
  have h : Integrable (fun g : Couplings m => ∏ e : Edge m, Real.exp (c * ‖g e‖)) (couplingLaw m) :=
    Integrable.fintype_prod (fun _ => integrable_exp_mul_norm_gaussian (gaussianReal 0 1) c)
  simp_rw [← Real.exp_sum, ← Finset.mul_sum] at h
  apply h.mono' (by fun_prop)
  exact .of_forall fun g => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ hc)
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact fun i => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

private theorem retimedRoot_properties {D : Trial} {δ : ℝ} {M : ℝ≥0}
    (band : ∀ b : ClockBand δ, AdmissibleRow (retimedShiftRow D b 0) ∧
      ∀ i, LipschitzWith M ((retimedShiftRow D b 0).clock i)) :
    Continuous (fun z : ClockBand δ × Field D.N => retimedNormalizer D (z.1,z.2)) ∧
    ∃ B ≥ 0, ∀ (b : ClockBand δ) x,
      retimedNormalizer D (b,x) ≤ B * Real.exp (‖shiftEnergy D‖ * ‖x‖) := by
  let E := Field D.N
  let m := D.N+1
  obtain ⟨C, hC, hb⟩ := retimedPotential_value_bound band
  let A (g : Couplings m) := Real.exp (C + ‖disorderEnergy D‖ * ‖g‖)
  have hA : Integrable A (couplingLaw m) := by
    simp only [A, Real.exp_add]
    exact (integrable_exp_couplings m ‖disorderEnergy D‖ (norm_nonneg _)).const_mul _
  let F (z : ClockBand δ × E) (g : Couplings m) :=
    Real.exp (D.s * rowPotential (retimedShiftRow D z.1 z.2) g 0 0)
  have hF (z : ClockBand δ × E) :
      AEStronglyMeasurable (F z) (couplingLaw m) := by
    have hm := Marked.measurable_rowPotential (retimedShiftRow D z.1 z.2)
      (fun i => ((band z.1).2 i).continuous.measurable)
    have hpair : Measurable (fun g : Couplings m => (g,(0 : Level),(0 : EnteringField m))) :=
      measurable_id.prodMk measurable_const
    exact ((hm.comp hpair).const_mul D.s).exp.aestronglyMeasurable
  have hbound (z : ClockBand δ × E) (g : Couplings m) :
      F z g ≤ Real.exp (‖shiftEnergy D‖ * ‖z.2‖) * A g := by
    simp only [F, A, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hs₁ := ((band z.1).1.1.1).le
    have hs₂ := ((band z.1).1.1.2).le
    have h₁ := hb z.1 z.2 g 0 0
    simp only [norm_zero, mul_zero, zero_add] at h₁
    let u := rowPotential (retimedShiftRow D z.1 z.2) g 0 0
    have h₂ : D.s * u ≤ ‖u‖ := by
      rw [Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (le_abs_self u) hs₁).trans
        (mul_le_of_le_one_left (abs_nonneg u) hs₂)
    linarith only [h₁, h₂, (shiftEnergy D).le_opNorm z.2, (disorderEnergy D).le_opNorm g]
  have hcont (g : Couplings m) : Continuous (fun z => F z g) := by
    have hH : Continuous (fun z : ClockBand δ × E => (z.1, (0 : EnteringField m), z.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    exact Real.continuous_exp.comp (((continuous_retimedPotential band g 0).comp hH).const_mul D.s)
  change Continuous (fun z : ClockBand δ × E => ∫ g, F z g ∂couplingLaw m) ∧ _
  refine ⟨?_, ∫ g, A g ∂couplingLaw m, integral_nonneg (fun _ => Real.exp_nonneg _), fun b x => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    let c := Real.exp (‖shiftEnergy D‖ * (‖z.2‖ + 1))
    refine continuousAt_of_dominated (bound := fun g => c * A g) (.of_forall hF) ?_
      (hA.const_mul c) (.of_forall fun g => (hcont g).continuousAt)
    have hnorm : Continuous fun p : ClockBand δ × E => ‖p.2‖ := continuous_snd.norm
    filter_upwards [(hnorm.tendsto z).eventually_lt_const (lt_add_one _)] with p hp
    exact .of_forall fun g => by
      rw [show ‖F p g‖ = F p g from Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (hbound p g).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.le (norm_nonneg _))) (Real.exp_nonneg _))
  · have hhi := hA.const_mul (Real.exp (‖shiftEnergy D‖ * ‖x‖))
    have hI := hhi.mono' (hF (b,x)) (.of_forall fun g => by
      rw [show ‖F (b,x) g‖ = F (b,x) g from Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hbound (b,x) g)
    change (∫ g, F (b,x) g ∂couplingLaw m) ≤ _
    have hh := integral_mono hI hhi (hbound (b,x))
    rwa [integral_const_mul, mul_comm] at hh

section IntegratedJets

variable {P E Ω F : Type} [TopologicalSpace P] [FirstCountableTopology P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in

private theorem continuous_integral_of_mass (μ : Measure Ω) (d : P → Ω → ℝ)
    (f : P → Ω → F) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ p, Integrable (d p) μ) (hpos : ∀ p w, 0 < d p w)
    (hmass : Continuous fun p => ∫ w, d p w ∂μ)
    (hdc : ∀ w, Continuous fun p => d p w) (hfc : ∀ w, Continuous fun p => f p w)
    (hfm : ∀ p, StronglyMeasurable (f p)) (hB : ∀ p w, ‖f p w‖ ≤ C * d p w) :
    Continuous (fun p => ∫ w, f p w ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let m (p : P) (w : Ω) := min (d p w) (d p₀ w)
  have hm p : AEStronglyMeasurable (m p) μ :=
    ((hd p).aemeasurable.min (hd p₀).aemeasurable).aestronglyMeasurable
  have hmn p w : 0 ≤ m p w := le_min (hpos p w).le (hpos p₀ w).le
  have hmle p w : m p w ≤ d p w := min_le_left _ _
  have hmi p : Integrable (m p) μ := (hd p₀).mono' (hm p)
    (.of_forall fun w => by rw [Real.norm_of_nonneg (hmn p w)]; exact min_le_right _ _)
  have hmc w : Continuous (fun p => m p w) := (hdc w).min continuous_const
  have hM : ContinuousAt (fun p => ∫ w, m p w ∂μ) p₀ :=
    continuousAt_of_dominated (.of_forall hm)
      (.of_forall fun p => .of_forall fun w => by
        rw [Real.norm_of_nonneg (hmn p w)]; exact min_le_right _ _) (hd p₀)
      (.of_forall fun w => (hmc w).continuousAt)
  let a (p : P) (w : Ω) := m p w / d p w
  let G (p : P) (w : Ω) := a p w • f p w
  have ham p : AEStronglyMeasurable (a p) μ :=
    ((hm p).aemeasurable.div (hd p).aemeasurable).aestronglyMeasurable
  have han p w : 0 ≤ a p w := div_nonneg (hmn p w) (hpos p w).le
  have hale p w : a p w ≤ 1 := (div_le_one (hpos p w)).mpr (hmle p w)
  have hGm p : AEStronglyMeasurable (G p) μ := (ham p).smul (hfm p).aestronglyMeasurable
  have hGbound p w : ‖G p w‖ ≤ C * d p₀ w := by
    change ‖a p w • f p w‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (han p w)]
    refine (mul_le_mul_of_nonneg_left (hB p w) (han p w)).trans ?_
    rw [mul_comm C, ← mul_assoc, show a p w * d p w = m p w from div_mul_cancel₀ _ (hpos p w).ne', mul_comm]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC
  have hGi p : Integrable (G p) μ := ((hd p₀).const_mul C).mono' (hGm p) (.of_forall (hGbound p))
  have hGc : ContinuousAt (fun p => ∫ w, G p w ∂μ) p₀ :=
    continuousAt_of_dominated (.of_forall hGm) (.of_forall fun p => .of_forall (hGbound p))
      ((hd p₀).const_mul C) (.of_forall fun w =>
        (((hmc w).div (hdc w) (fun p => (hpos p w).ne')).smul (hfc w)).continuousAt)
  have hfi p : Integrable (f p) μ := ((hd p).const_mul C).mono' (hfm p).aestronglyMeasurable
    (.of_forall (hB p))
  have hE p : ‖(∫ w, f p w ∂μ) - (∫ w, G p w ∂μ)‖ ≤
      C * ((∫ w, d p w ∂μ) - (∫ w, m p w ∂μ)) := by
    rw [← integral_sub (hfi p) (hGi p), ← integral_sub (hd p) (hmi p), ← integral_const_mul]
    apply norm_integral_le_of_norm_le (((hd p).sub (hmi p)).const_mul C)
    exact .of_forall fun w => by
      change ‖f p w - a p w • f p w‖ ≤ C * (d p w - m p w)
      rw [show f p w - a p w • f p w = (1 - a p w) • f p w by simp only [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hale p w))]
      refine (mul_le_mul_of_nonneg_left (hB p w) (sub_nonneg.mpr (hale p w))).trans_eq ?_
      have hmul : a p w * d p w = m p w := div_mul_cancel₀ _ (hpos p w).ne'
      calc
        _ = C * (d p w - a p w * d p w) := by ring
        _ = _ := by rw [hmul]
  have he₀ : m p₀ = d p₀ := by funext w; exact min_self _
  have hg₀ : G p₀ = f p₀ := by
    funext w
    simp only [G, a, he₀, div_self (hpos p₀ w).ne', one_smul]
  have hec : Tendsto (fun p => (∫ w, f p w ∂μ) - (∫ w, G p w ∂μ)) (𝓝 p₀) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) hE
    simpa only [he₀, sub_self, mul_zero] using (hmass.continuousAt.tendsto.sub hM.tendsto).const_mul C
  have ht := hec.add hGc.tendsto
  simpa only [ContinuousAt, sub_add_cancel, zero_add, hg₀] using ht

private def hessianIsometry (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [×2]→L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).trans
    (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ))

omit [FiniteDimensional ℝ E] in
private theorem hessianIsometry_apply (f : E → ℝ) (x : E) :
    hessianIsometry E (iteratedFDeriv ℝ 2 f x) = fderiv ℝ (fderiv ℝ f) x := by
  unfold hessianIsometry
  rw [LinearIsometryEquiv.trans_apply, ← iteratedFDeriv_fderiv_eq_curry]
  ext v
  simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc_zero]

omit [FirstCountableTopology P] in
private theorem UniformSpatial.jointTwoJets {f : P → E → ℝ} (hf : UniformSpatial f)
    (hc : Continuous (Function.uncurry f)) :
    CavityJointSpatialTwoJets (Function.uncurry f) := by
  choose B hB hb using fun j : ℕ => hf.bound (j+1) (by omega)
  have hi (j : ℕ) : Continuous (fun z : P × E => iteratedFDeriv ℝ j (f z.1) z.2) :=
    continuous_iteratedFDeriv_family_of_uniform_jet_bounds (Function.uncurry f) hc hf.smooth
      (fun j => B (j-1)) (fun j => hB _) (fun j hj p x => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simpa only [Nat.succ_sub_one, Function.uncurry_apply_pair] using hb k p x) j
  refine ⟨hf.smooth, hc, ?_, ?_⟩
  · refine ((continuousMultilinearCurryFin1 ℝ E ℝ).continuous.comp (hi 1)).congr ?_
    intro z
    ext v
    simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply,
      Function.uncurry_apply_pair, Fin.snoc_zero]
  · simpa only [Function.comp_def, hessianIsometry_apply, Function.uncurry_apply_pair] using
      (hessianIsometry E).continuous.comp (hi 2)

private theorem exp_integral_jets {L : P × Ω → E → ℝ} (μ : Measure Ω) (hf : UniformSpatial L)
    (hLc : ∀ w, Continuous (fun z : P × E => L (z.1,w) z.2))
    (hLm : ∀ p x, Measurable (fun w => L (p,w) x))
    (v : Ω → ℝ) (hvm : Measurable v) (A : ℝ) (hA : 0 ≤ A) (hv : ∀ w, ‖v w‖ ≤ A)
    (hi : ∀ p x, Integrable (fun w => Real.exp (L (p,w) x)) μ)
    (hmass : Continuous (fun z : P × E => ∫ w, Real.exp (L (z.1,w) z.2) ∂μ)) :
    let F (z : P × E) := ∫ w, Real.exp (L (z.1,w) z.2) * v w ∂μ
    (∀ p, ContDiff ℝ ∞ (fun x => F (p,x))) ∧ Continuous F ∧
    Continuous (fun z : P × E => fderiv ℝ (fderiv ℝ (fun x => F (z.1,x))) z.2) ∧
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ j p x,
      ‖iteratedFDeriv ℝ j (fun y => F (p,y)) x‖ ≤ C j * (∫ w, Real.exp (L (p,w) x) ∂μ) := by
  let d (z : P × E) w := Real.exp (L (z.1,w) z.2)
  let f (p : P) (x : E) w := d (p,x) w * v w
  let J (j : ℕ) (z : P × E) w := iteratedFDeriv ℝ j (fun x => f z.1 x w) z.2
  choose B hB hb using fun j : ℕ => hf.bound (j+1) (by omega)
  let K (j : ℕ) := 1 + ∑ i ∈ Finset.range j, B i
  have hK (j : ℕ) : 1 ≤ K j := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hB _)
  let C (j : ℕ) := exponentialObservableJetCoefficient j (K j) * A
  have hC (j : ℕ) : 0 ≤ C j := mul_nonneg
    (exponentialObservableJetCoefficient_nonneg j _ (zero_le_one.trans (hK j))) hA
  have hF p w : ContDiff ℝ ∞ (fun x => f p x w) := (hf.smooth (p,w)).exp.mul contDiff_const
  have hm p x : StronglyMeasurable (f p x) := ((hLm p x).exp.mul hvm).stronglyMeasurable
  have hJ j z w : ‖J j z w‖ ≤ C j * d z w := by
    have hLb (i : ℕ) (hi₁ : 1 ≤ i) (hij : i ≤ j) (x : E) :
        ‖iteratedFDeriv ℝ i (L (z.1,w)) x‖ ≤ K j ^ i := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hle : B k ≤ K j := by
        have hs := Finset.single_le_sum (f := B) (fun i _ => hB i)
          (Finset.mem_range.mpr (by omega : k < j))
        unfold K
        linarith
      exact (hb k (z.1,w) x).trans (hle.trans (le_self_pow₀ (hK j) (by omega)))
    have hvb (i : ℕ) (hij : i ≤ j) (x : E) :
        ‖iteratedFDeriv ℝ i (fun _ : E => v w) x‖ ≤ A * K j ^ i := by
      cases i with
      | zero => simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hv w
      | succ i =>
        rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        exact mul_nonneg hA (pow_nonneg (zero_le_one.trans (hK j)) _)
    have h := norm_iteratedFDeriv_exp_smul_observable_le j j (L (z.1,w)) (fun _ => v w)
      ((hf.smooth (z.1,w)).of_le (by simp)) contDiff_const le_rfl
      (K j) A (zero_le_one.trans (hK j)) hA hLb hvb z.2
    exact (show ‖J j z w‖ ≤ exponentialObservableJetCoefficient j (K j) * (d z w * A) from h).trans_eq
      (by dsimp only [C]; ring)
  obtain ⟨R, hR, hLip⟩ := hf.bound 1 (by omega)
  have hl p w : LipschitzWith R.toNNReal (L (p,w)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hf.smooth (p,w)).differentiable (by simp))
    intro x
    simpa only [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hR, norm_iteratedFDeriv_one]
      using hLip (p,w) x
  have hdom p x : ∃ s ∈ 𝓝 x, ∃ D : ℕ → Ω → ℝ,
      (∀ j, Integrable (D j) μ) ∧
      ∀ j y, y ∈ s → ∀ w, ‖J j (p,y) w‖ ≤ D j w := by
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one,
      fun j w => (C j * Real.exp R) * d (p,x) w, fun j => (hi p x).const_mul _, ?_⟩
    intro j y hy w
    have hp := (hl p w).dist_le_mul y x
    rw [Real.dist_eq, Real.coe_toNNReal _ hR] at hp
    have hh := (le_abs_self _).trans (hp.trans (mul_le_of_le_one_right hR (Metric.mem_ball.mp hy).le))
    have hd : d (p,y) w ≤ Real.exp R * d (p,x) w := by
      change Real.exp (L (p,w) y) ≤ Real.exp R * Real.exp (L (p,w) x)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (hJ j (p,y) w).trans ((mul_le_mul_of_nonneg_left hd (hC j)).trans_eq (by ring))
  have hI p := integral_spatial_jets μ (f p) (hF p) (hm p) (hdom p)
  have hC0 : Continuous (fun z : P × E => ∫ w, f z.1 z.2 w ∂μ) :=
    continuous_integral_of_mass μ d (fun z => f z.1 z.2) (C 0) (hC 0)
      (fun z => hi z.1 z.2) (fun _ _ => Real.exp_pos _) hmass
      (fun w => Real.continuous_exp.comp (hLc w)) (fun w => (Real.continuous_exp.comp (hLc w)).mul continuous_const)
      (fun z => hm z.1 z.2) (fun z w => by simpa only [J, norm_iteratedFDeriv_zero] using hJ 0 z w)
  have hJm j (z : P × E) : StronglyMeasurable (J j z) :=
    stronglyMeasurable_spatialJet (fun w x => f z.1 x w) (hF z.1) (hm z.1) j z.2
  have hJc (w : Ω) : Continuous (fun z => J 2 z w) := by
    have hLw := (hf.reindex fun p => (p,w)).jointTwoJets (hLc w)
    have hvw : CavityJointSpatialTwoJets (fun _ : P × E => v w) :=
      ⟨fun _ => contDiff_const, continuous_const, by simpa using continuous_const, by simpa using continuous_const⟩
    have hh := (hLw.exp.mul hvw).second
    change Continuous (fun z : P × E => fderiv ℝ (fderiv ℝ (fun x => f z.1 x w)) z.2) at hh
    simpa only [Function.comp_def, ← hessianIsometry_apply, LinearIsometryEquiv.symm_apply_apply] using
      (hessianIsometry E).symm.continuous.comp hh
  have hJ2 : Continuous (fun z : P × E => ∫ w, J 2 z w ∂μ) :=
    continuous_integral_of_mass μ d (fun z => J 2 z) (C 2) (hC 2)
      (fun z => hi z.1 z.2) (fun _ _ => Real.exp_pos _) hmass
      (fun w => Real.continuous_exp.comp (hLc w)) hJc (hJm 2) (hJ 2)
  refine ⟨fun p => (hI p).1, hC0, ?_, C, hC, fun j p x => ?_⟩
  · apply ((hessianIsometry E).continuous.comp hJ2).congr
    intro z
    change hessianIsometry E (∫ w, J 2 z w ∂μ) =
      fderiv ℝ (fderiv ℝ (fun x => ∫ w, f z.1 x w ∂μ)) z.2
    rw [← (hI z.1).2 2 z.2, hessianIsometry_apply]
  · rw [(hI p).2]
    have h := norm_integral_le_of_norm_le ((hi p x).const_mul (C j)) (.of_forall (hJ j (p,x)))
    simpa only [integral_const_mul] using h

end IntegratedJets

private def columnSpinReadout (D : Trial) (q : Level) (test : Option SpinMoment)
    (σ : (Configuration (D.N+1) × Configuration (D.N+1)) ×
      (Configuration (D.N+1) × Configuration (D.N+1))) : ℝ :=
  let f := columnProbeSpin D σ.1.1 * columnProbeSpin D σ.1.2
  let g := centeredPairClip D q (columnOldSpins D σ.2.1) (columnOldSpins D σ.2.2)
  match test with
  | none => 1
  | some .active => f
  | some .prior => g
  | some .joint => f * g

private theorem columnSpinReadout_some (D : Trial) (q : Level) (test : SpinMoment)
    (z : ColumnSample D) :
    columnSpinReadout D q (some test) (spins protectedTree z.2) = spinMomentTest D q test z := by
  cases test <;> rfl

private theorem heatData_of_band {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (F : ℝ × Field n → ℝ)
    (hs : ∀ b : ClockBand δ, ContDiff ℝ ∞ (fun x => F (b,x)))
    (hc : Continuous (fun z : ClockBand δ × Field n => F (z.1,z.2)))
    (hh : Continuous (fun z : ClockBand δ × Field n =>
      fderiv ℝ (fderiv ℝ (fun x => F (z.1,x))) z.2))
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hb : ∀ j ≤ 2, ∀ (b : ClockBand δ) x, ‖iteratedFDeriv ℝ j (fun y => F (b,y)) x‖ ≤ B * Real.exp (r * ‖x‖)) :
    Nonempty (CavityMovingRowHeatData F (-δ) δ) := by
  have hle : -δ ≤ δ := by linarith
  let clip (z : ℝ × Field n) := (projIcc (-δ) δ hle z.1,z.2)
  have hclip : Continuous clip := (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hproj {z : ℝ × Field n} (hz : z ∈ Ioo (-δ) δ ×ˢ (univ : Set (Field n))) :
      ((clip z).1 : ℝ) = z.1 := by
    change (projIcc (-δ) δ hle z.1 : ℝ) = z.1
    rw [projIcc_of_mem hle ⟨hz.1.1.le, hz.1.2.le⟩]
  let b' (b : ℝ) (h : b ∈ Ioo (-δ) δ) : ClockBand δ := ⟨b,h.1.le,h.2.le⟩
  refine ⟨⟨fun b h => (hs (b' b h)).of_le (by simp), ?_, ?_, B, r, hB, hr, ?_, ?_, ?_⟩⟩
  · apply (hc.comp hclip).continuousOn.congr
    intro z hz
    change F (z.1,z.2) = F ((clip z).1,z.2)
    rw [hproj hz]
  · apply (hh.comp hclip).continuousOn.congr
    intro z hz
    change fderiv ℝ (fderiv ℝ (fun x => F (z.1,x))) z.2 =
      fderiv ℝ (fderiv ℝ (fun x => F ((clip z).1,x))) z.2
    rw [hproj hz]
  · intro b h x
    simpa only [norm_iteratedFDeriv_zero] using hb 0 (by decide) (b' b h) x
  · intro b h x
    simpa only [norm_iteratedFDeriv_one] using hb 1 (by decide) (b' b h) x
  · intro b h x
    rw [← hessianIsometry_apply, LinearIsometryEquiv.norm_map]
    exact hb 2 le_rfl (b' b h) x

private theorem heatData_of_exp_integral {n : ℕ} {δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (hδ : 0 < δ) (F : ℝ × Field n → ℝ) (μ : Measure Ω) (L : ClockBand δ × Ω → Field n → ℝ)
    (hL : UniformSpatial L) (hLc : ∀ w, Continuous (fun z : ClockBand δ × Field n => L (z.1,w) z.2))
    (hLm : ∀ b x, Measurable (fun w => L (b,w) x))
    (v : Ω → ℝ) (hv : Measurable v) (A : ℝ) (hA : 0 ≤ A) (hvB : ∀ w, ‖v w‖ ≤ A)
    (he : ∀ (b : ClockBand δ) x, F (b,x) = ∫ w, Real.exp (L (b,w) x) * v w ∂μ)
    (hi : ∀ b x, Integrable (fun w => Real.exp (L (b,w) x)) μ)
    (hmass : Continuous (fun z : ClockBand δ × Field n => ∫ w, Real.exp (L (z.1,w) z.2) ∂μ))
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hgrowth : ∀ b x, (∫ w, Real.exp (L (b,w) x) ∂μ) ≤ B * Real.exp (r * ‖x‖)) :
    Nonempty (CavityMovingRowHeatData F (-δ) δ) := by
  obtain ⟨hs, hv', hh, C, hC, hb⟩ := exp_integral_jets (L := L) μ hL hLc hLm v hv A hA hvB hi hmass
  simp only [← he] at hs hv' hh hb
  let C' := C 0 + C 1 + C 2
  have hC' : 0 ≤ C' := add_nonneg (add_nonneg (hC 0) (hC 1)) (hC 2)
  refine heatData_of_band hδ F hs hv' hh (C' * B) r (mul_nonneg hC' hB) hr ?_
  intro j hj b x
  have hj' : C j ≤ C' := by
    interval_cases j <;> dsimp only [C'] <;> linarith [hC 0, hC 1, hC 2]
  calc
    _ ≤ C j * (∫ w, Real.exp (L (b,w) x) ∂μ) := hb j b x
    _ ≤ C j * (B * Real.exp (r * ‖x‖)) := mul_le_mul_of_nonneg_left (hgrowth b x) (hC j)
    _ ≤ C' * B * Real.exp (r * ‖x‖) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hj' (by positivity)

set_option maxHeartbeats 900000 in
private theorem retimed_recordHeatData (kernels : RowKernelStatement) (D : Trial)
    (Q : ℕ → Level) {j : ℕ} (T : FiniteTerminalGenealogy j)
    (hQ₀ : Q 0 = 1) (hQ : Antitone Q) (hQj : Q j = 0) {δ : ℝ} (hδ : 0 < δ) {M : ℝ≥0}
    (band : ∀ (b : ClockBand δ) (x : Field D.N),
      AdmissibleRow (retimedShiftRow D b x) ∧ ∀ i, LipschitzWith M ((retimedShiftRow D b x).clock i))
    (v : Couplings (D.N+1) × RowRecords (D.N+1) T → ℝ) (hv : Measurable v)
    (A : ℝ) (hA : 0 ≤ A) (hvB : ∀ w, ‖v w‖ ≤ A) (F : ℝ × Field D.N → ℝ)
    (hF : ∀ (b : ClockBand δ) x, F (b,x) =
      rootNormalizer (retimedShiftRow D b x) * (∫ w, v w ∂rawLaw (retimedShiftRow D b x) Q T)) :
    Nonempty (CavityMovingRowHeatData F (-δ) δ) := by
  let μ := (couplingLaw (D.N+1)).prod (referenceContinuation (D.N+1) T)
  let L (a : ClockBand δ × (Couplings (D.N+1) × RowRecords (D.N+1) T)) (x : Field D.N) :=
    rawLogDensity (retimedShiftRow D a.1 x) Q T a.2
  have hc (b : ClockBand δ) (x : Field D.N) i :
      Measurable ((retimedShiftRow D b x).clock i) := ((band b x).2 i).continuous.measurable
  have hn (b : ClockBand δ) (x : Field D.N) : 0 < rootNormalizer (retimedShiftRow D b x) :=
    (kernels _ _ (band b x).1).2.2.2.2.2.2.1
  have hP (b : ClockBand δ) (x : Field D.N) :
      IsProbabilityMeasure (rawLaw (retimedShiftRow D b x) Q T) :=
    (kernels _ _ (band b x).1).2.2.2.2.2.2.2 _ _ _ hQ₀ hQ hQj
  have hmass (b : ClockBand δ) (x : Field D.N) :
      (∫ w, Real.exp (L (b,w) x) ∂μ) = retimedNormalizer D (b,x) := by
    have := hP b x
    symm
    simpa only [integral_const, probReal_univ, one_smul, mul_one, retimedNormalizer, L, μ] using
      unnormalized_integral (retimedShiftRow D b x) Q T (hc b x) (hn b x) (fun _ => 1)
  have hi (b : ClockBand δ) (x : Field D.N) : Integrable (fun w => Real.exp (L (b,w) x)) μ := by
    have := hP b x
    exact unnormalized_density_integrable (retimedShiftRow D b x) Q T (hc b x) (hn b x)
  have he (b : ClockBand δ) (x : Field D.N) :
      F (b,x) = ∫ w, Real.exp (L (b,w) x) * v w ∂μ :=
    (hF b x).trans (unnormalized_integral (retimedShiftRow D b x) Q T (hc b x) (hn b x) v)
  obtain ⟨hroot, B, hB, hgrowth⟩ := retimedRoot_properties (fun b => band b 0)
  have hmass' : Continuous (fun z : ClockBand δ × Field D.N => ∫ w, Real.exp (L (z.1,w) z.2) ∂μ) := by
    simpa only [hmass] using hroot
  have hL : UniformSpatial L := retimedRawLog_jets (fun b => band b 0) Q T
  have hLc (w : Couplings (D.N+1) × RowRecords (D.N+1) T) :
      Continuous (fun z : ClockBand δ × Field D.N => L (z.1,w) z.2) :=
    continuous_retimedRawLog (fun b => band b 0) Q T w
  have hLm (b : ClockBand δ) (x : Field D.N) : Measurable (fun w => L (b,w) x) :=
    measurable_rawLogDensity (retimedShiftRow D b x) Q T (hc b x)
  apply heatData_of_exp_integral hδ F μ L hL hLc hLm v hv A hA hvB he hi hmass' B
    ‖shiftEnergy D‖ hB (norm_nonneg _)
  intro b x
  rw [hmass]
  exact hgrowth b x

private theorem retimed_heatData (kernels : RowKernelStatement) (D : Trial) (p q : Level)
    (hpq : q ≤ p) (test : Option SpinMoment) {δ : ℝ} (hδ : 0 < δ) {M : ℝ≥0}
    (band : ∀ (b : ClockBand δ) (x : Field D.N),
      AdmissibleRow (retimedShiftRow D b x) ∧ ∀ i, LipschitzWith M ((retimedShiftRow D b x).clock i)) :
    Nonempty (CavityMovingRowHeatData (retimedUnnormalizedMoment D p q test) (-δ) δ) := by
  let Q := protectedSchedule p q
  let T := protectedTree
  let v (w : ColumnSample D) := columnSpinReadout D q test (spins T w.2)
  have hv : Measurable v := by
    have hm : Measurable (columnSpinReadout D q test) := Measurable.of_discrete
    have hs : Measurable (fun w : ColumnSample D => spins T w.2) := (measurable_spins T).comp measurable_snd
    exact hm.comp hs
  obtain ⟨A, hA⟩ := (Set.finite_range (fun σ => ‖columnSpinReadout D q test σ‖)).bddAbove
  have hvB (w : ColumnSample D) : ‖v w‖ ≤ max 0 A := (hA ⟨spins T w.2,rfl⟩).trans (le_max_right _ _)
  have hQ : Antitone Q := (protectedSchedule_antitone_iff p q).2 hpq
  refine retimed_recordHeatData kernels D Q T rfl hQ rfl hδ band v hv (max 0 A)
    (le_max_left _ _) hvB (retimedUnnormalizedMoment D p q test) ?_
  intro b x
  cases test with
  | none =>
    have : IsProbabilityMeasure (rawLaw (retimedShiftRow D b x) Q T) :=
      (kernels _ _ (band b x).1).2.2.2.2.2.2.2 _ _ _ rfl hQ rfl
    simp only [retimedUnnormalizedMoment, retimedNormalizer, v, columnSpinReadout,
      integral_const, probReal_univ, one_smul, mul_one]
  | some test =>
    simp only [retimedUnnormalizedMoment, retimedNormalizer, retimedMoment, v, T, Q, columnSpinReadout_some]

end SKUpper.ColumnHeat

public theorem SKUpper.W.K_III_5_retimed_unnormalized_moment_jets_V3_1aa958c27c3b.main : SKUpper.Marked.TrialRowsAdmissibleStatement → SKUpper.RowKernelStatement → SKUpper.ColumnHeat.RetimedUnnormalizedMomentJetsV3Statement := by
  intro rows kernels D K tag domain p q hpq test
  obtain ⟨δ, hδ, M, band⟩ := SKUpper.ColumnHeat.retimedBand rows D K tag domain
  exact ⟨-δ, δ, ⟨neg_lt_zero.mpr hδ, hδ⟩,
    SKUpper.ColumnHeat.retimed_heatData kernels D p q hpq.2.2 test hδ band⟩
