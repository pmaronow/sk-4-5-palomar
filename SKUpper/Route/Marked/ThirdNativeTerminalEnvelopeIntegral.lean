module
public import SKUpper.Route.Marked.ThirdNativeOverlayRegular
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import all SKUpper.Route.Marked.ThirdNativeExtraPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat.ThirdNative

open private cube_nonneg cube_continuous from SKUpper.Route.Marked.ThirdNativeRankPrice
open private atom_real_le_rightCDF from SKUpper.Route.Marked.ThirdNativeExtraPrice

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private theorem physicalCDF_measurable (D : Trial) : Measurable (fun z : Level => cdf D z) :=
  (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe

private theorem integrate_active_coordinate {D : Trial} {n : ℕ} (i : Fin n) {P : ℝ}
    {g : Level → ℝ} (hi : Integrable g (freeMeasure D)) (hg : ∀ z, 0 ≤ g z)
    (hprice : (∫ z, g z ∂freeMeasure D) ≤ P) :
    Integrable (fun r => activeRead D g (r i)) (overlayRankLaw D n) ∧
      (∫ r, activeRead D g (r i) ∂overlayRankLaw D n) ≤ (2 : ℝ)^n * P := by
  obtain ⟨hiRead,hInt⟩ := activeRead_integrable_integral D hi
  obtain ⟨hI,hP⟩ := overlay_eval_price D i hiRead (activeRead_nonneg D hg)
  rw [hInt] at hP
  exact ⟨hI, hP.trans (mul_le_mul_of_nonneg_left hprice (by positivity))⟩

private theorem cdf_cube_price {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) :
    let g (z : Level) := cdf D z * cube D z
    Integrable g (freeMeasure D) ∧
      (∫ z, g z ∂freeMeasure D) ≤ taylorThirdIndependentScaleV2 D Δ v A := by
  intro g
  have hΔ : 0 ≤ Δ := (inv_nonneg.mpr (Nat.cast_nonneg _)).trans budget.width_lower
  have hm : Measurable g := (physicalCDF_measurable D).mul (cube_continuous D budget.time_pos).measurable
  have hG (z : Level) : 0 ≤ g z := mul_nonneg (Paper.parisiCDF_nonneg D.profile.val z) (cube_nonneg D z)
  have hb (z : Level) : g z ≤ (cdf D z + Δ) * cube D z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hΔ) (cube_nonneg D z)
  have hi := budget.weightedLow.1.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hG z)]; exact hb z)
  exact ⟨hi, (integral_mono hi budget.weightedLow.1 hb).trans budget.weightedLow.2⟩

private theorem one_rank_upper_price {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) {n : ℕ} (i : Fin n) :
    Integrable (fun r => terminalUpperTerm D v (r i)) (overlayRankLaw D n) ∧
      (∫ r, terminalUpperTerm D v (r i) ∂overlayRankLaw D n) ≤
        (2 : ℝ)^n * taylorThirdIndependentScaleV2 D Δ v A := by
  have h : MeasurableSet {z : Level | v ≤ cdf D z} :=
    measurableSet_le measurable_const (physicalCDF_measurable D)
  apply integrate_active_coordinate i ((integrable_overlapMoment D budget.time_pos 3).indicator h)
    (Set.indicator_nonneg fun z _ => cube_nonneg D z)
  rw [integral_indicator h]
  exact budget.upperTail

private theorem one_rank_cut_price {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) {n : ℕ} (i : Fin n) :
    Integrable (fun r => terminalCutTerm D v (r i)) (overlayRankLaw D n) ∧
      (∫ r, terminalCutTerm D v (r i) ∂overlayRankLaw D n) ≤
        (2 : ℝ)^n * taylorThirdIndependentScaleV2 D Δ v A := by
  have h : MeasurableSet {z : Level | cdf D z < v} :=
    measurableSet_lt (physicalCDF_measurable D) measurable_const
  have hG (z : Level) : 0 ≤ (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z :=
    mul_nonneg (mul_nonneg (cutCost_nonneg D) (varianceMap D z).property.1) (cube_nonneg D z)
  apply integrate_active_coordinate i (budget.cutWeightedLow.1.indicator h)
    (Set.indicator_nonneg fun z _ => hG z)
  rw [integral_indicator h]
  exact (setIntegral_le_integral budget.cutWeightedLow.1 (.of_forall hG)).trans budget.cutWeightedLow.2

private theorem one_rank_cdf_price {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) {n : ℕ} (i : Fin n) :
    Integrable (fun r => terminalCDFTerm D v (r i)) (overlayRankLaw D n) ∧
      (∫ r, terminalCDFTerm D v (r i) ∂overlayRankLaw D n) ≤
        (2 : ℝ)^n * taylorThirdIndependentScaleV2 D Δ v A := by
  have h : MeasurableSet {z : Level | cdf D z < v} :=
    measurableSet_lt (physicalCDF_measurable D) measurable_const
  obtain ⟨hi,hP⟩ := cdf_cube_price budget
  have hG (z : Level) : 0 ≤ cdf D z * cube D z :=
    mul_nonneg (Paper.parisiCDF_nonneg D.profile.val z) (cube_nonneg D z)
  apply integrate_active_coordinate i (hi.indicator h) (Set.indicator_nonneg fun z _ => hG z)
  rw [integral_indicator h]
  exact (setIntegral_le_integral hi (.of_forall hG)).trans hP

private theorem activeEqualRank_integral (D : Trial) (w : ℝ) :
    (∫ u, activeEqualRank D w u ∂overlayRanks D) =
      (freeMeasure D).real {freeQuantile D w} := by
  let T := equalLevelRanks D (freeQuantile D w)
  have hT : MeasurableSet T := measurableSet_equalLevelRanks D _
  have hS : MeasurableSet (activeRanks D) := measurableSet_Ioo
  have he : activeEqualRank D w = (activeRanks D).indicator (T.indicator (fun _ => (1 : ℝ))) := by
    funext u
    by_cases hu : u ∈ activeRanks D <;> by_cases he : freeQuantile D u = freeQuantile D w <;>
      simp [activeEqualRank, hu, he, T, equalLevelRanks]
  rw [he, integral_indicator hS, overlay_restrict_active, integral_indicator hT,
    integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ, equalLevelRanks_real]

theorem equal_rank_price {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Integrable (fun r => terminalEqualTerm D v (r i) (r j)) (overlayRankLaw D n) ∧
      (∫ r, terminalEqualTerm D v (r i) (r j) ∂overlayRankLaw D n) ≤
        (2 : ℝ)^n * taylorThirdIndependentScaleV2 D Δ v A := by
  let μ := overlayRanks D
  let L (z : Level) := {z : Level | cdf D z < v}.indicator (cube D) z
  let f (x : ℝ × ℝ) := terminalEqualTerm D v x.1 x.2
  have hs : MeasurableSet {z : Level | cdf D z < v} :=
    measurableSet_lt (physicalCDF_measurable D) measurable_const
  have hiL : Integrable (activeRead D L) μ :=
    (activeRead_integrable_integral D ((integrable_overlapMoment D budget.time_pos 3).indicator hs)).1
  have hL (z : Level) : 0 ≤ L z := Set.indicator_nonneg (fun a _ => cube_nonneg D a) z
  have hi : Integrable f (μ.prod μ) := by
    apply (hiL.comp_fst μ).mono' (terminalEqualTerm_measurable D v budget.time_pos).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    change ‖terminalEqualTerm D v x.1 x.2‖ ≤ activeRead D L x.1
    rw [Real.norm_of_nonneg (terminalEqualTerm_nonneg D v x.1 x.2)]
    apply mul_le_of_le_one_right (activeRead_nonneg D hL x.1)
    unfold activeEqualRank
    split_ifs <;> norm_num
  obtain ⟨hiC,hC⟩ := cdf_cube_price budget
  let W (z : Level) := cdf D z * cube D z
  have hW (z : Level) : 0 ≤ W z := mul_nonneg (Paper.parisiCDF_nonneg D.profile.val z) (cube_nonneg D z)
  obtain ⟨hiW,hWC⟩ := activeRead_integrable_integral D (g := W) hiC
  have hrow (w : ℝ) : (∫ u, f (w,u) ∂μ) ≤ activeRead D W w := by
    change (∫ u, activeRead D L w * activeEqualRank D w u ∂overlayRanks D) ≤ _
    rw [integral_const_mul, activeEqualRank_integral]
    by_cases hw : w ∈ activeRanks D
    · by_cases hlow : freeQuantile D w ∈ {z : Level | cdf D z < v}
      · simp only [activeRead, indicator_of_mem hw, W, L, indicator_of_mem hlow]
        exact (mul_le_mul_of_nonneg_left (atom_real_le_rightCDF D _) (cube_nonneg D _)).trans_eq (mul_comm _ _)
      · simpa only [activeRead, indicator_of_mem hw, L, indicator_of_notMem hlow,
          zero_mul] using hW (freeQuantile D w)
    · simp [activeRead, hw]
  have hpriced : (∫ x, f x ∂μ.prod μ) ≤ taylorThirdIndependentScaleV2 D Δ v A := calc
    _ = ∫ w, ∫ u, f (w,u) ∂μ ∂μ := integral_prod f hi
    _ ≤ ∫ w, activeRead D W w ∂μ := integral_mono hi.integral_prod_left hiW hrow
    _ ≤ _ := hWC.le.trans hC
  obtain ⟨hI,hProof⟩ := overlay_pair_price D hij hi (fun x => terminalEqualTerm_nonneg D v x.1 x.2)
  exact ⟨hI, hProof.trans (mul_le_mul_of_nonneg_left hpriced (by positivity))⟩

private theorem terminalRankTerm_integral_le {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) (hA : 0 ≤ A) {n : ℕ} (i : Fin n) :
    Integrable (fun r => terminalRankTerm D v r i) (overlayRankLaw D n) ∧
      (∫ r, terminalRankTerm D v r i ∂overlayRankLaw D n) ≤
        (3+(n:ℝ)) * ((2 : ℝ)^n * taylorThirdIndependentScaleV2 D Δ v A) := by
  let μ := overlayRankLaw D n
  let U (r : Fin n → ℝ) := terminalUpperTerm D v (r i)
  let C (r : Fin n → ℝ) := terminalCutTerm D v (r i)
  let F (r : Fin n → ℝ) := terminalCDFTerm D v (r i)
  let E (j : Fin n) (r : Fin n → ℝ) := if i = j then 0 else terminalEqualTerm D v (r i) (r j)
  let P := (2 : ℝ)^n * taylorThirdIndependentScaleV2 D Δ v A
  have hP : 0 ≤ P := mul_nonneg (by positivity) (budget.scale_nonneg hA)
  obtain ⟨hU,u⟩ := one_rank_upper_price budget i
  obtain ⟨hC,c⟩ := one_rank_cut_price budget i
  obtain ⟨hF,f⟩ := one_rank_cdf_price budget i
  have hE (j : Fin n) : Integrable (E j) μ ∧ (∫ r, E j r ∂μ) ≤ P := by
    by_cases hij : i = j
    · simp only [E, ite_eq_left hij, integral_zero]
      exact ⟨integrable_const (0 : ℝ), hP⟩
    · simpa only [E, ite_eq_right hij] using equal_rank_price budget hij
  have hsum : Integrable (fun r => ∑ j, E j r) μ :=
    integrable_finsetSum _ fun j _ => (hE j).1
  change Integrable (fun r => U r + C r + F r + ∑ j, E j r) μ ∧
    (∫ r, U r + C r + F r + ∑ j, E j r ∂μ) ≤ (3+(n:ℝ))*P
  refine ⟨((hU.add hC).add hF).add hsum, ?_⟩
  change Integrable U μ at hU
  change Integrable C μ at hC
  change Integrable F μ at hF
  have hsumUC : Integrable (fun r => U r + C r) μ := hU.add hC
  have hsumUF : Integrable (fun r => U r + C r + F r) μ := hsumUC.add hF
  rw [integral_add hsumUF hsum, integral_add hsumUC hF,
    integral_add hU hC, integral_finsetSum _ (fun j _ => (hE j).1)]
  calc
    _ ≤ P+P+P+∑ _j : Fin n, P := add_le_add (add_le_add (add_le_add u c) f)
      (Finset.sum_le_sum fun j _ => (hE j).2)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

def terminalEnvelopeConstant (n : ℕ) : ℝ :=
  (2 : ℝ)^n * (((2 + (n:ℝ)) ^ 3) + (n:ℝ)*(3+(n:ℝ)))

theorem UniformBudgetOn.terminalEnvelope_integral_le {D : Trial} {Δ v A : ℝ}
    (budget : UniformBudgetOn D Δ v A) (hA : 0 ≤ A) (p q : Level) (n : ℕ) :
    Integrable (terminalEnvelope D v p q) (overlayRankLaw D n) ∧
    (∫ r, terminalEnvelope D v p q r ∂overlayRankLaw D n) ≤
      terminalEnvelopeConstant n * (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v A) := by
  let μ := overlayRankLaw D n
  let P := taylorThirdIndependentScaleV2 D Δ v A
  let B := cube D p + cube D q + P
  let H := (2 : ℝ)^n
  let G (o : Fin 3 → Fin 2 ⊕ Fin n) (r : Fin n → ℝ) := terminalRegularTerm D p q r o
  let S (i : Fin n) (r : Fin n → ℝ) := terminalRankTerm D v r i
  have hPB : P ≤ B := le_add_of_nonneg_left (add_nonneg (cube_nonneg D p) (cube_nonneg D q))
  have hS (i : Fin n) := terminalRankTerm_integral_le budget hA i
  have hG (o : Fin 3 → Fin 2 ⊕ Fin n) := budget.regularTerm_integral_le hA p q o
  have hiG := integrable_finsetSum Finset.univ (fun o _ => (hG o).1)
  have hiS := integrable_finsetSum Finset.univ (fun i _ => (hS i).1)
  refine ⟨hiG.add hiS, ?_⟩
  change (∫ r, (∑ o, G o r) + (∑ i, S i r) ∂μ) ≤ _
  rw [integral_add hiG hiS, integral_finsetSum _ (fun o _ => (hG o).1),
    integral_finsetSum _ (fun i _ => (hS i).1)]
  calc
    _ ≤ (∑ _o : Fin 3 → Fin 2 ⊕ Fin n, H * B) +
        (∑ _i : Fin n, (3+(n:ℝ)) * (H * B)) := by
      apply add_le_add (Finset.sum_le_sum fun o _ => (hG o).2)
      apply Finset.sum_le_sum
      intro i _
      exact (hS i).2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPB
        (by positivity)) (by positivity))
    _ = terminalEnvelopeConstant n * B := by
      simp only [terminalEnvelopeConstant, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, H]
      ring

end SKUpper.Route.MarkedHeat.ThirdNative
