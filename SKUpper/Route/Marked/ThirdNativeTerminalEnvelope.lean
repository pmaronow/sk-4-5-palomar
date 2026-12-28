module
public import SKUpper.Route.Marked.ThirdNativeUniformBudget
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativeFollowup
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat.ThirdNative

open private cube_nonneg cube_continuous from SKUpper.Route.Marked.ThirdNativeRankPrice

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def activeRanks (D : Trial) : Set ℝ := Ioo 0 (1-D.s)

def activeRead (D : Trial) (g : Level → ℝ) (w : ℝ) : ℝ :=
  (activeRanks D).indicator (fun x => g (freeQuantile D x)) w

def activeCubeRoot (D : Trial) (w : ℝ) : ℝ :=
  activeRead D (fun z => cube D z ^ (1/3 : ℝ)) w

def envelopeRoot (D : Trial) (p q : Level) {n : ℕ} (r : Fin n → ℝ) :
    Fin 2 ⊕ Fin n → ℝ :=
  Sum.elim (![cube D p ^ (1/3 : ℝ), cube D q ^ (1/3 : ℝ)]) (fun i => activeCubeRoot D (r i))

def SingleFreshRoster {n : ℕ} (o : Fin 3 → Fin 2 ⊕ Fin n) : Prop :=
  ∃ i : Fin n, ∀ a, o a = .inr i

def terminalRegularTerm (D : Trial) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (o : Fin 3 → Fin 2 ⊕ Fin n) : ℝ :=
  if SingleFreshRoster o then 0 else ∏ a, envelopeRoot D p q r (o a)

def terminalUpperTerm (D : Trial) (v w : ℝ) : ℝ :=
  activeRead D ({z : Level | v ≤ cdf D z}.indicator (cube D)) w

def terminalCutTerm (D : Trial) (v w : ℝ) : ℝ :=
  activeRead D ({z : Level | cdf D z < v}.indicator
    (fun z => (cutCost D 8 * (varianceMap D z : ℝ)) * cube D z)) w

def terminalCDFTerm (D : Trial) (v w : ℝ) : ℝ :=
  activeRead D ({z : Level | cdf D z < v}.indicator (fun z => cdf D z * cube D z)) w

def activeEqualRank (D : Trial) (w u : ℝ) : ℝ :=
  if u ∈ activeRanks D ∧ freeQuantile D u = freeQuantile D w then 1 else 0

def terminalEqualTerm (D : Trial) (v w u : ℝ) : ℝ :=
  activeRead D ({z : Level | cdf D z < v}.indicator (cube D)) w * activeEqualRank D w u

def terminalRankTerm (D : Trial) (v : ℝ) {n : ℕ} (r : Fin n → ℝ) (i : Fin n) : ℝ :=
  terminalUpperTerm D v (r i) + terminalCutTerm D v (r i) + terminalCDFTerm D v (r i) +
    ∑ j : Fin n, if i = j then 0 else terminalEqualTerm D v (r i) (r j)

def terminalEnvelope (D : Trial) (v : ℝ) (p q : Level) {n : ℕ} (r : Fin n → ℝ) : ℝ :=
  (∑ o : Fin 3 → Fin 2 ⊕ Fin n, terminalRegularTerm D p q r o) +
    ∑ i : Fin n, terminalRankTerm D v r i

theorem cutCost_nonneg (D : Trial) : 0 ≤ cutCost D 8 := by
  have hN : (1 : ℝ) ≤ (D.N : ℝ) := by
    exact_mod_cast (show 1 ≤ D.N from D.positiveSize)
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hs : 0 ≤ scalarSpeed D := by
    unfold scalarSpeed fieldSpeed incidentVariance
    exact add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1)
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) ht) (sub_nonneg.mpr hN)) (by positivity))
  unfold cutCost
  positivity

theorem activeRead_nonneg (D : Trial) {g : Level → ℝ} (hg : ∀ z, 0 ≤ g z) (w : ℝ) :
    0 ≤ activeRead D g w :=
  Set.indicator_nonneg (fun _ _ => hg _) w

theorem envelopeRoot_nonneg (D : Trial) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (a : Fin 2 ⊕ Fin n) : 0 ≤ envelopeRoot D p q r a := by
  cases a with
  | inl j =>
    fin_cases j
    · exact Real.rpow_nonneg (cube_nonneg D p) _
    · exact Real.rpow_nonneg (cube_nonneg D q) _
  | inr j =>
    exact activeRead_nonneg D (fun z => Real.rpow_nonneg (cube_nonneg D z) _) (r j)

theorem terminalRegularTerm_nonneg (D : Trial) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (o : Fin 3 → Fin 2 ⊕ Fin n) : 0 ≤ terminalRegularTerm D p q r o := by
  unfold terminalRegularTerm
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg (fun a _ => envelopeRoot_nonneg D p q r (o a))

theorem terminalUpperTerm_nonneg (D : Trial) (v w : ℝ) : 0 ≤ terminalUpperTerm D v w :=
  activeRead_nonneg D (fun z => Set.indicator_nonneg (fun u _ => cube_nonneg D u) z) w

theorem terminalCutTerm_nonneg (D : Trial) (v w : ℝ) : 0 ≤ terminalCutTerm D v w :=
  activeRead_nonneg D (fun u => Set.indicator_nonneg (fun z _ =>
    mul_nonneg (mul_nonneg (cutCost_nonneg D) (varianceMap D z).property.1) (cube_nonneg D z)) u) w

theorem terminalCDFTerm_nonneg (D : Trial) (v w : ℝ) : 0 ≤ terminalCDFTerm D v w :=
  activeRead_nonneg D (fun u => Set.indicator_nonneg (fun (z : Level) _ =>
    mul_nonneg (Paper.parisiCDF_nonneg D.profile.val z) (cube_nonneg D z)) u) w

theorem terminalEqualTerm_nonneg (D : Trial) (v w u : ℝ) : 0 ≤ terminalEqualTerm D v w u := by
  refine mul_nonneg (activeRead_nonneg D (fun u => Set.indicator_nonneg (fun z _ => cube_nonneg D z) u) w) ?_
  unfold activeEqualRank
  split_ifs <;> norm_num

theorem terminalRankTerm_nonneg (D : Trial) (v : ℝ) {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    0 ≤ terminalRankTerm D v r i := by
  refine add_nonneg (add_nonneg (add_nonneg (terminalUpperTerm_nonneg D v _)
    (terminalCutTerm_nonneg D v _)) (terminalCDFTerm_nonneg D v _)) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact le_rfl
  · exact terminalEqualTerm_nonneg D v _ _

theorem terminalEnvelope_nonneg (D : Trial) (v : ℝ) (p q : Level) {n : ℕ} (r : Fin n → ℝ) :
    0 ≤ terminalEnvelope D v p q r :=
  add_nonneg (Finset.sum_nonneg fun o _ => terminalRegularTerm_nonneg D p q r o)
    (Finset.sum_nonneg fun i _ => terminalRankTerm_nonneg D v r i)

theorem terminalEnvelope_ge_regular (D : Trial) (v : ℝ) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (o : Fin 3 → Fin 2 ⊕ Fin n) (hNot : ¬ SingleFreshRoster o)
    (hActive : ∀ a i, o a = .inr i → r i ∈ activeRanks D) :
    ∏ a, cubicOccurrenceRoot D p q r (o a) ≤ terminalEnvelope D v p q r := by
  have he (a : Fin 3) : cubicOccurrenceRoot D p q r (o a) = envelopeRoot D p q r (o a) := by
    generalize h : o a = x
    cases x with
    | inl j => fin_cases j <;> rfl
    | inr i =>
      simp [cubicOccurrenceRoot, taylorOccurrenceChargeAtV2, envelopeRoot, activeCubeRoot,
        activeRead, hActive a i h]
  simp_rw [he]
  have hTerm : terminalRegularTerm D p q r o = ∏ a, envelopeRoot D p q r (o a) :=
    ite_eq_right hNot
  rw [← hTerm]
  exact (Finset.single_le_sum (fun b _ => terminalRegularTerm_nonneg D p q r b)
    (Finset.mem_univ o)).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => terminalRankTerm_nonneg D v r i))

private theorem terminal_rank_le_envelope (D : Trial) (v : ℝ) (p q : Level) {n : ℕ}
    (r : Fin n → ℝ) (i : Fin n) : terminalRankTerm D v r i ≤ terminalEnvelope D v p q r :=
  (Finset.single_le_sum (fun j _ => terminalRankTerm_nonneg D v r j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun o _ => terminalRegularTerm_nonneg D p q r o))

private theorem terminal_equal_sum_nonneg (D : Trial) (v : ℝ) {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    0 ≤ ∑ j : Fin n, if i = j then 0 else terminalEqualTerm D v (r i) (r j) := by
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact le_rfl
  · exact terminalEqualTerm_nonneg D v _ _

theorem terminalEnvelope_ge_upper (D : Trial) (v : ℝ) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (i : Fin n) (hi : r i ∈ activeRanks D) (high : v ≤ cdf D (freeQuantile D (r i))) :
    cube D (freeQuantile D (r i)) ≤ terminalEnvelope D v p q r := by
  apply le_trans _ (terminal_rank_le_envelope D v p q r i)
  have hu : terminalUpperTerm D v (r i) = cube D (freeQuantile D (r i)) := by
    simp [terminalUpperTerm, activeRead, hi, high]
  rw [← hu]
  unfold terminalRankTerm
  linarith only [terminalCutTerm_nonneg D v (r i), terminalCDFTerm_nonneg D v (r i),
    terminal_equal_sum_nonneg D v r i]

theorem terminalEnvelope_ge_cut (D : Trial) (v : ℝ) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (i : Fin n) (hi : r i ∈ activeRanks D) (low : cdf D (freeQuantile D (r i)) < v) :
    (cutCost D 8 * (varianceMap D (freeQuantile D (r i)) : ℝ)) * cube D (freeQuantile D (r i)) ≤
      terminalEnvelope D v p q r := by
  apply le_trans _ (terminal_rank_le_envelope D v p q r i)
  have hu : terminalCutTerm D v (r i) =
      (cutCost D 8 * (varianceMap D (freeQuantile D (r i)) : ℝ)) * cube D (freeQuantile D (r i)) := by
    simp [terminalCutTerm, activeRead, hi, low]
  rw [← hu]
  unfold terminalRankTerm
  linarith only [terminalUpperTerm_nonneg D v (r i), terminalCDFTerm_nonneg D v (r i),
    terminal_equal_sum_nonneg D v r i]

theorem terminalEnvelope_ge_cdf (D : Trial) (v : ℝ) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (i : Fin n) (hi : r i ∈ activeRanks D) (low : cdf D (freeQuantile D (r i)) < v) :
    cdf D (freeQuantile D (r i)) * cube D (freeQuantile D (r i)) ≤ terminalEnvelope D v p q r := by
  apply le_trans _ (terminal_rank_le_envelope D v p q r i)
  have hu : terminalCDFTerm D v (r i) =
      cdf D (freeQuantile D (r i)) * cube D (freeQuantile D (r i)) := by
    simp [terminalCDFTerm, activeRead, hi, low]
  rw [← hu]
  unfold terminalRankTerm
  linarith only [terminalUpperTerm_nonneg D v (r i), terminalCutTerm_nonneg D v (r i),
    terminal_equal_sum_nonneg D v r i]

theorem terminalEnvelope_ge_equal (D : Trial) (v : ℝ) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) (hi : r i ∈ activeRanks D) (hj : r j ∈ activeRanks D)
    (low : cdf D (freeQuantile D (r i)) < v)
    (eq : freeQuantile D (r j) = freeQuantile D (r i)) :
    cube D (freeQuantile D (r i)) ≤ terminalEnvelope D v p q r := by
  apply le_trans _ (terminal_rank_le_envelope D v p q r i)
  have hu : (if i = j then 0 else terminalEqualTerm D v (r i) (r j)) =
      cube D (freeQuantile D (r i)) := by
    simp [hij, terminalEqualTerm, activeRead, hi, low, activeEqualRank, hj, eq]
  rw [← hu]
  have hsum : (if i = j then 0 else terminalEqualTerm D v (r i) (r j)) ≤
      ∑ k : Fin n, if i = k then 0 else terminalEqualTerm D v (r i) (r k) := by
    apply Finset.single_le_sum _ (Finset.mem_univ j)
    intro k _
    split_ifs
    · exact le_rfl
    · exact terminalEqualTerm_nonneg D v _ _
  exact hsum.trans (le_add_of_nonneg_left (add_nonneg
    (add_nonneg (terminalUpperTerm_nonneg D v _) (terminalCutTerm_nonneg D v _))
    (terminalCDFTerm_nonneg D v _)))

theorem activeRead_measurable (D : Trial) {g : Level → ℝ} (hg : Measurable g) :
    Measurable (activeRead D g) :=
  (hg.comp (parisiFreeQuantile_measurable D.profile.val D.s)).indicator measurableSet_Ioo

theorem terminalRegularTerm_measurable (D : Trial) (hρ : 0 < D.ρ) {n : ℕ}
    (o : Fin 3 → Fin 2 ⊕ Fin n) :
    Measurable (fun u : (Level × Level) × (Fin n → ℝ) =>
      terminalRegularTerm D u.1.1 u.1.2 u.2 o) := by
  by_cases ho : SingleFreshRoster o
  · simp only [terminalRegularTerm, ite_eq_left ho]
    exact measurable_const
  simp only [terminalRegularTerm, ite_eq_right ho]
  apply Finset.measurable_prod
  intro a _
  have hm : Measurable (fun z : Level => cube D z ^ (1/3 : ℝ)) :=
    ((cube_continuous D hρ).rpow_const (fun _ => Or.inr (by norm_num))).measurable
  cases h : o a with
  | inl i =>
    fin_cases i
    · exact hm.comp measurable_fst.fst
    · exact hm.comp measurable_fst.snd
  | inr i =>
    exact (activeRead_measurable D hm).comp ((measurable_pi_apply i).comp measurable_snd)

theorem terminalEqualTerm_measurable (D : Trial) (v : ℝ) (hρ : 0 < D.ρ) :
    Measurable (fun u : ℝ × ℝ => terminalEqualTerm D v u.1 u.2) := by
  have hcdf : Measurable (fun z : Level => cdf D z) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hlow : MeasurableSet {z : Level | cdf D z < v} := measurableSet_lt hcdf measurable_const
  have hq := parisiFreeQuantile_measurable D.profile.val D.s
  have hSame : MeasurableSet {u : ℝ × ℝ | u.2 ∈ activeRanks D ∧
      freeQuantile D u.2 = freeQuantile D u.1} :=
    (measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_eq_fun (hq.comp measurable_snd) (hq.comp measurable_fst))
  have hF : Measurable (fun u : ℝ × ℝ => activeEqualRank D u.1 u.2) :=
    measurable_const.piecewise hSame measurable_const
  exact ((activeRead_measurable D ((cube_continuous D hρ).measurable.indicator hlow)).comp
    measurable_fst).mul hF

theorem terminalEnvelope_measurable (D : Trial) (v : ℝ) {n : ℕ} (hρ : 0 < D.ρ)
    (hMap : Measurable (varianceMap D)) :
    Measurable (fun u : (Level × Level) × (Fin n → ℝ) =>
      terminalEnvelope D v u.1.1 u.1.2 u.2) := by
  have hcdf : Measurable (fun z : Level => cdf D z) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hlow : MeasurableSet {z : Level | cdf D z < v} := measurableSet_lt hcdf measurable_const
  have hhigh : MeasurableSet {z : Level | v ≤ cdf D z} := measurableSet_le measurable_const hcdf
  have hm := (cube_continuous D hρ).measurable
  have hUpper : Measurable (terminalUpperTerm D v) := activeRead_measurable D (hm.indicator hhigh)
  have hCut : Measurable (terminalCutTerm D v) :=
    activeRead_measurable D (((measurable_const.mul (measurable_subtype_coe.comp hMap)).mul hm).indicator hlow)
  have hCDF : Measurable (terminalCDFTerm D v) := activeRead_measurable D ((hcdf.mul hm).indicator hlow)
  apply Measurable.add
  · exact Finset.measurable_sum _ fun o _ => terminalRegularTerm_measurable D hρ o
  · apply Finset.measurable_sum
    intro i _
    have hi : Measurable (fun u : (Level × Level) × (Fin n → ℝ) => u.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    apply Measurable.add (((hUpper.comp hi).add (hCut.comp hi)).add (hCDF.comp hi))
    apply Finset.measurable_sum
    intro j _
    by_cases hj : i = j
    · simp only [ite_eq_left hj]
      exact measurable_const
    · simp only [ite_eq_right hj]
      exact (terminalEqualTerm_measurable D v hρ).comp
        (hi.prodMk ((measurable_pi_apply j).comp measurable_snd))

end SKUpper.Route.MarkedHeat.ThirdNative
