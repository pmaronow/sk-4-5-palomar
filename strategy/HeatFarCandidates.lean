module
public import HeatFarDirectCost
public import HeatNamedContinuity

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

variable (D : Trial)

abbrev Levels3 := Level × Level × Level

def fourPayoff (w : ℝ) (m j : ℕ) (t q : Level) :=
  productPairPayoff D t q w m j (0:Fin 4) 1 2 3 (Finset.univ : Finset (Fin 4))

def pivotMoment (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q : Level) : ℝ :=
  namedTrialEndpoint D hρ Finset.univ (fourPayoff D w m j t q)
    ((pivotPairSlots t q (1:Fin 4) 3).plug (.leaf (0 ::ₘ {2})))

def cutMoment (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q u : Level) : ℝ :=
  let T := if u≤t then (pairBranchSlots t u q (0:Fin 4) 1 3).plug (twig 2)
    else (leafPairSlots t u q (0:Fin 4) 1 3).plug (twig 2)
  namedTrialEndpoint D hρ Finset.univ (fourPayoff D w m j t q) T

abbrev optionalMoment (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q : Level) (u : Option Level) :=
  u.elim (pivotMoment D hρ w m j t q) (cutMoment D hρ w m j t q)

private theorem pivotProfile_count (t q : Level) (z : Fin 4) :
    @Multiset.count (Fin 4) (fun a b => Classical.propDecidable (a=b)) z ((pivotPairSlots t q (1:Fin 4) 3).plug (.leaf (0 ::ₘ {2}))).labels=1 := by
  unfold pivotPairSlots
  split_ifs <;> apply (@Multiset.count_eq_one_of_mem (Fin 4) (fun a b => Classical.propDecidable (a=b))) <;>
    simp only [plug,CompactForest.append,CompactTree.labels,forestLabels,twig,add_zero] <;>
    first | decide | (fin_cases z <;> decide)

private theorem branchProfile_count (t u q : Level) (z : Fin 4) :
    @Multiset.count (Fin 4) (fun a b => Classical.propDecidable (a=b)) z ((pairBranchSlots t u q (0:Fin 4) 1 3).plug (twig 2)).labels=1 := by
  unfold pairBranchSlots
  split_ifs <;> apply (@Multiset.count_eq_one_of_mem (Fin 4) (fun a b => Classical.propDecidable (a=b))) <;>
    simp only [plug,CompactForest.append,CompactTree.labels,forestLabels,twig,add_zero,two] <;>
    first | decide | (fin_cases z <;> decide)

private theorem leafProfile_count (t u q : Level) (z : Fin 4) :
    @Multiset.count (Fin 4) (fun a b => Classical.propDecidable (a=b)) z ((leafPairSlots t u q (0:Fin 4) 1 3).plug (twig 2)).labels=1 := by
  unfold leafPairSlots
  split_ifs <;> apply (@Multiset.count_eq_one_of_mem (Fin 4) (fun a b => Classical.propDecidable (a=b))) <;>
    simp only [plug,CompactForest.append,CompactTree.labels,forestLabels,twig,add_zero] <;>
    first | decide | (fin_cases z <;> decide)

theorem pivotMoment_integral (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q : Level) :
    pivotMoment D hρ w m j t q = ∫ ω, oneLeaf D t w m ω*fixedPairPower D q j ω ∂law D :=
  pivotPair_readout D hρ t q w m j Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
    (Finset.mem_univ _) (fun z _ => pivotProfile_count t q z)

theorem cutMoment_integral (hN : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q u : Level) :
    cutMoment D hρ w m j t q u = ∫ ω, projectedLocal D t w m (some u) ω*fixedPairPower D q j ω ∂law D := by
  unfold cutMoment
  by_cases h : u≤t
  · simp only [ite_eq_left h]
    refine (branchPair_readout D hN hρ h q w m j (by decide : (0:Fin 4)≠1) Finset.univ
      (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (fun z _ => branchProfile_count t u q z)).trans ?_
    have he := (condExp_congr_ae (m := past D u) (sidePair_cond hN hρ t w m)).trans
      (by simpa only [min_eq_right h] using (Moving.tower (D := D) (q := t) (r := u) (F := oneLeaf D t w m) hN hρ))
    exact integral_congr_ae (he.mono fun ω hω => congrArg (·*fixedPairPower D q j ω) hω)
  · simp only [ite_eq_right h]
    have ht := (lt_of_not_ge h).le
    exact (leafPair_readout D hρ ht q w m j Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      (Finset.mem_univ _) (fun z _ => leafProfile_count t u q z)).trans
      (integral_congr_ae ((localRedraw_cond D hN hρ ht w m).mono fun ω hω => congrArg (·*fixedPairPower D q j ω) hω))

theorem optionalMoment_integral (hN : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q : Level) (u : Option Level) :
    optionalMoment D hρ w m j t q u = ∫ ω, projectedLocal D t w m u ω*fixedPairPower D q j ω ∂law D := by
  cases u with
  | none => exact pivotMoment_integral D hρ w m j t q
  | some u => exact cutMoment_integral D hN hρ w m j t q u

theorem optionalMoment_nonneg (hN : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q : Level) (u : Option Level) :
    0≤optionalMoment D hρ w m j t q u := by
  rw [optionalMoment_integral D hN hρ]
  exact integral_nonneg_of_ae ((projectedLocal_nonneg D t w m u).mono fun ω h => mul_nonneg h (oneLeaf_nonneg D q 1 j ω))

theorem optionalMoment_bound (hN : 2≤D.N) (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) (t q : Level) (u : Option Level) :
    optionalMoment D hρ w m j t q u ≤ (2/|w|)^m*(2:ℝ)^j := by
  rw [optionalMoment_integral D hN hρ]
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure (law D) := inferInstanceAs (IsProbabilityMeasure ((physicalLaw D).completion))
  have hJ := (fixedPairPower_mark D q j).bounded
  have hG : MemLp (projectedLocal D t w m u) ⊤ (law D) := by
    cases u with
    | none => exact oneLeaf_bounded D t w m
    | some u => exact (oneLeaf_bounded D t w m).condExp le_top
  have hH : ∀ᵐ ω ∂law D, projectedLocal D t w m u ω≤(2/|w|)^m := by
    cases u with
    | none => exact .of_forall (oneLeaf_bound D t w m)
    | some u =>
      have ht := condExp_mono (m := past D u) ((oneLeaf_bounded D t w m).integrable le_top)
        (integrable_const ((2/|w|)^m)) (.of_forall (oneLeaf_bound D t w m))
      rw [condExp_of_stronglyMeasurable (pastLe hN hρ u) stronglyMeasurable_const (integrable_const _)] at ht
      exact ht
  have hi : Integrable (fun ω => projectedLocal D t w m u ω*fixedPairPower D q j ω) (law D) :=
    (hG.fun_mul hJ).integrable le_top
  refine (integral_mono_ae hi (integrable_const _) ?_).trans_eq (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [hH,(fixedPairPower_mark D q j).range] with ω hg hj
  exact mul_le_mul hg hj.2 hj.1 (by positivity)

end
end SKSharp.Heat.Spine
