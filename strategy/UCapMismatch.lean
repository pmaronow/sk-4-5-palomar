module
public import UCapRanks

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativeFollowup
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

private theorem cap_center_eq_height (O D : Trial) {i j : ℕ} {x : ℝ}
    (hx : x ∈ capSuffixRanks O D i j) :
    trialCenter O x = (1-rampWeight O.N)*capAssigned O j+rampWeight O.N*x := by
  let H := capBlockWidth O
  let A := O.ρ/hardStart O.N
  have he : Cap.stop H x = ((j:ℝ)+1)*H := by
    have hj : Cap.index H x = j := hx.2.1
    unfold Cap.stop Cap.start
    rw [hj]
    ring
  have hej : canonicalFreeRank O (Cap.stop H x) = capAssigned O j := by rw [he]; rfl
  change Cap.center (canonicalFreeRank O) H (rankCut A) (rankSlope (radius O.N) A)
    (rampWeight O.N) x = _
  unfold Cap.center Cap.capped
  rw [hej,min_eq_right (show capAssigned O j ≤ Cap.line (canonicalFreeRank O) H (rankCut A)
    (rankSlope (radius O.N) A) x from hx.2.2.le)]

set_option maxHeartbeats 1500000 in
theorem cap_assigned_discrepancies (O : Trial) (hρ : hardStart O.N ≤ O.ρ) (i : ℕ)
    (μ : Profile O.s) (ho : Ordinary O)
    (hp : Penalized (atProfile O μ) (trialCenter O)) :
    let D := atProfile O μ
    (∑ j : Fin (capSuffixCount O D i), ∫ q, (expectedSelfOverlap D q-capAssigned O j.val)^2 ∂capSuffixLaw O D i j) ≤
      8*rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O)+2*(rampWeight O.N)^2 := by
  intro D
  let ν := freeRanks D.s
  let S := Ioo (0:ℝ) (1-D.s)
  let Q := freeQuantile D
  let C := trialCenter O
  let ε := rampWeight O.N
  let J := Fin (capSuffixCount O D i)
  let E := fun j : J => capSuffixRanks O D i j.val
  let f := fun x : ℝ => (canonicalFreeRank D x-C x)^2
  let F := fun x : ℝ => 8*f x+2*ε^2
  let d := fun j : J => fun q : Level => (expectedSelfOverlap D q-capAssigned O j.val)^2
  let _ : IsFiniteMeasure ν := ⟨by unfold ν freeRanks; rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hS : ∀ᵐ x ∂ν, x ∈ S := ae_restrict_mem measurableSet_Ioo
  have hs : D.s = O.s := rfl
  have hm : ν.real univ ≤ 1 := by
    unfold ν freeRanks
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_ofReal (by linarith only [D.floorRange.2])]
    linarith only [D.floorRange.1]
  have hCenter := (centerValid O hρ).1
  have hIntF₀ : Integrable f ν := by
    refine Integrable.of_bound (((leftRankMono D).measurable.sub hCenter.1).pow_const 2).aestronglyMeasurable 1
      (hS.mono fun x hx => ?_)
    have hx' : x ∈ Ioo (0:ℝ) (1-O.s) := hx
    have hC := hCenter.2.2 x hx'
    have hQ : canonicalFreeRank D x ∈ Icc (0:ℝ) 1 := (Q x).property
    have hAbs : |canonicalFreeRank D x-C x| ≤ 1 :=
      abs_le.2 ⟨by linarith only [hQ.1,hC.2],by linarith only [hQ.2,hC.1]⟩
    change ‖(canonicalFreeRank D x-C x)^2‖ ≤ 1
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hAbs
  have hIntF : Integrable F ν := (hIntF₀.const_mul 8).add (integrable_const _)
  have hF (x : ℝ) : 0 ≤ F x := by unfold F f; positivity
  have hEm (j : J) : MeasurableSet (E j) := capSuffixRanks_measurable O D i j.val
  have hEd : Pairwise (fun j k : J => Disjoint (E j) (E k)) :=
    fun j k hjk => capSuffixRanks_disjoint O D i (fun h => hjk (Fin.ext h))
  have hQ : Measurable Q := parisiFreeQuantile_measurable D.profile.val D.s
  have hd (j : J) : Measurable (d j) := ((mean_measurable D).sub_const _).pow_const 2
  have hPrice (j : J) : (∫ q, d j q ∂capSuffixLaw O D i j) ≤ ∫ x in E j, F x ∂ν := by
    change (∫ q, d j q ∂(ν.restrict (E j)).map Q) ≤ _
    rw [integral_map hQ.aemeasurable (hd j).aestronglyMeasurable]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hIntF.restrict ?_
    filter_upwards [ae_restrict_mem (hEm j),ae_mono Measure.restrict_le_self hS,
      ae_mono Measure.restrict_le_self (native.contact.2 D C hp)] with x hx hxS hxC
    let a := capAssigned O j.val
    have he := cap_center_eq_height O D hx
    change C x = (1-ε)*a+ε*x at he
    change 2*canonicalFreeRank D x = expectedSelfOverlap D (Q x)+C x at hxC
    have hA : a ∈ Icc (0:ℝ) 1 := (freeQuantile O _).property
    have hAbs : |x-a| ≤ 1 := abs_le.2 ⟨by linarith only [hxS.1,hA.2],
      by linarith only [hxS.2,D.floorRange.1,hA.1]⟩
    have hε : 0 ≤ ε := (centerScales O hρ).2.2.1.le
    have hC : |C x-a| ≤ ε := by
      rw [he,show (1-ε)*a+ε*x-a = ε*(x-a) by ring,abs_mul,abs_of_nonneg hε]
      exact mul_le_of_le_one_right hε hAbs
    have hSq : (C x-a)^2 ≤ ε^2 := by
      rw [← sq_abs (C x-a)]
      exact pow_le_pow_left₀ (abs_nonneg _) hC 2
    have hEq : expectedSelfOverlap D (Q x)-a = 2*(canonicalFreeRank D x-C x)+(C x-a) := by
      linarith only [hxC]
    change (expectedSelfOverlap D (Q x)-a)^2 ≤ 8*(canonicalFreeRank D x-C x)^2+2*ε^2
    rw [hEq]
    nlinarith only [hSq,sq_nonneg (2*(canonicalFreeRank D x-C x)-(C x-a))]
  calc
    _ ≤ ∑ j : J, ∫ x in E j, F x ∂ν := Finset.sum_le_sum fun j _ => hPrice j
    _ = ∫ x in ⋃ j : J, E j, F x ∂ν :=
      (integral_iUnion_fintype hEm hEd (fun _ => hIntF.integrableOn)).symm
    _ ≤ ∫ x, F x ∂ν := integral_mono_measure Measure.restrict_le_self (.of_forall hF) hIntF
    _ = 8*rankDistanceSq D.s (canonicalFreeRank D) C+ν.real univ*(2*ε^2) := by
      unfold F
      rw [integral_add (hIntF₀.const_mul 8) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
      rfl
    _ ≤ _ := by
      have hDist : rankDistanceSq D.s (canonicalFreeRank D) C ≤
          rankDistanceSq O.s (canonicalFreeRank O) (trialCenter O) := by
        rw [← mismatch D C hp]
        exact trialCenterMismatch O μ ho hp
      exact add_le_add (mul_le_mul_of_nonneg_left hDist (by norm_num))
        (mul_le_of_le_one_left (by positivity) hm)

end
end SKSharp.UpperFlank
