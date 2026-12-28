module
public import UActualMixedMask
public import UActualQuadraticSections
public import UPhysicalMomentCS
public import URawCubeEnvelope
public import SKUpper.Assemblies.III.RouteSingleForkMixedRankOrigin
import all URawSourcePairRanks
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set SKUpper SKUpper.Route SKSharp.RawTape
open scoped BigOperators Classical ENNReal

namespace SKSharp
noncomputable section

open MarkedHeat.ThirdNative
open private SKSharp.RawTape.headSlots SKSharp.RawTape.tailSlots SKSharp.RawTape.head_prepend
  SKSharp.RawTape.tail_prepend from URawSourcePairRanks
open private momentPower_bounds measurable_momentPower from SKUpper.W.K_5_5c_full_f3c214a9c3e0.Main
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private theorem trueReplicaSquare_eq_moment (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    replicaVariance D q = momentPower D q .overlap 2 := by
  unfold replicaVariance
  rw [← replica_centered_square D hρ q]
  simp only [momentPower,sq_abs]

def actualMixedCauchyConstant (β : ℝ) : ℝ := β^4/8*((2048:ℝ)^2*6*4*(2:ℝ)^4)

theorem actualMixed_pointwise {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D) (q : Level) :
    |S.mixed q| ≤ actualMixedCauchyConstant D.β * Real.sqrt (defect D) * Real.sqrt (replicaVariance D q) := by
  let A := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  let F := actualMixedMaskedTest A.val q
  let V := replicaVariance D
  let h := fun z => Real.sqrt (V z)
  let G (r : Fin 4 → ℝ) := (6*h q)*∑ i, paidRead D h (r i)
  have hv (z : Level) : 0 ≤ h z := Real.sqrt_nonneg _
  have hx (z : Level) : h z ≤ 2 := by
    have hm := (momentPower_bounds D z .overlap 2).2
    have h := Real.sqrt_le_sqrt (le_of_eq (trueReplicaSquare_eq_moment D clock.1.1 z) |>.trans hm)
    simpa only [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] using h
  have hp (w : ℝ) : 0 ≤ paidRead D h w := indicator_nonneg (fun _ _ => hv _) _
  have hb (w : ℝ) : paidRead D h w ≤ 2 := by
    unfold paidRead
    by_cases he : w ∈ paidRanks D
    · rw [indicator_of_mem he]
      exact hx _
    · rw [indicator_of_notMem he]
      norm_num
  have hR : Measurable h := by
    have e : V = fun z => momentPower D z .overlap 2 := funext (trueReplicaSquare_eq_moment D clock.1.1)
    unfold h
    rw [e]
    exact (measurable_momentPower D .overlap 2).sqrt
  have hGm : Measurable G := measurable_const.mul
    (Finset.measurable_sum _ fun i _ =>
      ((hR.comp (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)).indicator
        measurableSet_Ioo).comp (measurable_pi_apply i))
  have hG (r : Fin 4 → ℝ) : 0 ≤ G r := mul_nonneg (by positivity [hv q])
    (Finset.sum_nonneg fun i _ => hp (r i))
  have hG' (r : Fin 4 → ℝ) : G r ≤ (6*h q)*8 := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hb (r i))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    norm_num at hsum
    exact mul_le_mul_of_nonneg_left hsum (by positivity [hv q])
  have read (u : A.val.FirstChoice) (hu : occupiedMove D A.val.base.skeleton u)
      (v : A.val.SecondChoice u) (hv' : occupiedMove D (u.apply A.val.first).after.skeleton v) :
      |(moveCDF D A.val.base.skeleton u * moveCDF D (u.apply A.val.first).after.skeleton v) * F u v| ≤
        G (prependPair (moveRankPair u) (prependPair (moveRankPair v) Fin.elim0)) := by
    let U := u.apply A.val.first
    let Y := v.apply (A.val.second u)
    let X := A.val.summand u v
    let r := prependPair (moveRankPair u) (prependPair (moveRankPair v) Fin.elim0)
    by_cases hc : moveCDF D A.val.base.skeleton u = 0
    · simpa only [hc,zero_mul,abs_zero] using hG r
    by_cases hd : moveCDF D U.after.skeleton v = 0
    · simpa only [show moveCDF D (u.apply A.val.first).after.skeleton v = 0 from hd,
        mul_zero,zero_mul,abs_zero] using hG r
    by_cases hMask : singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X
    · simpa only [F,actualMixedMaskedTest,show A.val.summand u v = X from rfl,
        ite_eq_left hMask,mul_zero,abs_zero] using hG r
    obtain ⟨w,hw,hMeet⟩ := singleForkMixedPaidOrigin A u v
      (occupiedMove_coefficient_ne hu hc) (occupiedMove_coefficient_ne hv' hd) hMask
    have hSlot : ∃ i : Fin 4, r i = w ∧ r i ∈ paidRanks D := by
      rcases List.mem_append.mp hw with hu' | hv''
      · obtain ⟨i,he,ha⟩ := occupiedMove_creation_slot hu hu'
        have he' : r (headSlots 2 i) = w := (head_prepend _ _ _).trans he
        exact ⟨_,he',he'.symm ▸ ha⟩
      · obtain ⟨i,he,ha⟩ := occupiedMove_creation_slot hv' hv''
        have he' : r (tailSlots 2 (headSlots 0 i)) = moveSlots (moveRankPair v) i :=
          (tail_prepend _ _ _).trans (head_prepend _ _ _)
        have ee := he'.trans he
        exact ⟨_,ee,ee.symm ▸ ha⟩
    obtain ⟨i,he,hi⟩ := hSlot
    have hPay : h (freeQuantile D w) ≤ ∑ j, paidRead D h (r j) := by
      have h := Finset.single_le_sum (fun j _ => hp (r j)) (Finset.mem_univ i)
      rwa [paidRead,indicator_of_mem hi,he] at h
    have hRest := physicalSourceMoment_abs_le D hN clock.1.1 clock X 0 1
      (Y.keep.spin_injective.ne U.distinct) Y.distinct
    change |physicalSourceMoment D X 0 1 (fun _ => 1)| ≤
      h (pairMeet X.history.original X.first) * h (pairMeet X.history.original X.second) at hRest
    have hRest' : |physicalSourceMoment D X 0 1 (fun _ => 1)| ≤ h q * h (freeQuantile D w) := by
      rcases hMeet with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩
      · rwa [h₁,h₂] at hRest
      · rwa [h₁,h₂,mul_comm] at hRest
    have hS := ActualRestoration.actualScalarCumulant_abs_le_six clock mass X 0 1
    have c₁ := moveCDF_unit D A.val.base.skeleton u
    have c₂ := moveCDF_unit D U.after.skeleton v
    have hb₁ : 0 ≤ moveCDF D A.val.base.skeleton u * moveCDF D U.after.skeleton v := mul_nonneg c₁.1 c₂.1
    have hb₂ : moveCDF D A.val.base.skeleton u * moveCDF D U.after.skeleton v ≤ 1 :=
      (mul_le_mul_of_nonneg_right c₁.2 c₂.1).trans (by simpa only [one_mul] using c₂.2)
    change |(moveCDF D A.val.base.skeleton u * moveCDF D U.after.skeleton v) *
      (if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0 else singleForkRawTestV4 (D := D) X)| ≤ G r
    rw [ite_eq_right hMask,singleForkRawTestV4,abs_mul,abs_of_nonneg hb₁,abs_mul]
    calc
      _ ≤ |scalarSourceCumulant D X 0 1| * |physicalSourceMoment D X 0 1 (fun _ => 1)| :=
        mul_le_of_le_one_left (by positivity) hb₂
      _ ≤ 6 * (h q*h (freeQuantile D w)) := mul_le_mul hS hRest' (abs_nonneg _) (by norm_num)
      _ = (6*h q)*h (freeQuantile D w) := by ring
      _ ≤ G r := mul_le_mul_of_nonneg_left hPay (by positivity [hv q])
  have hA := ActualRestoration.connectedPrefix_tape_bound A.val (by decide) F G hGm hG hG' read
  rw [actualMixed_eq_mask clock mass S q]
  change |sourcePrefactor D false * A.val.integral F| ≤ _
  rw [abs_mul]
  have price := mul_le_mul (sourcePrefactor_bound D) hA (abs_nonneg _) (by positivity)
  refine price.trans ?_
  have hDef (r : Level) : 0 ≤ V r := replicaVariance_nonneg D r
  obtain ⟨hi,hI⟩ := physicalVarianceRoot_integral D clock.1.1 (η := freeMeasure D) le_rfl
  obtain ⟨hOne,hOneEq⟩ := paidRead_integrable_integral D hi
  have hTerm (i : Fin 4) := overlay_eval_price D i hOne hp
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ => (hTerm i).2
  rw [hOneEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have heG : (∫ r, G r ∂tapeLaw D 4) = (6*h q)*∑ i : Fin 4, ∫ r, paidRead D h (r i) ∂tapeLaw D 4 := by
    unfold G
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hTerm i).1)]
  have hμ : (freeMeasure D).real univ ≤ 1 := by
    rw [measureReal_def,freeMeasure,QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (by linarith only [D.floorRange.2])]
    linarith only [D.floorRange.1]
  have hI' : (∫ z, h z ∂freeMeasure D) ≤ Real.sqrt (defect D) :=
    hI.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hμ))
  rw [heG]
  have hI₂ := mul_le_mul_of_nonneg_left hI' (show 0 ≤ (2:ℝ)^4 by positivity)
  have hP := hSum.trans (mul_le_mul_of_nonneg_left hI₂ (show 0 ≤ (4:ℝ) by norm_num))
  have hFinal := mul_le_mul_of_nonneg_left hP
    (show 0 ≤ D.β^4/8*((2048:ℝ)^2*(6*h q)) by positivity [hv q])
  simp only [actualMixedCauchyConstant,h,V] at hFinal ⊢
  convert hFinal using 1 <;> ring

end
end SKSharp
