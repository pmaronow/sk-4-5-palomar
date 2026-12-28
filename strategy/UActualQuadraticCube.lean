module
public import UQuadraticRawFTC
import all URawSourcePairRanks
import all SKUpper.Assemblies.III.RouteTaylorPolarizedJets
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper SKUpper.Route SKSharp.RawTape
open scoped BigOperators Classical ENNReal

namespace SKSharp.ActualRestoration
noncomputable section

open MarkedHeat.ThirdNative
open Marked.NativeSchedule (SingleForkExterior)
open private SKSharp.RawTape.headSlots SKSharp.RawTape.tailSlots SKSharp.RawTape.head_prepend
  SKSharp.RawTape.tail_prepend from URawSourcePairRanks
open private within_integral_sub from SKUpper.Assemblies.III.RouteTaylorPolarizedJets
open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4
open PrivateForkGeometry (withinMoveSectionTestsV6)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private def quadC (D : Trial) : ℝ := 4*Real.exp (2114*D.β^2)

private def quadPay (D : Trial) (p : Level) (r : Fin 6 → ℝ) : ℝ :=
  if GoodTape D r then 6*quadC D*cubeTapeEnvelope D (pairCubePrice D) p p r else 48

private theorem quadPay_measurable (D : Trial) (p : Level) : Measurable (quadPay D p) :=
  (measurable_const.mul (cubeTapeEnvelope_measurable D (pairCubePrice_measurable D) p p 6)).piecewise
    (measurableSet_goodTape D 6) measurable_const

private theorem quadPay_bounds (D : Trial) (hN : 2 ≤ D.N) (p : Level) (r : Fin 6 → ℝ) :
    0 ≤ quadPay D p r ∧ quadPay D p r ≤ max (6*quadC D*72) 48 := by
  unfold quadPay
  split_ifs
  · have hC : 0 ≤ 6*quadC D := by unfold quadC; positivity
    have hR (i : Fin 6) : 0 ≤ paidRead D (pairCubePrice D) (r i) ∧
        paidRead D (pairCubePrice D) (r i) ≤ 9 := by
      unfold paidRead
      by_cases hi : r i ∈ paidRanks D
      · rw [indicator_of_mem hi]
        exact pairCubePrice_bounds D hN _
      · rw [indicator_of_notMem hi]
        norm_num
    have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) (fun i _ => (hR i).2)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
    norm_num at hSum
    have hE : cubeTapeEnvelope D (pairCubePrice D) p p r ≤ 72 := by
      unfold cubeTapeEnvelope
      linarith only [hSum,(pairCubePrice_bounds D hN p).2]
    refine ⟨mul_nonneg hC ?_,(mul_le_mul_of_nonneg_left hE hC).trans (le_max_left _ _)⟩
    unfold cubeTapeEnvelope
    exact add_nonneg (add_nonneg (pairCubePrice_bounds D hN p).1 (pairCubePrice_bounds D hN p).1)
      (Finset.sum_nonneg fun i _ => (hR i).1)
  · exact ⟨by norm_num,le_max_right _ _⟩

private theorem actualWeightedRestJet_slice {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (heat : ActualSourceAxisDerivativeOn D) (A : SourceChoices D)
    (geo : RealizedSourceChoices D A) {p : Level} (hp : prescribedOriginal D p)
    (packet : singleForkAppendsChoice D p) (u : packet.val.FirstChoice)
    (hu : occupiedMove D packet.val.base.skeleton u)
    (hcu : moveCDF D packet.val.base.skeleton u ≠ 0)
    (v : packet.val.SecondChoice u)
    (hv : occupiedMove D (u.apply packet.val.first).after.skeleton v)
    (hcv : moveCDF D (u.apply packet.val.first).after.skeleton v ≠ 0) (ζ : SourceParameters) :
    let C := packet.val
    let U := u.apply C.first
    let Y := v.apply (C.second u)
    let X := C.summand u v
    let Z := decoratedRest (D := D) X (Fin.pos Y.first)
      (Y.keep.spin_injective.ne U.distinct) Y.distinct
    let W := moveCDF D C.base.skeleton u * moveCDF D U.after.skeleton v * scalarSourceCumulant D X 0 1
    |W*sourceJet A ζ [1] [Z.raw]| ≤ rawStepConstant D.β *
      ∫ w : Fin 2 → ℝ, quadPay D p (prependPair (moveRankPair u) (prependPair (moveRankPair v) w))
       ∂tapeLaw D 2 := by
  let C := packet.val
  let U := u.apply C.first
  let Y := v.apply (C.second u)
  let X := C.summand u v
  let Z := decoratedRest (D := D) X (Fin.pos Y.first)
    (Y.keep.spin_injective.ne U.distinct) Y.distinct
  let W := moveCDF D C.base.skeleton u * moveCDF D U.after.skeleton v * scalarSourceCumulant D X 0 1
  let r (w : Fin 2 → ℝ) := prependPair (moveRankPair u) (prependPair (moveRankPair v) w)
  have hW : |W| ≤ 6 := by
    have h₀ := moveCDF_unit D C.base.skeleton u
    have h₁ := moveCDF_unit D U.after.skeleton v
    have hS := actualScalarCumulant_abs_le_six clock mass X 0 1
    unfold W
    rw [abs_mul,abs_mul,abs_of_nonneg h₀.1,abs_of_nonneg h₁.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_mul_of_nonneg_right h₀.2 h₁.1).trans (by simpa only [one_mul] using h₁.2))).trans hS
  have hm : Measurable (fun w => quadPay D p (r w)) :=
    (quadPay_measurable D p).comp
      (((prependPair_measurable 4).comp measurable_prodMk_left).comp
        ((prependPair_measurable 2).comp measurable_prodMk_left))
  have har : ∀ T ∈ [Z.raw], T.arity + 2*([1] : List (Fin 2)).length ≤ 16 := by
    intro T ht
    rcases List.mem_singleton.mp ht with rfl
    have h₀ : U.arity ≤ 4 := (Marked.addressedAppend_arity_bounds U).2
    have h₁ : Y.arity ≤ U.arity+2 := (Marked.addressedAppend_arity_bounds Y).2
    change Y.arity+2 ≤ 16
    omega
  have hEnd (w : Fin 2 → ℝ) (a : ℝ) (ys : List (RawTreeTest D))
      (path : RawTerminalPath A [1] [Z.raw] w a ys) :
      |(W*a)*sourceJet A ζ [] ys| ≤ quadPay D p (r w) := by
    obtain ⟨es,hys,hcount,hRate⟩ := decorate_path path [Z] rfl
    have ht : totalPairs es = 3 := hcount.trans (by rfl)
    have hCoef : totalCoefficient es = 1 := hRate.trans (by simp [SKSharp.RawTape.totalCoefficient,Z,decoratedRest])
    rw [abs_mul,abs_mul,abs_of_nonneg path.unit.1,← hys]
    have hWa : |W| * a ≤ 6 := (mul_le_of_le_one_right (abs_nonneg _) path.unit.2).trans hW
    by_cases hg : GoodTape D (r w)
    · rw [quadPay,ite_eq_left hg]
      let t₀ := headSlots 4
      let t₁ := (headSlots 2).trans (tailSlots 4)
      let t₂ := (tailSlots 2).trans (tailSlots 4)
      have hnone (i : Fin 6) (hi : r w i ∈ Ioo 0 (1-D.s)) := (hg i hi).2
      have hs₀ : PairRankState D p p (r w) ∅ C.base :=
        pairRankState_single packet.property.1 hp.1.1 hp.1.2
      have hs₁ := hs₀.within (by decide) C.first C.firstGeometry u hu hcu t₀
        (fun i => head_prepend (moveRankPair u) _ i) (fun i => hnone (t₀ i))
      have hRead₁ (i : Fin 2) : r w (t₁ i) = moveSlots (moveRankPair v) i :=
        (tail_prepend (moveRankPair u) _ (headSlots 2 i)).trans (head_prepend (moveRankPair v) w i)
      have hs₂ := hs₁.within (Fin.pos U.first) (C.second u) (C.secondGeometry u) v hv hcv t₁
        hRead₁ (fun i => hnone (t₁ i))
      have hRead₂ (i : Fin 2) : r w (t₂ i) = w i :=
        (tail_prepend (moveRankPair u) _ (tailSlots 2 i)).trans (tail_prepend (moveRankPair v) w i)
      have hStates := path.rankState_on geo (r w) hnone t₂ hRead₂ (by
        intro T hT
        rcases List.mem_singleton.mp hT with rfl
        exact hs₂)
      have hArs := path.arity_bound har
      have hPrice := actualRawTerminalCube_price hN clock heat A ζ hp.2 hp.2 (r w) hg es ht
        (fun F hF => hArs _ (hys ▸ List.mem_map.mpr ⟨F,hF,rfl⟩)) (by
          intro F hF ab hab
          have h := hStates F.raw (hys ▸ List.mem_map.mpr ⟨F,hF,rfl⟩)
          exact (h.mono (Finset.subset_univ _)).pair (F.distinct ab hab))
      rw [hCoef,one_mul] at hPrice
      exact (mul_le_mul hWa hPrice (abs_nonneg _) (by norm_num)).trans_eq (by unfold quadC; ring)
    · rw [quadPay,ite_eq_right hg]
      have hPrice := terminalCube_bound clock A ζ es ht (fun F _ ab _ =>
        actualRawPairCube_uniform D hN clock F.raw.history ζ ab.1 ab.2)
      rw [hCoef,one_mul] at hPrice
      exact (mul_le_mul hWa hPrice (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have h := rawJet_tape_bound A ζ [1] [Z.raw] W (quadPay D p ∘ r) hm
    (fun w => (quadPay_bounds D hN p (r w)).1) (fun w => (quadPay_bounds D hN p (r w)).2)
    (by change (1:ℕ)+1 ≤ 5; decide) har hEnd
  simpa only [List.length_cons,List.length_nil,zero_add,pow_one,rankSlots,Function.comp_apply] using h

def actualQuadraticCubeConstant (β : ℝ) : ℝ :=
  β^4/8 * ((2048:ℝ)^2 * rawStepConstant β * (6*(4*Real.exp (2114*β^2))) * (2:ℝ)^6)

theorem actualSingleQuadraticRestoration_price {D : Trial} (hN : 2 ≤ D.N)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (heat : ActualSourceAxisDerivativeOn D) (htop : freeMeasure D {1} = 0)
    {p : Level} (hp : prescribedOriginal D p) :
    |activeQuadratic D .oneOriginal p p 1 - activeQuadratic D .oneOriginal p p 0| ≤
      actualQuadraticCubeConstant D.β *
        (2*pairCubePrice D p + 6*∫ x, pairCubePrice D x ∂freeMeasure D) := by
  obtain ⟨A,geo⟩ := sourceRealization_at_time D clock.1.1
  let geometry : Marked.NativeSchedule.AllGeometry A := fun k H =>
    (geo k H (Marked.NativeSchedule.history_arity_pos H)).1
  let p' : SingleForkExterior := ⟨p,hp.1⟩
  let packet := singleForkScheduledChoice A geometry p'
  let C := packet.val
  let L := rawStepConstant D.β
  let H := quadPay D p
  let g (r : Fin 4 → ℝ) := L * ∫ w, H (spliceTape r w) ∂tapeLaw D 2
  let F (t : ℝ) (u : C.FirstChoice) (v : C.SecondChoice u) :=
    RestorationNative.term D 0 1 none t (C.summand u v)
  have hL : 0 ≤ L := by unfold L rawStepConstant; positivity
  have hH := quadPay_bounds D hN p
  have hHm := quadPay_measurable D p
  have hGm : Measurable g := measurable_const.mul
    ((hHm.comp spliceTape_measurable).stronglyMeasurable.integral_prod_right' (ν := tapeLaw D 2)).measurable
  have hG (r : Fin 4 → ℝ) : 0 ≤ g r := mul_nonneg hL (integral_nonneg fun w => (hH _).1)
  let B := max (6*quadC D*72) 48
  have hG' (r : Fin 4 → ℝ) : g r ≤ L*((tapeLaw D 2).real univ*B) := by
    apply mul_le_mul_of_nonneg_left _ hL
    exact (integral_mono (bounded_integrable _
      ((hHm.comp spliceTape_measurable).comp measurable_prodMk_left)
      (fun w => (hH _).1) (fun w => (hH _).2)) (integrable_const B)
      (fun w => (hH _).2)).trans_eq (by rw [integral_const,smul_eq_mul])
  have hGiven (u : C.FirstChoice) (hu : occupiedMove D C.base.skeleton u)
      (v : C.SecondChoice u) (hv : occupiedMove D (u.apply C.first).after.skeleton v) :
      |(moveCDF D C.base.skeleton u * moveCDF D (u.apply C.first).after.skeleton v) * (F 1 u v-F 0 u v)| ≤
        g (prependPair (moveRankPair u) (prependPair (moveRankPair v) Fin.elim0)) := by
    by_cases hc : moveCDF D C.base.skeleton u = 0
    · simpa only [hc,zero_mul,abs_zero] using hG _
    by_cases hd : moveCDF D (u.apply C.first).after.skeleton v = 0
    · simpa only [hd,mul_zero,zero_mul,abs_zero] using hG _
    let U := u.apply C.first
    let Y := v.apply (C.second u)
    let X := C.summand u v
    let Z := decoratedRest (D := D) X (Fin.pos Y.first)
      (Y.keep.spin_injective.ne U.distinct) Y.distinct
    let W := moveCDF D C.base.skeleton u * moveCDF D U.after.skeleton v * scalarSourceCumulant D X 0 1
    have shift := actualRawRestDifference_integral (actualRepeatedJet D clock heat) A geo X
      (Fin.pos Y.first) (Y.keep.spin_injective.ne U.distinct) Y.distinct
    have hEq : (moveCDF D C.base.skeleton u * moveCDF D U.after.skeleton v) * (F 1 u v-F 0 u v) =
        ∫ t in (0:ℝ)..1, W*sourceJet A (sourceFace 0 t) [1] [Z.raw] := by
      change (_ * _) * ((scalarSourceCumulant D X 0 1 *
        originalTestValue D (sourceFace 0 1) X.history.original (appendRestMoment X false)) -
          scalarSourceCumulant D X 0 1 * originalTestValue D (sourceFace 0 0)
            X.history.original (appendRestMoment X false)) = _
      rw [← mul_sub,← mul_assoc,shift,intervalIntegral.integral_const_mul]
    rw [hEq]
    apply abs_unitIntervalIntegral_le
    intro t _
    simpa only [g,splice_prepend,H,L] using
      actualWeightedRestJet_slice hN clock mass heat A geo hp packet u hu hc v hv hd (sourceFace 0 t)
  have hFirst := connectedPrefix_tape_bound C (by decide) (fun u v => F 1 u v-F 0 u v) g
    hGm hG hG' hGiven
  have hInt : (∫ r, g r ∂tapeLaw D 4) = L * ∫ r, H r ∂tapeLaw D 6 := by
    unfold g
    rw [integral_const_mul,spliceTape_integral D H hHm (fun w => (hH w).1) (fun w => (hH w).2)]
  rw [hInt] at hFirst
  have hFund (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := singleForkSections clock mass geometry p' t ht
  obtain ⟨hi₁,ho₁⟩ := hFund 1 (by norm_num)
  obtain ⟨hi₀,ho₀⟩ := hFund 0 (by norm_num)
  have hDiff : C.integral (fun u v => F 1 u v-F 0 u v) = C.integral (F 1)-C.integral (F 0) := by
    unfold ConnectedAppends.integral
    rw [← within_integral_sub C.base ho₁ ho₀]
    apply congrArg (withinMoveIntegral (D := D) C.base)
    funext u
    exact within_integral_sub (u.apply C.first).after (hi₁ u) (hi₀ u)
  have hG := actualSingleQuadratic_eq_active clock mass (q := p) hp.1 packet
  rw [← hG 1,← hG 0]
  change |sourcePrefactor D false * C.integral (F 1) - sourcePrefactor D false * C.integral (F 0)| ≤ _
  rw [← mul_sub,abs_mul,← hDiff]
  have hI := mul_le_mul (sourcePrefactor_bound D) hFirst (abs_nonneg _) (by positivity)
  have hAE : H =ᵐ[tapeLaw D 6] fun r => (6*quadC D)*cubeTapeEnvelope D (pairCubePrice D) p p r :=
    (ae_goodTape D htop 6).mono (fun r hr => ite_eq_left hr)
  rw [integral_congr_ae hAE,integral_const_mul] at hI
  refine hI.trans ?_
  have hV (q : Level) := (pairCubePrice_bounds D hN q).1
  have hI' : Integrable (pairCubePrice D) (freeMeasure D) := by
    let _ := freeMeasure_finite_reserve D
    exact bounded_integrable _ (pairCubePrice_measurable D) hV (fun q => (pairCubePrice_bounds D hN q).2)
  have hCost := cubeTapeEnvelope_integral_le D (pairCubePrice D) hV hI' p p 6
  have hM := mul_le_mul_of_nonneg_left hCost
    (show 0 ≤ D.β^4/8*((2048:ℝ)^2*L*(6*quadC D)) by unfold quadC; positivity)
  simp only [L,actualQuadraticCubeConstant,quadC] at hM ⊢
  convert hM using 1 <;> ring

end
end SKSharp.ActualRestoration
