module
public import SKUpper.Route.Marked.CubicRestorationQuadraticValue
public import SKUpper.Route.Marked.CubicRestorationMomentAdapter
import all SKUpper.Route.Marked.CubicRestorationMomentAdapter
import all SKUpper.Route.Marked.CubicRestorationDecorated
import all SKUpper.Route.Marked.CubicRestorationProductBudget
import all SKUpper.Route.Marked.CubicRestorationUniformBudget
import all SKUpper.Route.Marked.QuadraticRestorationPayoff
import all SKUpper.Route.Marked.QuadraticRestorationRankBudget
import all SKUpper.Route.Marked.QuadraticRestorationPacketBound
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import SKUpper.Assemblies.III.TaylorOverlapTransport
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.CubicRestoration
open SKUpper.Route.RestorationNative (Protection)
open SKUpper.Route.RestorationSlope (restFactor protectedFactor combinedFactor)
open SKUpper.Marked (normalizedRowLawsV3 trialVarianceTransportV4)
open private DecoratedSplitTest DecoratedSplitTest.split baseSplitDecorated
  from SKUpper.Route.Marked.CubicRestorationDecorated
open private splitPairs splitCoefficient from SKUpper.Route.Marked.CubicRestorationProductBudget
open private restoredSplitJet_fourth_bound from SKUpper.Route.Marked.CubicRestorationUniformBudget
open private fourthRestMoment_decorated from SKUpper.Route.Marked.CubicRestorationMomentAdapter
open private QuadraticRestoration.pairedRestFactor from SKUpper.Route.Marked.QuadraticRestorationPayoff
open private QuadraticRestoration.withinMoveIntegral_charged_bound from SKUpper.Route.Marked.QuadraticRestorationRankBudget
open private QuadraticRestoration.sourcePrefactor_abs_le QuadraticRestoration.quadraticPacketConstant
  from SKUpper.Route.Marked.QuadraticRestorationPacketBound
open private ChargedHistory totalPairs totalCoefficient rankCharge rankCharge_nonneg fourthCharge
  no_terminal_atom integrated_rankCharge jetConstant jetConstant_pos
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sourceTestDomain_time_pos from SKUpper.Assemblies.III.TaylorMomentEstimates

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem quadraticFactorRestoration_charged
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (β : ℝ) (hβ : D.β = β)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {C W R : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hMoment : FourthRestMomentBound D t C)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (hSize : X.arity ≤ 8)
    (hFirst : X.first.1 ≠ X.first.2) (hSecond : X.second.1 ≠ X.second.2)
    (hCharged : ChargedHistory D W X.history) (protect : Protection k)
    (hWidth : match protect with | none => 1 ≤ R | some _ => endpointWidth D.N ≤ R) :
    |quadraticFactorRestoration D A protect t X| ≤
      4 * (jetConstant β ^ 2 * C) * R * (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
  let E := jetConstant β ^ 2 * C
  let U := ∫ w, rankCharge D w ∂freeRanks D.s
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have hd (xs : List (DecoratedSplitTest D))
      (hI : ∀ Y ∈ xs, ChargedHistory D W Y.rest.raw.history)
      (hS : ∀ Y ∈ xs, Y.rest.raw.arity + 4 ≤ 16) (hL : xs.length ≤ 14)
      (hp : splitPairs xs = 2) :
      |restoredSplitJet A t [1] (xs.map DecoratedSplitTest.split)| ≤ E * splitCoefficient xs * (W + U) :=
    restoredSplitJet_fourth_bound jets normal dom A hA β hβ ht hC (fourthRestMoment_decorated hMoment)
      [1] xs W hW hI (by simpa only [List.length_cons,List.length_nil,zero_add] using hS)
      (by change xs.length + 2 ≤ 16; omega) (by change splitPairs xs + 2 = 4; omega)
  let P : DecoratedSplitTest D := ⟨QuadraticRestoration.pairedRestFactor (D := D) X hFirst hSecond
      (fun _ => 1) 1 zero_le_one (by simp), fun _ => 1, by simp⟩
  have hP : P.split = restFactor X := by
    simp [P, DecoratedSplitTest.split, QuadraticRestoration.pairedRestFactor, restFactor]
  have hp : |restoredSplitJet A t [1] [restFactor X]| ≤ E * (W + U) := by
    have h := hd [P] (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; exact hCharged)
      (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; change X.arity + 4 ≤ 16; omega)
      (by change 1 ≤ 14; decide) rfl
    simpa only [splitCoefficient, totalCoefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      show P.rest.coefficient = 1 from rfl, mul_one, hP] using h
  cases protect with
  | none =>
    change |restoredSplitJet A t [1] [restFactor X]| ≤ _
    have hR₁ : 1 ≤ R := hWidth
    exact hp.trans (mul_le_mul_of_nonneg_right (by nlinarith) (add_nonneg hW hU))
  | some protect =>
    rcases protect with ⟨q,i,j⟩
    let B := 2 * R
    let F := (protectedFactor (D := D) X q i j).restTest
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hF (σ) : |F σ| ≤ B := (rawProtectedTest_abs_le D q false _ _).trans
      (mul_le_mul_of_nonneg_left hWidth (by norm_num))
    let FP : DecoratedSplitTest D := ⟨QuadraticRestoration.pairedRestFactor X hFirst hSecond F B hB hF,
      fun _ => 1, by simp⟩
    let F₀ := baseSplitDecorated (protectedFactor (D := D) X q i j) (Nat.zero_lt_of_lt X.first.1.isLt)
      B hB hF (by simp [protectedFactor])
    have hFP : FP.split = combinedFactor X q i j := rfl
    have hF₀ : F₀.split = protectedFactor X q i j := rfl
    have h₁ : |restoredSplitJet A t [1] [combinedFactor X q i j]| ≤ E * B * (W + U) := by
      have h := hd [FP] (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; exact hCharged)
        (by intro Y hy; rcases List.mem_singleton.mp hy with rfl; change X.arity + 4 ≤ 16; omega)
        (by change 1 ≤ 14; decide) rfl
      simpa only [splitCoefficient, totalCoefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        show FP.rest.coefficient = B from rfl, mul_one, hFP] using h
    have h₂ : |restoredSplitJet A t [1] [protectedFactor X q i j,restFactor X]| ≤ E * B * (W + U) := by
      have h := hd [F₀,P]
        (by intro Y hy; simp only [List.mem_cons,List.not_mem_nil,or_false] at hy;
            rcases hy with rfl | rfl <;> exact hCharged)
        (by intro Y hy; simp only [List.mem_cons,List.not_mem_nil,or_false] at hy;
            rcases hy with rfl | rfl <;> (change X.arity + 4 ≤ 16; omega))
        (by change 2 ≤ 14; decide) rfl
      simpa only [splitCoefficient, totalCoefficient, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        show F₀.rest.coefficient = B from rfl, show P.rest.coefficient = 1 from rfl, mul_one, hF₀, hP] using h
    change |restoredSplitJet A t [1] [combinedFactor X q i j] -
      restoredSplitJet A t [1] [protectedFactor X q i j,restFactor X]| ≤ _
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by dsimp [B,E,U]; ring))

private theorem quadraticRestorationIntegral_bound
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (β : ℝ) (hβ : D.β = β)
    {C R W : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hW : 0 ≤ W)
    {k : ℕ} (packet : ConnectedAppends D k) (hK : k ≤ 4) (hBase : ChargedHistory D W packet.base)
    (left right : Fin k) (protect : Protection k) (hasProtected : Bool)
    (hWidth : match protect with | none => 1 ≤ R | some _ => endpointWidth D.N ≤ R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hMoment : FourthRestMomentBound D t C) :
    |sourcePrefactor D hasProtected * packet.integral (fun u v =>
      quadraticTermRestoration D A left right protect t (packet.summand u v))| ≤
      QuadraticRestoration.quadraticPacketConstant β C * R * (W + ∫ z, restorationCharge D z ∂freeMeasure D) := by
  have hρ := sourceTestDomain_time_pos dom
  have hTop := no_terminal_atom dom
  let U := ∫ w, rankCharge D w ∂freeRanks D.s
  let Γ := 6 * (4 * (jetConstant β ^ 2 * C)) * R
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity [jetConstant_pos β]
  have hSize (u : packet.FirstChoice) (v : packet.SecondChoice u) : (packet.summand u v).arity ≤ 8 := by
    have ha := (Marked.addressedAppend_arity_bounds (u.apply packet.first)).2
    have hb := (Marked.addressedAppend_arity_bounds (v.apply (packet.second u))).2
    change (v.apply (packet.second u)).arity ≤ 8
    omega
  have hPaid : |packet.integral (fun u v => quadraticTermRestoration D A left right protect t
      (packet.summand u v))| ≤ 10000 * (10000 * Γ) * (W + U) := by
    unfold ConnectedAppends.integral
    apply QuadraticRestoration.withinMoveIntegral_charged_bound packet.first packet.firstGeometry
      (Nat.zero_lt_of_lt left.isLt) (hK.trans (by decide)) hρ hTop hW (by positivity) hBase
    intro u V hWV hV
    let B := u.apply packet.first
    have hB : B.arity ≤ 16 := by have := (Marked.addressedAppend_arity_bounds B).2; omega
    apply QuadraticRestoration.withinMoveIntegral_charged_bound (packet.second u) (packet.secondGeometry u)
      (Nat.zero_lt_of_lt B.first.isLt) hB hρ hTop (hW.trans hWV) hΓ hV
    intro v Y hVY hY
    let S := v.apply (packet.second u)
    let X := packet.summand u v
    have hd : X.first.1 ≠ X.first.2 := fun he => B.distinct (S.keep.spin_injective he)
    have he : X.second.1 ≠ X.second.2 := S.distinct
    have est := quadraticFactorRestoration_charged jets normal dom A hA β hβ ht hC
      (hW.trans (hWV.trans hVY)) hR hMoment X (hSize u v) hd he hY protect hWidth
    have hScalar := activeScalarCumulant_abs_le_sixV3 normalizedRowLawsV3.1 trialVarianceTransportV4 dom X left right
    change |scalarSourceCumulant D X left right * quadraticFactorRestoration D A protect t X| ≤ Γ * (Y + U)
    rw [abs_mul]
    exact (mul_le_mul hScalar est (abs_nonneg _) (by norm_num)).trans_eq (by dsimp [Γ, U]; ring)
  rw [abs_mul]
  have h := mul_le_mul (QuadraticRestoration.sourcePrefactor_abs_le D hasProtected β hβ) hPaid (abs_nonneg _) (by positivity)
  refine h.trans_eq ?_
  dsimp only [U, Γ, QuadraticRestoration.quadraticPacketConstant]
  rw [integrated_rankCharge D hρ]
  rw [show restorationCharge D = fourthCharge D from rfl]
  ring

end SKUpper.Route.MarkedHeat.CubicRestoration
