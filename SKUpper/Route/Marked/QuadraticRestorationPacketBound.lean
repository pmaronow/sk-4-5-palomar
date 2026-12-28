module
public import SKUpper.Route.Marked.QuadraticRestorationEnvelope
import all SKUpper.Route.Marked.QuadraticRestorationPayoff
import all SKUpper.Route.Marked.QuadraticRestorationRankBudget
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import SKUpper.MarkedAdapters.RowLawsV3
import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
import SKUpper.Assemblies.III.ActiveRowQuadraticSlopeV3
import Batteries.Tactic.OpenPrivate

public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open SKUpper.Marked (normalizedRowLawsV3 trialVarianceTransportV4)
namespace SKUpper.Route.MarkedHeat.QuadraticRestoration

open private quadraticRestJet_charged from SKUpper.Route.Marked.QuadraticRestorationPayoff
open private withinMoveIntegral_charged_bound from SKUpper.Route.Marked.QuadraticRestorationRankBudget
open private ChargedHistory fourthCharge rankCharge rankCharge_nonneg jetConstant jetConstant_pos
  no_terminal_atom integrated_rankCharge incidentHalf_bound
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sourceTestDomain_time_pos from SKUpper.Assemblies.III.TaylorMomentEstimates

private theorem sourcePrefactor_abs_le (D : Trial) (paired : Bool) (β : ℝ) (hβ : D.β = β) :
    |sourcePrefactor D paired| ≤ (β^2 + 1)^2 := by
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hn : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have hθ : |if paired then ((D.N : ℝ)-1)/D.N else 1| ≤ 1 := by
    cases paired
    · simp
    · change |((D.N : ℝ) - 1) / (D.N : ℝ)| ≤ 1
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hn) hN.le)]
      exact (div_le_one hN).2 (by linarith)
  unfold sourcePrefactor
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  refine (mul_le_of_le_one_right (by positivity) hθ).trans ?_
  have h := incidentHalf_bound D β hβ
  have hq := (sq_le_sq).2 (h.trans_eq (abs_of_nonneg (by positivity : 0 ≤ β^2+1)).symm)
  nlinarith [sq_nonneg (incidentVariance D)]

private def quadraticPacketConstant (β C : ℝ) : ℝ :=
  (β^2+1)^2 * (10000 : ℝ)^2 * (6 * (4 * (jetConstant β ^ 2 * C)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem connectedQuadratic_second_bound
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (β : ℝ) (hβ : D.β = β) {C R W : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hW : 0 ≤ W)
    {k : ℕ} (packet : ConnectedAppends D k) (hK : k ≤ 4) (hBase : ChargedHistory D W packet.base)
    (left right : Fin k) (hasProtected : Bool)
    (test : (X : ConnectedSummand packet.base) → Option (SourceTest D X.arity))
    (hTest : ∀ X, match test X with | none => 1 ≤ R | some F => ∀ σ, |F σ| ≤ 2 * R)
    (sections : ActiveConnectedSectionsV3 packet (fun t u v =>
      let X := packet.summand u v
      scalarSourceCumulant D X left right * activeQuadraticRestMomentV3 X (test X) t))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hMoment : ∀ (k : ℕ), 0 < k → k ≤ 16 → ∀ (H : HistoryTree k) (a b : Fin k),
      a ≠ b → pairMeet H.original (a,b) ∈ freeSupport D → pairMeet H.original (a,b) ≠ 1 →
      originalTestValue D (sourceFace 0 t) H.original
        (fun σ => |sourceDefect D (pairMeet H.original (a,b)) (σ a) (σ b)| ^ 4) ≤
      C * fourthCharge D (pairMeet H.original (a,b))) :
    |iteratedDerivWithin 2 (fun t => connectedQuadraticWith D hasProtected packet left right
      (fun X => quadraticRestValue X (test X) t)) (Icc 0 1) t| ≤
      quadraticPacketConstant β C * R * (W + ∫ z, fourthCharge D z ∂freeMeasure D) := by
  let Pay := connectedRestJet packet left right test A
  let J (n : ℕ) := Marked.sourceJetEnvelope D n 16 (4 * (1 + 2 * R))
  let M := 12 * (J 1 + J 2)
  have hρ := sourceTestDomain_time_pos dom
  have hTop := no_terminal_atom dom
  have hJ (n : ℕ) : 0 ≤ J n := Marked.sourceJetEnvelope_nonneg _ _ _ (by positivity)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (add_nonneg (hJ 1) (hJ 2))
  have hSize (u : packet.FirstChoice) (v : packet.SecondChoice u) : (packet.summand u v).arity ≤ 8 := by
    have ha := (Marked.addressedAppend_arity_bounds (u.apply packet.first)).2
    have hb := (Marked.addressedAppend_arity_bounds (v.apply (packet.second u))).2
    change (v.apply (packet.second u)).arity ≤ 8
    omega
  have hScalar (X : ConnectedSummand packet.base) : |scalarSourceCumulant D X left right| ≤ 6 :=
    activeScalarCumulant_abs_le_sixV3 normalizedRowLawsV3.1 trialVarianceTransportV4 dom X left right
  have hInitial : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, Pay [] t u v =
      let X := packet.summand u v
      scalarSourceCumulant D X left right * activeQuadraticRestMomentV3 X (test X) t := by
    intro r hr u v
    simp only [Pay, connectedRestJet]
    congr 1
    generalize test (packet.summand u v) = P
    cases P <;> simp [quadraticRestJet, activeQuadraticRestMomentV3, activeRowRawJet,
      sourceJet, RawTreeTest.value, restCovarianceAt]
  have hDeriv := connectedQuadratic_second_of_sections jets dom hA packet hasProtected left right test hM
    (by
      intro r hr u
      have he : Pay [] r u = _ := funext fun v => hInitial r hr u v
      change RankedSourceIntegrable D (u.apply packet.first).after.skeleton (withinRows (Pay [] r u))
      rw [he]
      exact (sections r hr).1 u)
    (by
      intro r hr
      have he : (fun u => withinMoveIntegral (D := D) (u.apply packet.first).after (Pay [] r u)) = _ :=
        funext fun u => congrArg (withinMoveIntegral (D := D) (u.apply packet.first).after)
          (funext fun v => hInitial r hr u v)
      change RankedSourceIntegrable D packet.base.skeleton (withinRows (fun u => _))
      rw [he]
      exact (sections r hr).2)
    (by
      intro r hr u v moves hmoves
      let X := packet.summand u v
      have he (F : SourceTest D X.arity) (hF : test X = some F) (σ) : |F σ| ≤ 1 + 2 * R := by
        have h := hTest X
        rw [hF] at h
        exact (h σ).trans (by linarith)
      have h := quadraticRestJet_envelope normal dom A X (hSize u v) (test X) (by linarith) he moves r
      change |scalarSourceCumulant D X left right * quadraticRestJet A X (test X) moves r| ≤ M
      rw [abs_mul]
      refine (mul_le_mul (hScalar X) h (abs_nonneg _) (by norm_num)).trans ?_
      change 6 * (2 * J moves.length) ≤ M
      rcases hmoves with rfl | rfl
      · change 6 * (2 * J 1) ≤ 12 * (J 1 + J 2)
        linarith [hJ 2]
      · change 6 * (2 * J 2) ≤ 12 * (J 1 + J 2)
        linarith [hJ 1]) ht
  rw [hDeriv, abs_mul]
  let U := ∫ w, rankCharge D w ∂freeRanks D.s
  let Γ := 6 * (4 * (jetConstant β ^ 2 * C)) * R
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity [jetConstant_pos β]
  have hPaid : |packet.integral (Pay [1,1] t)| ≤ 10000 * (10000 * Γ) * (W + U) := by
    unfold ConnectedAppends.integral
    apply withinMoveIntegral_charged_bound packet.first packet.firstGeometry
      (Nat.zero_lt_of_lt left.isLt) (hK.trans (by decide)) hρ hTop hW (by positivity) hBase
    intro u V hWV hV
    let B := u.apply packet.first
    have hB : B.arity ≤ 16 := by have := (Marked.addressedAppend_arity_bounds B).2; omega
    apply withinMoveIntegral_charged_bound (packet.second u) (packet.secondGeometry u)
      (Nat.zero_lt_of_lt B.first.isLt) hB hρ hTop (hW.trans hWV) hΓ hV
    intro v Y hVY hY
    let S := v.apply (packet.second u)
    let X := packet.summand u v
    have hd : X.first.1 ≠ X.first.2 := fun he => B.distinct (S.keep.spin_injective he)
    have he : X.second.1 ≠ X.second.2 := S.distinct
    have est := quadraticRestJet_charged normal dom A hA β hβ t hC (hW.trans (hWV.trans hVY))
      hR hMoment X (hSize u v) hd he hY (test X) (by
        cases hP : test X <;> simpa only [hP] using hTest X)
    change |scalarSourceCumulant D X left right * quadraticRestJet A X (test X) [1,1] t| ≤ Γ * (Y + U)
    rw [abs_mul]
    exact (mul_le_mul (hScalar X) est (abs_nonneg _) (by norm_num)).trans_eq (by dsimp [Γ, U]; ring)
  have h := mul_le_mul (sourcePrefactor_abs_le D hasProtected β hβ) hPaid (abs_nonneg _) (by positivity)
  refine h.trans_eq ?_
  dsimp only [U, Γ, quadraticPacketConstant]
  rw [integrated_rankCharge D hρ]
  ring

end SKUpper.Route.MarkedHeat.QuadraticRestoration
