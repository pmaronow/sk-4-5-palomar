module
public import SKUpper.Assemblies.III.TaylorFourthNativeCellsV2
public import SKUpper.Assemblies.III.TaylorEndpointRankChartsV2
public import SKUpper.Statements.III.ActiveRowCornersParts
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.RawPositiveComparisonV2
import all SKUpper.Route.Marked.QuadraticRestorationPacketBound
import SKUpper.Route.RestorationNativeConsumer
import SKUpper.Assemblies.III.TaylorOverlapTransport
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import all SKUpper.Assemblies.III.TaylorMomentEstimates
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped BigOperators
namespace SKUpper.Route.MarkedHeat.QuadraticRestoration

open SKUpper.Marked.NativeSchedule (AllGeometry history_arity_pos)
open SKUpper.Route.RestorationNative (singleForkSections protectedSections singleQuadratic_eq_active)
open private connectedQuadratic_second_bound quadraticPacketConstant from
  SKUpper.Route.Marked.QuadraticRestorationPacketBound
open private chargedHistory_original fourthCharge fourthCharge_pos fourthCharge_cell AllowedLevel ChargedHistory
  jetConstant jetConstant_pos taylorProtectedRate_nonneg_here
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
open private sourceTestDomain_time_pos from SKUpper.Assemblies.III.TaylorMomentEstimates

private theorem singleBaseCharged {D : Trial} {p q : Level} {H : HistoryTree 2}
    (hp : prescribedOriginal D p) (hH : IsSingleForkOriginal p H.original) :
    ChargedHistory D (fourthCharge D p + fourthCharge D q) H := by
  rcases hH with ⟨_, hH⟩
  apply chargedHistory_original
  · intro n
    rw [hH]
    obtain _ | _ | n := n
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hp.2, (fun e => hp.1.2.ne (congrArg Subtype.val e)), le_add_of_nonneg_right (fourthCharge_pos D q).le⟩)
    · exact Or.inl rfl
  · intro i j hij
    rw [hH]
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hp.1

private theorem protectedBaseCharged {D : Trial} {p q : Level} {H : HistoryTree 4}
    (hpq : orderedOriginals D p q) (hH : IsProtectedOriginal p q H.original) :
    ChargedHistory D (fourthCharge D p + fourthCharge D q) H := by
  rcases hH with ⟨_, hH⟩
  have hp : AllowedLevel D (fourthCharge D p + fourthCharge D q) p :=
    ⟨hpq.1.2, (fun e => hpq.1.1.2.ne (congrArg Subtype.val e)), le_add_of_nonneg_right (fourthCharge_pos D q).le⟩
  have hq : AllowedLevel D (fourthCharge D p + fourthCharge D q) q :=
    ⟨hpq.2.1.2, (fun e => hpq.2.1.1.2.ne (congrArg Subtype.val e)), le_add_of_nonneg_left (fourthCharge_pos D p).le⟩
  apply chargedHistory_original
  · intro n
    rw [hH]
    obtain _ | _ | _ | n := n
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hp)
    · exact Or.inr (Or.inr hq)
    · exact Or.inl rfl
  · intro i j hij
    rw [hH]
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hpq.1.1 | exact hpq.2.1.1

set_option maxHeartbeats 1000000 in

theorem quadraticRestorationNativeCells
    (attachments : SKUpper.CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : SKUpper.CompensatedSourceRepeatedSourceJetStatement)
    (_restore : SKUpper.ActiveRowCornersRestoreCoefficientsStatement)
    (raw : SKUpper.RawPositiveComparisonV2Statement) (normal : SKUpper.RawNormalizationStatement) :
    SKUpper.TaylorFourthQuadraticRestorationNativeCellsV2Statement := by
  intro β hβ
  choose c hc transport using fun i : Fin 16 =>
    sourcePositive_restMoment 4 (by decide) raw β hβ (i.val + 1) (Nat.succ_pos _)
  let C := ∑ i, c i
  have hC : 0 < C := Finset.sum_pos (fun i _ => hc i) (Finset.univ_nonempty (α := Fin 16))
  let G := quadraticPacketConstant β C
  have hG : 0 < G := by dsimp [G, quadraticPacketConstant]; positivity [jetConstant_pos β]
  refine ⟨2 * G, by positivity, 1, ?_⟩
  intro D K trial hD dom tag p q originals t ht
  let R := taylorProtectedRate D tag
  let W := fourthCharge D p + fourthCharge D q
  have hR : 0 ≤ R := taylorProtectedRate_nonneg_here D tag
  have hW : 0 ≤ W := add_nonneg (fourthCharge_pos D p).le (fourthCharge_pos D q).le
  obtain ⟨A, hA⟩ := attachments.2 D K trial dom
  let g : AllGeometry A := fun k H => (hA k H (history_arity_pos H)).1
  have hm (k : ℕ) (hk : 0 < k) (hSize : k ≤ 16) (H : HistoryTree k) (a b : Fin k)
      (hne : a ≠ b) (hs : pairMeet H.original (a,b) ∈ freeSupport D)
      (hTop : pairMeet H.original (a,b) ≠ 1) :
      originalTestValue D (sourceFace 0 t) H.original
        (fun σ => |sourceDefect D (pairMeet H.original (a,b)) (σ a) (σ b)| ^ 4) ≤
      C * fourthCharge D (pairMeet H.original (a,b)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let i : Fin 16 := ⟨m, by omega⟩
    refine (transport i D K trial hD dom H (sourceFace 0 t) 0 a b hne hs hTop).trans ?_
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => (hc j).le)
      (Finset.mem_univ i)) (fourthCharge_pos D _).le
  have estimate : |taylorFourthKernelV2 D tag p q t 2| ≤
      G * R * (W + ∫ z, fourthCharge D z ∂freeMeasure D) := by
    change |iteratedDerivWithin 2 (activeQuadratic D tag p q) (Icc 0 1) t| ≤ _
    cases tag with
    | oneOriginal =>
      have hp : prescribedOriginal D p := originals
      let T : SKUpper.Marked.NativeSchedule.SingleForkExterior := ⟨p,hp.1⟩
      let P := SKUpper.Route.singleForkScheduledChoice A g T
      have e : activeQuadratic D .oneOriginal p q = SKUpper.Route.oneOriginalSelectedQuadratic P.val :=
        funext fun x => (singleQuadratic_eq_active dom hp.1 P x).symm
      rw [e]
      exact connectedQuadratic_second_bound jets normal dom A hA β hD hC.le hR hW P.val
        (by decide) (singleBaseCharged hp P.property.1) 0 1 false (fun _ => none)
        (fun _ => le_rfl) (singleForkSections dom g T) t ht hm
    | protectedPair =>
      have hpq : orderedOriginals D p q := originals
      let P := SKUpper.Route.scheduledProtectedEndpointPacket g hpq
      have e : activeQuadratic D .protectedPair p q = protectedPacketRestQuadraticV5 D q P.val :=
        funext fun x => (SKUpper.Route.RestEndpoint.restQuadratic_eq_active dom.2.2 hpq P x).symm
      rw [e]
      exact connectedQuadratic_second_bound jets normal dom A hA β hD hC.le hR hW P.val
        (by decide) (protectedBaseCharged hpq P.property.1) 0 1 true
        (fun X => some fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
        (fun X σ => rawProtectedTest_abs_le D q false _ _) (protectedSections dom g hpq) t ht hm
  obtain ⟨cell, e⟩ := fourthCharge_cell (sourceTestDomain_time_pos dom)
    (by positivity : 0 ≤ G * R) estimate
  let out : TaylorFourthNativeCellV2 D p q (2 * G * R) :=
    ⟨cell.rankCount, cell.occurrence, cell.meet, cell.provenance, cell.payoff,
      cell.measurablePayoff, by simpa only [mul_assoc] using cell.fixedHistoryBound⟩
  exact ⟨fun _ => out, by rw [Fin.sum_univ_one]; exact e⟩

end SKUpper.Route.MarkedHeat.QuadraticRestoration
