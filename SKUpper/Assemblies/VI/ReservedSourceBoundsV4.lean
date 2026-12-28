module
public import SKUpper.Statements.VI.ReservedExteriorAnalyticV4
public import SKUpper.Marked.ComparisonJetMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Classical
namespace SKUpper

private theorem reservedWithinMoveIntegral_ignore_illegal {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (F : WithinMove H.vertices k → ℝ) :
    withinMoveIntegral (D := D) H F =
      withinMoveIntegral (D := D) H (fun u => if ReservedMoveLegalV4 D H u then F u else 0) := by
  have hlegal := (addressRankMeasureLaw D H.vertices k H.skeleton hk).2.1
  have hrank : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  have oldPair :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else
        if h : i ≠ j then F (.oldPair i j h) else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else
        if h : i ≠ j then
          if ReservedMoveLegalV4 D H (.oldPair i j h) then F (.oldPair i j h) else 0
        else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h, ReservedMoveLegalV4]
  have oldFresh (i : Fin k) :
      (∫ b, F (.oldFresh i b) ∂addressRankMeasure D H.skeleton) =
        ∫ b, (if ReservedMoveLegalV4 D H (.oldFresh i b) then F (.oldFresh i b) else 0)
          ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [hlegal] with b hb
    exact (ite_eq_left hb).symm
  have separate :
      (∫ b, (∫ c, F (.separate b c) ∂addressRankMeasure D H.skeleton)
        ∂addressRankMeasure D H.skeleton) =
        ∫ b, (∫ c, (if ReservedMoveLegalV4 D H (.separate b c) then F (.separate b c) else 0)
          ∂addressRankMeasure D H.skeleton) ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [hlegal] with b hb
    apply integral_congr_ae
    filter_upwards [hlegal] with c hc
    exact (ite_eq_left ⟨hb, hc⟩).symm
  have same :
      (∫ b, cdf D (choiceAddress D H.skeleton b).2 * F (.same b)
        ∂addressRankMeasure D H.skeleton) =
      ∫ b, cdf D (choiceAddress D H.skeleton b).2 *
        (if ReservedMoveLegalV4 D H (.same b) then F (.same b) else 0)
        ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [hlegal] with b hb
    simp [ReservedMoveLegalV4, hb]
  have branch :
      (∫ b, (∫ w in {w | (choiceAddress D H.skeleton b).2 < freeQuantile D w},
        F (.branch b w) ∂freeRanks D.s) ∂addressRankMeasure D H.skeleton) =
      ∫ b, (∫ w in {w | (choiceAddress D H.skeleton b).2 < freeQuantile D w},
        (if ReservedMoveLegalV4 D H (.branch b w) then F (.branch b w) else 0)
        ∂freeRanks D.s) ∂addressRankMeasure D H.skeleton := by
    apply integral_congr_ae
    filter_upwards [hlegal] with b hb
    have hm : MeasurableSet {w : ℝ | (choiceAddress D H.skeleton b).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
      (s := {w | (choiceAddress D H.skeleton b).2 < freeQuantile D w}) hrank,
      ae_restrict_mem (μ := freeRanks D.s) hm] with w hw hlt
    exact (ite_eq_left ⟨hb, hw, hlt⟩).symm
  simp only [withinMoveIntegral, rankedSourceEvaluation, oldPair, oldFresh, separate, same, branch]

theorem reservedWithinMoveIntegral_abs_leV4 {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (F : WithinMove H.vertices k → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, ReservedMoveLegalV4 D H u → |F u| ≤ M) :
    |withinMoveIntegral (D := D) H F| ≤ (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * M := by
  rw [reservedWithinMoveIntegral_ignore_illegal H hk F]
  let G := fun u => if ReservedMoveLegalV4 D H u then F u else 0
  have hG (u : WithinMove H.vertices k) : |G u| ≤ M := by
    by_cases hu : ReservedMoveLegalV4 D H u <;> simp [G, hu, h, hM]
  unfold withinMoveIntegral
  apply Marked.abs_rankedSourceEvaluation_le D H.skeleton hk _ M hM
  · intro i j
    by_cases hij : i ≠ j
    · simpa only [dite_eq_left hij] using hG (.oldPair i j hij)
    · simp [hij, hM]
  · exact fun i b => hG (.oldFresh i b)
  · exact fun b c => hG (.separate b c)
  · exact fun b => hG (.same b)
  · exact fun b w => hG (.branch b w)
  · exact fun _ => by simpa only [abs_zero] using hM

private def reservedWithinMoveIntegralSignV4 {D : Trial} {k : ℕ} (unsigned : Bool) (H : HistoryTree k)
    (F : WithinMove H.vertices k → ℝ) : ℝ :=
  if unsigned then unsignedWithinMoveIntegral (D := D) H F else withinMoveIntegral (D := D) H F

private theorem reservedWithinMoveIntegralSign_abs_leV4 {D : Trial} {k : ℕ} (unsigned : Bool)
    (H : HistoryTree k) (hk : 0 < k) (G : WithinMove H.vertices k → ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hG : ∀ u, ReservedMoveLegalV4 D H u → |G u| ≤ T) :
    |reservedWithinMoveIntegralSignV4 (D := D) unsigned H G| ≤ (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * T := by
  cases unsigned
  · exact reservedWithinMoveIntegral_abs_leV4 H hk G hT hG
  · let f := fun u => match u with
      | WithinMove.oldFresh _ _ => -(G u)
      | _ => G u
    have hf : ∀ u, ReservedMoveLegalV4 D H u → |f u| ≤ T := by
      intro u hu
      cases u <;> simpa only [f, abs_neg] using hG _ hu
    exact reservedWithinMoveIntegral_abs_leV4 H hk f hT hf

set_option maxHeartbeats 600000 in

theorem reservedConnectedIntegral_abs_leV4 {D : Trial} (A : ConnectedAppends D 4)
    (unsigned : Bool) (F : (u : A.FirstChoice) → A.SecondChoice u → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, ReservedMoveLegalV4 D A.base u → ∀ v,
      ReservedMoveLegalV4 D (u.apply A.first).after v → |F u v| ≤ M) :
    let evaluate : {k : ℕ} → (H : HistoryTree k) → (WithinMove H.vertices k → ℝ) → ℝ :=
      fun H f => if unsigned then unsignedWithinMoveIntegral (D := D) H f else withinMoveIntegral (D := D) H f
    |evaluate A.base (fun u => evaluate (u.apply A.first).after (F u))| ≤ 73 * 157 * M := by
  change |reservedWithinMoveIntegralSignV4 (D := D) unsigned A.base (fun u =>
    reservedWithinMoveIntegralSignV4 (D := D) unsigned (u.apply A.first).after (F u))| ≤ 73 * 157 * M
  have inner (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u) :
      |reservedWithinMoveIntegralSignV4 (D := D) unsigned (u.apply A.first).after (F u)| ≤ 157 * M := by
    have arity := Marked.addressedAppend_arity_bounds (u.apply A.first)
    have positive : 0 < (u.apply A.first).arity := by omega
    have upper : ((u.apply A.first).arity : ℝ) ≤ 6 := by exact_mod_cast arity.2
    apply (reservedWithinMoveIntegralSign_abs_leV4 unsigned _ positive _ hM (h u hu)).trans
    apply mul_le_mul_of_nonneg_right _ hM
    nlinarith [Nat.cast_nonneg (α := ℝ) (u.apply A.first).arity]
  have hmain := reservedWithinMoveIntegralSign_abs_leV4 unsigned A.base (by decide) _ (mul_nonneg (by norm_num) hM) inner
  norm_num at hmain ⊢
  convert hmain using 1
  ring

theorem reservedTiedClassFour_zeroV4 (D : Trial) (q : Level) :
    componentClassValue D q q 3 = 0 := by
  have hclass : ∀ O Q a b P, componentClass false O Q a b P ≠ some (3 : Fin 13) := by
    intro O Q a b P
    cases O <;> cases Q <;> cases a <;> cases b <;> cases P <;> simp [componentClass]
  simp [componentClassValue, componentClassValueWith, hclass,
    ConnectedAppends.integral, withinMoveIntegral, rankedSourceEvaluation]

end SKUpper
