module
public import SKUpper.Assemblies.VI.MixedPrefixScheduledRowsV1
public import SKUpper.Assemblies.III.RouteSingleForkOccupiedCount
import all SKUpper.Assemblies.III.SingleForkRawParityV4

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators
namespace SKUpper.Route
open Marked.NativeSchedule

open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4

def MixedPrefixScheduledRowPriceV1Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ A p : ℝ, 0 < A ∧ 0 ≤ p ∧ ∃ N₀ : ℕ,
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → ∀ hD : SectionFive D K tag,
    ∀ (j : ℕ) (J : Set Level), MeasurableSet J → J ⊆ cdfBand D j ∩ physicalInterior →
    ∀ (a : Level → ℝ), Measurable a → (∀ q, |a q| ≤ 1) →
    let domain : sourceTestDomain D K tag := ⟨hD.1,hD.2.1,hD⟩
    let choices := selectedChoices K tag domain
    let g := selectedGeometry K tag domain
    ∀ L : RowIndex choices singleForkFamily, L.occupied.Nonempty →
      |∫ w, ∫ q, a q * scheduledPrefixRow g L q w ∂(freeMeasure D).restrict J
          ∂reservedRankLawV4 D (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount)| ≤
        A * logSize D.N ^ p / clockMass D.N D.β D.ρ

set_option maxHeartbeats 1000000 in

theorem singleForkMixedPrefixesScheduledPrice_of_nativeRowsV1
    (transport : VarianceMapTransportStatement) (rowPrice : MixedPrefixScheduledRowPriceV1Statement) :
    SingleForkMixedPrefixesScheduledPriceV1Statement := by
  intro β hβ
  obtain ⟨A,p,hA,hp,N₀,rows⟩ := rowPrice β hβ
  let C : ℝ := 1 + (β^4/8) * singleForkOccupiedRowBound * A
  refine ⟨C,p,by dsimp [C]; positivity,hp,N₀,?_⟩
  intro D K tag hTemp hN htag hD j J hJ hBand a ha hb
  let domain : sourceTestDomain D K tag := ⟨hD.1,hD.2.1,hD⟩
  let choices := selectedChoices K tag domain
  let g := selectedGeometry K tag domain
  let R := RowIndex choices singleForkFamily
  let _ : Fintype R := Fintype.ofFinite _
  let cost (L : R) := ∫ w, ∫ q, a q * scheduledPrefixRow g L q w ∂(freeMeasure D).restrict J
    ∂reservedRankLawV4 D (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount)
  let active : Finset R := Finset.univ.filter (fun L => L.occupied.Nonempty)
  have hCount : active.card ≤ singleForkOccupiedRowBound := by
    have hc := singleForkOccupiedRowIndex_card g
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
    exact hc
  have hρ : 0 < D.ρ := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard =>
      have hs := hD.2.2.1
      exact (hs.2.1.trans hs.2.2.1).trans_le hD.2.2.2.1.1
    | middle =>
      have hs := hD.2.2.1
      exact ((hs.2.1.trans hs.2.2.1).trans hs.2.2.2.1).trans_le hD.2.2.2.1.1
  have hL : 0 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2+D.N by linarith [Nat.cast_nonneg (α := ℝ) D.N])]
  have hClock : 0 ≤ logSize D.N ^ p / clockMass D.N D.β D.ρ := by
    unfold clockMass fieldSpeed
    positivity
  have hA₀ : 0 ≤ A * logSize D.N ^ p / clockMass D.N D.β D.ρ := by
    rw [mul_div_assoc]
    exact mul_nonneg hA.le hClock
  have hZero (L : R) (hL : L ∉ active) : cost L = 0 := by
    have he : L.occupied = ∅ := Set.not_nonempty_iff_eq_empty.mp (by simpa [active] using hL)
    unfold cost
    apply integral_eq_zero_of_ae
    filter_upwards [] with w
    apply integral_eq_zero_of_ae
    filter_upwards [] with q
    rw [scheduledPrefixRow]
    split
    · change _ * L.payoff g (singleForkScheduledMixedReadout choices g .bothPrefixes) _ = 0
      simp only [Marked.NativeSchedule.RowIndex.payoff]
      change a q * L.occupied.indicator _ _ = 0
      simp [he]
    · simp
  have hSum : |∑ L : R, cost L| ≤ (singleForkOccupiedRowBound : ℝ) *
      (A * logSize D.N ^ p / clockMass D.N D.β D.ρ) := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun L _ ha => hZero L ha)]
    calc
      _ ≤ ∑ L ∈ active, |cost L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ active, A * logSize D.N ^ p / clockMass D.N D.β D.ρ :=
        Finset.sum_le_sum fun L hL =>
          rows D K tag hTemp hN htag hD j J hJ hBand a ha hb L (by simpa [active] using hL)
      _ = (active.card : ℝ) * (A * logSize D.N ^ p / clockMass D.N D.β D.ρ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) hA₀
  rw [scheduledPrefixIntegral_eq_sum_rows K tag hD transport htag J hJ
    (fun q hq => (hBand hq).2) a ha hb]
  change sourcePrefactor D false * (∑ L : R, cost L) ≤ _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul (sourcePrefactor_bound D) hSum (abs_nonneg _)
    (show 0 ≤ D.β^4/8 by positivity)
  rw [← hTemp] at h
  refine h.trans ?_
  have hExtra : A * logSize D.N ^ p / clockMass D.N β D.ρ =
      A * logSize D.N ^ p / clockMass D.N D.β D.ρ := by rw [hTemp]
  change β^4/8 * (singleForkOccupiedRowBound * (A * logSize D.N ^ p /
    clockMass D.N β D.ρ)) ≤ C * logSize D.N ^ p / clockMass D.N D.β D.ρ
  rw [hExtra]
  unfold C
  rw [add_mul, add_div, one_mul]
  convert le_add_of_nonneg_left hClock using 1
  ring

end SKUpper.Route
