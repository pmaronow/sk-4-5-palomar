module
public import SKUpper.Route.Marked.FiniteContactMeasures
public import QuantitativeFollowup.ParisiFreeQuantileSupport
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.MarkedAdapters.FiniteAddressRankTransportV5
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore
open QuantitativeFollowup MeasureTheory Set
open private parisiCDF_map_order from SKUpper.W.K_III_1_9_12556cecc4cc.Main
open private sourceMesh_round_le_retained sourceMesh_fixes_vertex from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private freeMeasure_round from SKUpper.MarkedAdapters.FiniteAddressRankTransportV5

namespace SKUpper.Route.MarkedHeat

private theorem grid_idempotent (n : ℕ) (q : Level) :
    Paper.parisiGridRound n (Paper.parisiGridRound n q) = Paper.parisiGridRound n q := by
  let i := Paper.parisiGridIndex n q
  change Paper.parisiGridPoint n (Paper.parisiGridIndex n (Paper.parisiGridPoint n i)) = Paper.parisiGridPoint n i
  congr 1
  apply Fin.ext
  change ⌈((n+1 : ℕ) : ℝ) * ((i : ℝ)/(n+1 : ℕ))⌉₊ = (i : ℕ)
  have h : ((n+1 : ℕ) : ℝ) * ((i : ℝ)/(n+1 : ℕ)) = (i : ℝ) := by
    field_simp
  rw [h,Nat.ceil_natCast]

private theorem upperRound_idempotent (ms : List Level) (n : ℕ) (q : Level) :
    upperRound ms n (upperRound ms n q) = upperRound ms n q := by
  induction ms with
  | nil => exact grid_idempotent n q
  | cons a ms ih =>
    have hup := ((upperRound_spec ms n).2.1 q).1
    have fix : upperRound (a::ms) n a = a := (upperRound_spec _ n).2.2.1 a (by simp)
    by_cases h : q ≤ a
    · rw [show upperRound (a::ms) n q = min a (upperRound ms n q) by simp [upperRound,h]]
      rcases le_total a (upperRound ms n q) with hl | hl
      · simpa only [min_eq_left hl] using fix
      · simp only [min_eq_right hl,upperRound,ite_eq_left hl,ih]
    · have h' : ¬ upperRound ms n q ≤ a := fun t => h (hup.trans t)
      simp only [upperRound,ite_eq_right h,ite_eq_right h',ih]

public theorem retainedRound_idempotent {k : ℕ} (H : HistoryTree k) (j : ℕ) (q : Level) :
    (sourceMesh H.original).round j ((sourceMesh H.original).round j q) =
      (sourceMesh H.original).round j q :=
  upperRound_idempotent _ j q

private theorem cdf_fixed (D : Trial) {k : ℕ} (H : HistoryTree k) (j : ℕ) (q : Level)
    (fixed : (sourceMesh H.original).round j q = q) :
    cdf (roundedTrialV5 D (sourceMesh H.original) j) q = cdf D q := by
  have h := sourceMesh_round_le_retained H.original j fixed
  obtain ⟨lo,hi⟩ := parisiCDF_map_order (sourceMesh H.original) j D.profile.val q q q
    (fun r hr => (h r).mpr hr) (fun r hr => (h r).mp hr)
  exact le_antisymm hi lo

private theorem freeQuantile_le (D : Trial) (w : ℝ) (hw : w ∈ Ioc 0 (1-D.s)) (q : Level) :
    freeQuantile D w ≤ q ↔ D.s+w ≤ cdf D q := by
  have h : D.s+w ∈ Icc (0:ℝ) 1 := ⟨by linarith [D.floorRange.1,hw.1],by linarith [hw.2]⟩
  change parisiQuantile D.profile.val (D.s+w) ≤ (q : ℝ) ↔ D.s+w ≤ Paper.parisiCDF D.profile.val q
  rw [parisiQuantile_le_iff D.profile.val (D.s+w) q q.property,quantileLevel_eq h]

public theorem freeQuantile_retained_original {k : ℕ} (D : Trial) (H : HistoryTree k)
    (j : ℕ) (w : ℝ) (hw : w ∈ Ioc 0 (1-D.s)) :
    freeQuantile (roundedTrialV5 D (sourceMesh H.original) j) w =
      (sourceMesh H.original).round j (freeQuantile D w) := by
  let M := sourceMesh H.original
  let D' := roundedTrialV5 D M j
  let q := freeQuantile D w
  let b := freeQuantile D' w
  have hs : D'.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hmem : b ∈ (freeMeasure D').support :=
    parisiFreeQuantile_mem_support D'.profile.val D'.s hs hw
  have hmap : (freeMeasure D).map (M.round j) = freeMeasure D' := freeMeasure_round D M j
  have hmem' : b ∈ range (M.round j) := by
    rw [← hmap] at hmem
    exact ((freeMeasure D).map (M.round j)).support_subset_of_isClosed (M.finite j).isClosed
      (ae_map_mem_range (M.finite j).measurableSet (M.measurable j).aemeasurable) hmem
  have hfix : M.round j b = b := by
    obtain ⟨z,hz⟩ := hmem'; rw [← hz]; exact retainedRound_idempotent H j z
  have hQ : q ≤ M.round j q := ((upperRound_spec _ j).2.1 q).1
  apply le_antisymm
  · apply (freeQuantile_le D' w hw _).mpr
    rw [cdf_fixed D H j _ (retainedRound_idempotent H j q)]
    exact ((freeQuantile_le D w hw q).mp le_rfl).trans (Paper.parisiCDF_monotone _ hQ)
  · show M.round j q ≤ b
    rw [← hfix]
    apply M.monotone j
    apply (freeQuantile_le D w hw b).mpr
    rw [← cdf_fixed D H j b hfix]
    exact (freeQuantile_le D' w hw b).mp le_rfl

public theorem retained_legalChoice_iff {k : ℕ} (D : Trial) (H : HistoryTree k) (j : ℕ)
    (b : AddressChoice H.vertices) :
    legalChoice (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton b ↔
      legalChoice D H.skeleton b := by
  cases b with
  | inl i => rfl
  | inr z =>
    rcases z with ⟨i,w⟩
    change (w ∈ Ioo 0 (1-D.s) ∧ _) ↔ (w ∈ Ioo 0 (1-D.s) ∧ _)
    by_cases hw : w ∈ Ioo 0 (1-D.s)
    · simp only [hw,true_and]
      rw [freeQuantile_retained_original D H j w ⟨hw.1,hw.2.le⟩,sourceMesh_legalAddress_iff]
    · simp [hw]

public theorem retained_addressRankMeasure_eq {k : ℕ} (D : Trial) (H : HistoryTree k) (j : ℕ) :
    addressRankMeasure (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton =
      addressRankMeasure D H.skeleton := by
  let M := sourceMesh H.original
  let D' := roundedTrialV5 D M j
  let T := H.skeleton
  have hr : ∀ᵐ w ∂freeRanks D.s, w ∈ Ioo 0 (1-D.s) := ae_restrict_mem measurableSet_Ioo
  unfold addressRankMeasure
  apply Finset.sum_congr rfl
  intro i _
  have hc : cdf D' (T.level i) = cdf D (T.level i) := sourceMesh_cdf_eq_at_vertex D H i j
  have ha : (freeRanks D.s).restrict {w | legalAddress T (i,freeQuantile D' w)} =
      (freeRanks D.s).restrict {w | legalAddress T (i,freeQuantile D w)} := by
    apply Measure.restrict_congr_set
    filter_upwards [hr] with w hw
    apply propext
    rw [freeQuantile_retained_original D H j w ⟨hw.1,hw.2.le⟩,sourceMesh_legalAddress_iff]
  change _ • _ + ((freeRanks D.s).restrict {w | legalAddress T (i,freeQuantile D' w)}).map _ =
    _ • _ + ((freeRanks D.s).restrict {w | legalAddress T (i,freeQuantile D w)}).map _
  rw [ha,hc]

end SKUpper.Route.MarkedHeat
