module
public import SKUpper.Route.Marked.ThirdNativeTerminalEnvelope
public import SKUpper.Route.Marked.ThirdNativeRankOverlay
import all SKUpper.Assemblies.VI.ReservedSelectedPayingSlotV1
import all SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativeFollowup
open scoped BigOperators Classical ENNReal

namespace SKUpper.Route.MarkedHeat.ThirdNative

open private SKUpper.Route.splitPayingSlot from SKUpper.Assemblies.VI.ReservedSelectedPayingSlotV1
open private taylor_rankMass_le_one from SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

def overlayRankLaw (D : Trial) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => overlayRanks D)

instance overlayRankLaw_finite (D : Trial) (n : ℕ) : IsFiniteMeasure (overlayRankLaw D n) := by
  unfold overlayRankLaw
  infer_instance

theorem overlay_restrict_active (D : Trial) :
    (overlayRanks D).restrict (activeRanks D) = freeRanks D.s := by
  have hn : (0 : ℝ) ∉ activeRanks D := by simp [activeRanks]
  rw [overlayRanks, Measure.restrict_add, restrict_dirac, ite_eq_right hn, add_zero]
  change ((volume : Measure ℝ).restrict (activeRanks D)).restrict (activeRanks D) =
    (volume : Measure ℝ).restrict (activeRanks D)
  have hActive : MeasurableSet (activeRanks D) := measurableSet_Ioo
  rw [Measure.restrict_restrict hActive, inter_self]

theorem overlay_mass_le_two (D : Trial) : overlayRanks D univ ≤ 2 := by
  have hDirac : Measure.dirac (0 : ℝ) univ = 1 := by simp
  rw [overlayRanks, Measure.add_apply, hDirac]
  simpa only [one_add_one_eq_two] using add_le_add (taylor_rankMass_le_one D) (le_refl (1 : ℝ≥0∞))

theorem overlay_real_mass_le_two (D : Trial) : (overlayRanks D).real univ ≤ 2 := by
  simpa only [Measure.real, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (by finiteness : (2 : ℝ≥0∞) ≠ ∞) (overlay_mass_le_two D)

theorem activeRead_integrable_integral (D : Trial) {g : Level → ℝ}
    (hi : Integrable g (freeMeasure D)) :
    Integrable (activeRead D g) (overlayRanks D) ∧
      (∫ w, activeRead D g w ∂overlayRanks D) = ∫ z, g z ∂freeMeasure D := by
  have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hActive : MeasurableSet (activeRanks D) := measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · change Integrable ((activeRanks D).indicator (g ∘ freeQuantile D)) (overlayRanks D)
    rw [integrable_indicator_iff hActive, IntegrableOn, overlay_restrict_active]
    exact (show Integrable g ((freeRanks D.s).map (freeQuantile D)) by rwa [hmap]).comp_measurable hm
  unfold activeRead
  rw [integral_indicator hActive, overlay_restrict_active]
  have hg : AEStronglyMeasurable g ((freeRanks D.s).map (freeQuantile D)) := by
    rw [hmap]
    exact hi.aestronglyMeasurable
  calc
    _ = ∫ z, g z ∂((freeRanks D.s).map (freeQuantile D)) :=
      (integral_map hm.aemeasurable hg).symm
    _ = _ := by rw [hmap]

private theorem overlayProductScalar_le {I : Type*} (D : Trial) (s : Finset I) :
    (∏ _i ∈ s, overlayRanks D univ).toReal ≤ (2 : ℝ)^s.card := by
  have hle : (∏ _i ∈ s, overlayRanks D univ) ≤ (2 : ℝ≥0∞)^s.card := by
    rw [Finset.prod_const]
    exact pow_le_pow_left' (overlay_mass_le_two D) _
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (by finiteness) hle

theorem overlay_eval_price (D : Trial) {n : ℕ} (i : Fin n) {g : ℝ → ℝ}
    (hi : Integrable g (overlayRanks D)) (hpos : ∀ w, 0 ≤ g w) :
    Integrable (fun r => g (r i)) (overlayRankLaw D n) ∧
    (∫ r, g (r i) ∂overlayRankLaw D n) ≤ (2 : ℝ)^n * ∫ w, g w ∂overlayRanks D := by
  let μ := overlayRanks D
  let s := (Finset.univ : Finset (Fin n)).erase i
  let C := ∏ _j ∈ s, μ univ
  let eval : (Fin n → ℝ) → ℝ := Function.eval i
  have hm : (overlayRankLaw D n).map eval = C • μ :=
    Measure.pi_map_eval (μ := fun _ : Fin n => μ) i
  have hG : Integrable g ((overlayRankLaw D n).map eval) := by
    rw [hm]
    exact hi.smul_measure (ENNReal.prod_ne_top fun _ _ => (measure_lt_top μ univ).ne)
  refine ⟨hG.comp_measurable (measurable_pi_apply i), ?_⟩
  change (∫ r, g (eval r) ∂overlayRankLaw D n) ≤ _
  rw [← integral_map (measurable_pi_apply i).aemeasurable hG.aestronglyMeasurable,
    hm, integral_smul_measure, smul_eq_mul]
  have hs : s.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
  exact mul_le_mul_of_nonneg_right
    ((overlayProductScalar_le D s).trans (pow_le_pow_right₀ (by norm_num) hs)) (integral_nonneg hpos)

private theorem overlay_split_measurePreserving (D : Trial) {n : ℕ} (j : Fin n) :
    MeasurePreserving (splitPayingSlot j) (overlayRankLaw D n)
      ((Measure.pi (fun _ : {i : Fin n // i ≠ j} => overlayRanks D)).prod (overlayRanks D)) :=
  ((MeasurePreserving.id _).prod (measurePreserving_piUnique
    (fun _ : {i : Fin n // ¬i ≠ j} => overlayRanks D))).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => overlayRanks D) (· ≠ j))

private theorem overlay_split_read {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : Fin n → ℝ) :
    ((splitPayingSlot j r).1 ⟨i,hij⟩, (splitPayingSlot j r).2) = (r i,r j) := by
  rfl

theorem overlay_pair_price (D : Trial) {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {g : ℝ × ℝ → ℝ} (hi : Integrable g ((overlayRanks D).prod (overlayRanks D)))
    (hpos : ∀ w, 0 ≤ g w) :
    Integrable (fun r => g (r i,r j)) (overlayRankLaw D n) ∧
    (∫ r, g (r i,r j) ∂overlayRankLaw D n) ≤
      (2 : ℝ)^n * ∫ w, g w ∂(overlayRanks D).prod (overlayRanks D) := by
  let μ := overlayRanks D
  let J := {k : Fin n // k ≠ j}
  let π := Measure.pi (fun _ : J => μ)
  let k : J := ⟨i,hij⟩
  let eval : (J → ℝ) → ℝ := Function.eval k
  let s := (Finset.univ : Finset J).erase k
  let C := ∏ _a ∈ s, μ univ
  let pair : (Fin n → ℝ) → ℝ × ℝ := fun r => (r i,r j)
  have hEval : π.map eval = C • μ := Measure.pi_map_eval (μ := fun _ : J => μ) k
  have hE : Measurable eval := measurable_pi_apply k
  have hP : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hp : pair = Prod.map eval id ∘ splitPayingSlot j := by
    funext r
    exact (overlay_split_read hij r).symm
  have hMap : (overlayRankLaw D n).map pair = C • μ.prod μ := by
    rw [hp, ← Measure.map_map (hE.prodMap measurable_id) (splitPayingSlot j).measurable,
      (overlay_split_measurePreserving D j).map_eq,
      ← Measure.map_prod_map π μ hE measurable_id, hEval, Measure.map_id, Measure.prod_smul_left]
  have hG : Integrable g ((overlayRankLaw D n).map pair) := by
    rw [hMap]
    exact hi.smul_measure (ENNReal.prod_ne_top fun _ _ => (measure_lt_top μ univ).ne)
  refine ⟨hG.comp_measurable hP, ?_⟩
  change (∫ r, g (pair r) ∂overlayRankLaw D n) ≤ _
  rw [← integral_map hP.aemeasurable hG.aestronglyMeasurable, hMap,
    integral_smul_measure, smul_eq_mul]
  have hs : s.card ≤ n := (Finset.card_le_univ s).trans
    (by simpa only [Fintype.card_fin] using (Fintype.card_le_of_injective
      (Subtype.val : J → Fin n) Subtype.val_injective))
  exact mul_le_mul_of_nonneg_right
    ((overlayProductScalar_le D s).trans (pow_le_pow_right₀ (by norm_num) hs)) (integral_nonneg hpos)

end SKUpper.Route.MarkedHeat.ThirdNative
