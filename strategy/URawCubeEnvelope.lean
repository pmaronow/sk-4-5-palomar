module
public import URawSourceTape
public import SKUpper.Route.Marked.ThirdNativeTopTape
import all SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper SKUpper.Route QuantitativeFollowup
open scoped BigOperators Classical ENNReal

namespace SKSharp.RawTape
noncomputable section

open MarkedHeat.ThirdNative
open private taylor_rankMass_le_one from SKUpper.Assemblies.III.TaylorRankedOccurrenceCellsV2
open private SKUpper.rankCharge_ae from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

def paidRanks (D : Trial) : Set ℝ := Ioo 0 (1-D.s)

def paidRead (D : Trial) (g : Level → ℝ) (w : ℝ) : ℝ :=
  (paidRanks D).indicator (fun x => g (freeQuantile D x)) w

theorem overlay_restrict_active (D : Trial) :
    (overlayRanks D).restrict (paidRanks D) = freeRanks D.s := by
  have hn : (0 : ℝ) ∉ paidRanks D := by simp [paidRanks]
  rw [overlayRanks, Measure.restrict_add, restrict_dirac, ite_eq_right hn, add_zero]
  change ((volume : Measure ℝ).restrict (paidRanks D)).restrict (paidRanks D) =
    (volume : Measure ℝ).restrict (paidRanks D)
  have hActive : MeasurableSet (paidRanks D) := measurableSet_Ioo
  rw [Measure.restrict_restrict hActive, inter_self]

theorem overlay_mass_le_two (D : Trial) : overlayRanks D univ ≤ 2 := by
  have hDirac : Measure.dirac (0 : ℝ) univ = 1 := by simp
  rw [overlayRanks, Measure.add_apply, hDirac]
  simpa only [one_add_one_eq_two] using add_le_add (taylor_rankMass_le_one D) (le_refl (1 : ℝ≥0∞))

theorem overlay_real_mass_le_two (D : Trial) : (overlayRanks D).real univ ≤ 2 := by
  simpa only [Measure.real, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (by finiteness : (2 : ℝ≥0∞) ≠ ∞) (overlay_mass_le_two D)

theorem paidRead_integrable_integral (D : Trial) {g : Level → ℝ}
    (hi : Integrable g (freeMeasure D)) :
    Integrable (paidRead D g) (overlayRanks D) ∧
      (∫ w, paidRead D g w ∂overlayRanks D) = ∫ z, g z ∂freeMeasure D := by
  have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hActive : MeasurableSet (paidRanks D) := measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · change Integrable ((paidRanks D).indicator (g ∘ freeQuantile D)) (overlayRanks D)
    rw [integrable_indicator_iff hActive, IntegrableOn, overlay_restrict_active]
    exact (show Integrable g ((freeRanks D.s).map (freeQuantile D)) by rwa [hmap]).comp_measurable hm
  unfold paidRead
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
    Integrable (fun r => g (r i)) (tapeLaw D n) ∧
    (∫ r, g (r i) ∂tapeLaw D n) ≤ (2 : ℝ)^n * ∫ w, g w ∂overlayRanks D := by
  let μ := overlayRanks D
  let s := (Finset.univ : Finset (Fin n)).erase i
  let C := ∏ _j ∈ s, μ univ
  let eval : (Fin n → ℝ) → ℝ := Function.eval i
  have hm : (tapeLaw D n).map eval = C • μ :=
    Measure.pi_map_eval (μ := fun _ : Fin n => μ) i
  have hG : Integrable g ((tapeLaw D n).map eval) := by
    rw [hm]
    exact hi.smul_measure (ENNReal.prod_ne_top fun _ _ => (measure_lt_top μ univ).ne)
  refine ⟨hG.comp_measurable (measurable_pi_apply i), ?_⟩
  change (∫ r, g (eval r) ∂tapeLaw D n) ≤ _
  rw [← integral_map (measurable_pi_apply i).aemeasurable hG.aestronglyMeasurable,
    hm, integral_smul_measure, smul_eq_mul]
  have hs : s.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ s
  exact mul_le_mul_of_nonneg_right
    ((overlayProductScalar_le D s).trans (pow_le_pow_right₀ (by norm_num) hs)) (integral_nonneg hpos)

def GoodTape (D : Trial) {n : ℕ} (r : Fin n → ℝ) : Prop :=
  ∀ i, r i ∈ Ioo 0 (1-D.s) → freeQuantile D (r i) ∈ freeSupport D ∧ freeQuantile D (r i) ≠ 1

theorem measurableSet_goodTape (D : Trial) (n : ℕ) :
    MeasurableSet {r : Fin n → ℝ | GoodTape D r} := by
  have hh : {r : Fin n → ℝ | GoodTape D r} = ⋂ i : Fin n,
      {r : Fin n → ℝ | r i ∈ Ioo 0 (1-D.s) →
        freeQuantile D (r i) ∈ freeSupport D ∧ freeQuantile D (r i) ≠ 1} := by
    ext r
    simp only [GoodTape,Set.mem_ofPred_eq,mem_iInter]
  rw [hh]
  apply MeasurableSet.iInter
  intro i
  have hm : Measurable (fun r : Fin n → ℝ => freeQuantile D (r i)) :=
    (parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply i)
  have he : {r : Fin n → ℝ | r i ∈ Ioo 0 (1-D.s) →
      freeQuantile D (r i) ∈ freeSupport D ∧ freeQuantile D (r i) ≠ 1} =
      ((Function.eval i) ⁻¹' Ioo 0 (1-D.s))ᶜ ∪
        ((fun r => freeQuantile D (r i)) ⁻¹' freeSupport D) ∩
          ((fun r => freeQuantile D (r i)) ⁻¹' ({1} : Set Level))ᶜ := by
    ext r
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,Set.mem_preimage,
      Set.mem_inter_iff, Set.mem_singleton_iff,Function.eval]
    tauto
  rw [he]
  exact ((measurableSet_Ioo.preimage (measurable_pi_apply i)).compl).union
    (((Measure.isClosed_support (μ := freeMeasure D)).measurableSet.preimage hm).inter
      ((measurableSet_singleton (1:Level)).preimage hm).compl)

theorem ae_goodTape (D : Trial) (htop : freeMeasure D {1} = 0) (n : ℕ) :
    ∀ᵐ r ∂tapeLaw D n, GoodTape D r := by
  have hh : ∀ᵐ r ∂overlayRanks D, r ∈ Ioo 0 (1-D.s) →
      freeQuantile D r ∈ freeSupport D ∧ freeQuantile D r ≠ 1 := by
    have hF : ∀ᵐ r ∂freeRanks D.s, r ∈ Ioo 0 (1-D.s) →
        freeQuantile D r ∈ freeSupport D ∧ freeQuantile D r ≠ 1 :=
      (rankCharge_ae D htop).mono (fun _ hr _ => hr.2)
    have hd : ∀ᵐ r ∂Measure.dirac (0:ℝ), r ∈ Ioo 0 (1-D.s) →
        freeQuantile D r ∈ freeSupport D ∧ freeQuantile D r ≠ 1 := by
      have hm : MeasurableSet {r : ℝ | r ∈ Ioo 0 (1-D.s) →
          freeQuantile D r ∈ freeSupport D ∧ freeQuantile D r ≠ 1} := by
        have hq := parisiFreeQuantile_measurable D.profile.val D.s
        have he : {r : ℝ | r ∈ Ioo 0 (1-D.s) →
            freeQuantile D r ∈ freeSupport D ∧ freeQuantile D r ≠ 1} =
            (Ioo 0 (1-D.s))ᶜ ∪ (freeQuantile D ⁻¹' freeSupport D) ∩
              (freeQuantile D ⁻¹' ({1} : Set Level))ᶜ := by
          ext r
          simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_compl_iff,Set.mem_preimage,
            Set.mem_inter_iff,Set.mem_singleton_iff]
          tauto
        rw [he]
        exact measurableSet_Ioo.compl.union
          (((Measure.isClosed_support (μ := freeMeasure D)).measurableSet.preimage hq).inter
            ((measurableSet_singleton (1:Level)).preimage hq).compl)
      exact (ae_dirac_iff hm).2 (by simp)
    rw [ae_iff] at hF hd ⊢
    rw [overlayRanks,Measure.add_apply,hF,hd,add_zero]
  simp only [GoodTape,ae_all_iff]
  intro i
  let e : (Fin n → ℝ) → ℝ := Function.eval i
  have he : (tapeLaw D n).map e =
      (∏ _j ∈ (Finset.univ : Finset (Fin n)).erase i, (overlayRanks D) Set.univ) • overlayRanks D :=
    Measure.pi_map_eval (μ := fun _ : Fin n => overlayRanks D) i
  change ∀ᵐ a ∂tapeLaw D n, (fun r => r ∈ Ioo 0 (1-D.s) →
    freeQuantile D r ∈ freeSupport D ∧ freeQuantile D r ≠ 1) (e a)
  apply ae_of_ae_map (p := fun r => r ∈ Ioo 0 (1-D.s) →
    freeQuantile D r ∈ freeSupport D ∧ freeQuantile D r ≠ 1)
    (show Measurable e from measurable_pi_apply i).aemeasurable
  rw [ae_iff] at hh ⊢
  rw [he,Measure.smul_apply,hh,smul_zero]

def cubeTapeEnvelope (D : Trial) (g : Level → ℝ) (p q : Level)
    {n : ℕ} (r : Fin n → ℝ) : ℝ := g p + g q + ∑ i, paidRead D g (r i)

theorem cubeTapeEnvelope_measurable (D : Trial) {g : Level → ℝ} (hm : Measurable g)
    (p q : Level) (n : ℕ) : Measurable (cubeTapeEnvelope D g p q : (Fin n → ℝ) → ℝ) := by
  apply measurable_const.add
  exact Finset.measurable_sum _ fun i _ =>
    ((hm.comp (parisiFreeQuantile_measurable D.profile.val D.s)).indicator measurableSet_Ioo).comp
      (measurable_pi_apply i)

theorem cubeTapeEnvelope_integral_le (D : Trial) (g : Level → ℝ) (hG : ∀ x, 0 ≤ g x)
    (hi : Integrable g (freeMeasure D)) (p q : Level) (n : ℕ) :
    (∫ r, cubeTapeEnvelope D g p q r ∂tapeLaw D n) ≤
      (2:ℝ)^n * (g p + g q + n * ∫ x, g x ∂freeMeasure D) := by
  obtain ⟨hiPay,hPay⟩ := paidRead_integrable_integral D hi
  have hp (w : ℝ) : 0 ≤ paidRead D g w := indicator_nonneg (fun _ _ => hG _) _
  have hPart (i : Fin n) := overlay_eval_price D i hiPay hp
  have hMass : (tapeLaw D n).real univ ≤ (2:ℝ)^n := by
    rw [measureReal_def,tapeLaw,Measure.pi_univ]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      overlayProductScalar_le D (Finset.univ : Finset (Fin n))
  unfold cubeTapeEnvelope
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => (hPart i).1)),
    integral_const,smul_eq_mul,integral_finsetSum _ (fun i _ => (hPart i).1)]
  have hC := mul_le_mul_of_nonneg_right hMass (add_nonneg (hG p) (hG q))
  have hP := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => (hPart i).2)
  rw [hPay,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hP
  linarith only [hC,hP]

end
end SKSharp.RawTape
