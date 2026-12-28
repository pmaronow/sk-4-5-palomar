module
public import SX.Errors.Statements.SlotsThermal

public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical ENNReal

namespace SKSharp
noncomputable section
open Heat Heat.Spine Heat.Sites Moving Energy

theorem errSlotsWord_of_inner (hInner : SlotsInnerStatement) : SlotsWordStatement := by
  intro X _ D hN ht χ p d m J P e I R hR hm hu ι s t w hs he hp O S f g hfm hf hsites H
  refine ⟨?_, ?_⟩
  · have hB : 1 ≤ Sides.price d P := one_le_pow₀ (by norm_num)
    exact wordThermalPrice_of_pairs D hN ht S p t w f g hB he hf hsites hu.1
      (fun i hi => (hp i hi).1) hu.2 (fun i hi => (hp i hi).2)
      (wordPrice_stage_rate hR (by omega) hs)
  · filter_upwards [hfm,hf] with z hM hF
    exact hInner D hN ht O (S z) (p z) (f z)
      (fun y => Sides.price d P * ∏ i ∈ s, (1 + |g i z y|)^e) hM hF

open LowerFork in
theorem errSlotsSignedWord_of_word (hWord : SlotsWordStatement) : SlotsSignedWordStatement := by
  intro β η M₀ A₀ hβ K hη hbuf hM₀ hA₀ J P e
  obtain ⟨I₀,hPair⟩ := signedStageWeightedCosts hβ K hη hbuf hM₀ hA₀ J
  obtain ⟨U,hU,hUnary⟩ := signedStageUnaryThermal hβ K hη hM₀ hA₀
  let I := max I₀ ⌈U⌉₊
  refine ⟨P+P+J+(1+J)+I, ?_⟩
  filter_upwards [hPair,hUnary] with b hb hb'
  filter_upwards [hb,hb',eventually_ge_atTop (2:ℕ)] with n hp hu hn
  intro r L R D hN hDB hρ hFloor σ hF hD d m hm hEven hJ hd χ _ hχ hCore u W hW
    ι s a w hs he ha
  have hr : 0 < r := radius_pos (by omega)
  have ht : 0 < D.ρ := hρ.symm ▸ sq_pos_of_pos hr
  have hR := pow_nonneg hr.le 3
  have hU' : U*r^3 ≤ Sides.price d I*r^3 :=
    mul_le_mul_of_nonneg_right ((Sides.Small.fixed d hU.le).2.trans
      (price_mono_depth d (le_max_right _ _))) hR
  have hP' : Sides.price d I₀*r^3 ≤ Sides.price d I*r^3 :=
    mul_le_mul_of_nonneg_right (price_mono_depth d (le_max_left _ _)) hR
  obtain ⟨hL,hV⟩ := hu D hN hDB hρ hFloor σ hF hD d hd hχ hCore hW
  refine hWord ℝ D (hN.symm ▸ hn) ht χ _ d m J P e I _ hR hJ
    ⟨hL.enlarge hU', hV.enlarge hU'⟩ ι s _ w hs he ?_
  intro i hi
  obtain ⟨hL',hV'⟩ := hp D hN hDB hρ hFloor σ hF hD d m hm hEven hJ hd hχ hCore hW (ha i hi)
  exact ⟨hL'.enlarge hP', hV'.enlarge hP'⟩

theorem errSlotsBandBound_of_degree (hDegree : SlotsBandDegreeStatement) :
    SlotsBandBoundStatement := by
  intro s hs J
  obtain ⟨I,_,h⟩ := s.total_upperSmall hs J
  refine ⟨max I s.traceOrder, ?_⟩
  intro d m hm A hA
  have hA₀ := zero_le_one.trans hA
  have h₁ : s.total d m 1 ≤ Sides.price d I := by
    simpa only [one_pow,mul_one] using (h d m hm 1 le_rfl).2
  refine ⟨(hDegree s hs d m A hA).trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (h₁.trans (price_mono_depth d (le_max_left _ _)))
      (pow_nonneg hA₀ _)
  · exact mul_le_mul (price_mono_depth d (le_max_right _ _))
      (pow_le_pow_right₀ hA (by norm_num : 6 ≤ (28:ℕ))) (pow_nonneg hA₀ _)
      (Sides.price_pos _ _).le

open UpperFlank BudgetScale

theorem errSlotsShortWeighted_of_parts (hPrep : SlotsShortPreparedStatement)
    (hBound : SlotsBandBoundStatement) : SlotsShortWeightedStatement := by
  intro X _ β top C Q D₀ hβ hTop hC hQ hD₀ B J
  obtain ⟨s,hs,h⟩ := hPrep X β top C Q D₀ hβ hTop hC hQ hD₀ B J
  obtain ⟨I,hI⟩ := hBound s hs J
  refine ⟨I, ?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hrow hn
  intro ρ hρ hHalf O hO hOrd μ hPen D A W M Δ F hPW hΔ hMax v hv hv₁ d m hm hEven hJ hd
    ν ζ _ _ hν hνS hζ χ _ x q hx hq hxχ hqχ hx₀ hLink a ha b hb p t hGap
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos (radius_pos hn))).mpr hρ
  have hM : 0 < M := clockMass_pos D hPen.1
  obtain ⟨hL,hV⟩ := hrow ρ hρ hHalf O hO hOrd μ hPen Δ F hPW hΔ hMax v hv hv₁ d m hm
    hEven hJ hd ν ζ hν hνS hζ χ x q hx hq hxχ hqχ hx₀ hLink a ha b hb hGap
  obtain ⟨hL',hV'⟩ := hI d m (by omega) A hA
  have hPrice (Y : ℝ) (hy : Y ≤ Sides.price d I * A^28) :
      Y/M ≤ Sides.price d I * (A^28/M) :=
    (div_le_div_of_nonneg_right hy hM.le).trans_eq (mul_div_assoc _ _ _)
  exact ⟨hL.enlarge (hPrice _ hL'), hV.enlarge (hPrice _ hV')⟩

theorem errSlotsShortWord_of_parts (hPair : SlotsShortWeightedStatement)
    (hWord : SlotsWordStatement) : SlotsShortWordStatement := by
  intro X _ β top C Q D₀ hβ hTop hC hQ hD₀ B J P e
  obtain ⟨I₀,h⟩ := hPair X β top C Q D₀ hβ hTop hC hQ hD₀ B J
  obtain ⟨U,hU,hUnary⟩ := actualUpperUnaryThermal (X := X) hβ B
  let I := max I₀ ⌈U⌉₊
  refine ⟨P+P+J+(1+J)+I, ?_⟩
  filter_upwards [h,hUnary,eventually_ge_atTop (2:ℕ)] with n hrow hu hn
  intro ρ hρ hHalf O hO hOrd μ hPen D A W M Δ F hPW hΔ hMax v hv hv₁ d m hm hEven hJ hd
    ν ζ _ _ hν hνS hζ χ _ x q hx hq hxχ hqχ hx₀ hLink a ha ι s b hs he hb p t hGap
  have hN : 2 ≤ D.N := hO.1.symm ▸ hn
  have ht : 0 < D.ρ := hPen.1
  have hA : 1 ≤ A := (one_le_div (sq_pos_of_pos (radius_pos (by omega : 0 < n)))).mpr hρ
  have hA₀ := zero_le_one.trans hA
  have hM : 0 < M := clockMass_pos D ht
  have hR : 0 ≤ A^28/M := div_nonneg (pow_nonneg hA₀ _) hM.le
  have hp : Measurable p := rankHistoryMark_measurable hx hq a
  have hpν : χ.map p ≤ ν :=
    (rankHistory_marginal hx hxχ hqχ ha).trans (hζ.trans Measure.restrict_le_self)
  have hpF : χ.map p ≤ ENNReal.ofReal 1 • freeMeasure D := by
    simpa only [ENNReal.ofReal_one, one_smul] using hpν.trans (hν.trans (fineMeasure_free O D v))
  have hpV : ∀ᵐ z ∂χ, v ≤ cdf D (p z) :=
    (ae_of_ae_map hp.aemeasurable (ae_mono hpν hνS)).mono fun _ hz => hz.1.1
  obtain ⟨hL,hV⟩ := hu ρ hρ hHalf O hO hOrd μ hPen hMax v hv hp zero_le_one hpF hpV
  have hU' : 1 * U * A^4/M ≤ Sides.price d I * (A^28/M) := by
    rw [one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul
      ((Sides.Small.fixed d hU.le).2.trans (price_mono_depth d (le_max_right _ _)))
      (pow_le_pow_right₀ hA (by norm_num : 4 ≤ (28:ℕ))) (pow_nonneg hA₀ _)
      (Sides.price_pos _ _).le) hM.le
  refine hWord X D hN ht χ p d m J P e I _ hR hJ ⟨hL.enlarge hU', hV.enlarge hU'⟩
    ι s t (fun _ => W) hs he ?_
  intro i hi
  obtain ⟨hL',hV'⟩ := hrow ρ hρ hHalf O hO hOrd μ hPen Δ F hPW hΔ hMax v hv hv₁ d m hm
    hEven hJ hd ν ζ hν hνS hζ χ x q hx hq hxχ hqχ hx₀ hLink a ha (b i) (hb i hi) (hGap i hi)
  have hP' : Sides.price d I₀ * (A^28/M) ≤ Sides.price d I * (A^28/M) :=
    mul_le_mul_of_nonneg_right (price_mono_depth d (le_max_left _ _)) hR
  exact ⟨hL'.enlarge hP', hV'.enlarge hP'⟩

theorem errSlotsShortWord_of_leaves (hInner : SlotsInnerStatement)
    (hDegree : SlotsBandDegreeStatement) (hPrep : SlotsShortPreparedStatement) :
    SlotsShortWordStatement :=
  errSlotsShortWord_of_parts (errSlotsShortWeighted_of_parts hPrep
    (errSlotsBandBound_of_degree hDegree)) (errSlotsWord_of_inner hInner)

end
end SKSharp
