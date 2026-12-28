module
public import SX.Short.Statements.OrderedBase

set_option maxHeartbeats 400000

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical

private theorem sho_cdf_le_one (D : Trial) (z : Level) : cdf D z ≤ 1 :=
  Paper.parisiCDF_le_one _ _

private theorem sho_cdf_meas (D : Trial) : Measurable (fun z : Level => cdf D z) :=
  (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe

private theorem sho_mass_le (D : Trial) {t : ℝ} (ht : 0 ≤ t) :
    (freeMeasure D).real {q : Level | cdf D q ≤ t} ≤ t :=
  (SKSharp.Energy.freeRank_sublevel_mass D t).trans
    (max_le ht (sub_le_self _ D.floorRange.1.le))

private theorem sho_sqrt_int (D : Trial) [IsFiniteMeasure (freeMeasure D)]
    (hT : Integrable (physicalThermalSquare D) (freeMeasure D)) :
    Integrable (fun z => √(physicalThermalSquare D z)) (freeMeasure D) := by
  refine Integrable.of_bound
    (Real.continuous_sqrt.comp_aestronglyMeasurable hT.aestronglyMeasurable) 2
    (Filter.Eventually.of_forall fun z => ?_)
  show ‖√(physicalThermalSquare D z)‖ ≤ 2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← show √(4:ℝ) = 2 by norm_num]
  exact Real.sqrt_le_sqrt (SKSharp.Energy.physicalThermalSquare_mem D z).2

private theorem sho_band_bound (D : Trial) [IsFiniteMeasure (freeMeasure D)]
    (hT : Integrable (physicalThermalSquare D) (freeMeasure D))
    {p B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (htail : (∫ z in {z : Level | p ≤ cdf D z}, physicalThermalSquare D z ∂freeMeasure D)
      ≤ B / p) :
    (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
        √(physicalThermalSquare D z) ∂freeMeasure D) ≤ √(2 * B) := by
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = B / 2 :=
    ⟨√(B / 2), Real.sqrt_pos.2 (half_pos hB), Real.sq_sqrt (half_pos hB).le⟩
  have hsq : √(2 * B) = 2 * r := by
    rw [show (2:ℝ) * B = (2 * r) ^ 2 by rw [mul_pow, hr2]; ring]
    exact Real.sqrt_sq (by linarith)
  have hSm : MeasurableSet ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p}) :=
    (measurableSet_lt measurable_const (sho_cdf_meas D)).inter
      (measurableSet_le (sho_cdf_meas D) measurable_const)
  have key : ∀ x : ℝ, 0 ≤ x → 2 * (r / p) * √x ≤ x + (r / p) ^ 2 := by
    intro x hx
    nlinarith [Real.sq_sqrt hx, sq_nonneg (√x - r / p)]
  have hmono : (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
        2 * (r / p) * √(physicalThermalSquare D z) ∂freeMeasure D) ≤
      ∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
        (physicalThermalSquare D z + (r / p) ^ 2) ∂freeMeasure D := by
    refine setIntegral_mono_on ((sho_sqrt_int D hT).const_mul (2 * (r / p))).integrableOn
      (hT.add (integrable_const ((r / p) ^ 2))).integrableOn hSm ?_
    intro z _
    exact key _ (SKSharp.Energy.physicalThermalSquare_mem D z).1
  rw [integral_const_mul] at hmono
  rw [integral_add hT.integrableOn (integrable_const ((r / p) ^ 2)), setIntegral_const,
    smul_eq_mul] at hmono
  have hTt : IntegrableOn (fun z => physicalThermalSquare D z) {z : Level | p ≤ cdf D z}
      (freeMeasure D) := hT.integrableOn
  have hsubT : ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p}) ⊆
      {z : Level | p ≤ cdf D z} := fun z hz => le_of_lt (show p < cdf D z from hz.1)
  have hTS : (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
      physicalThermalSquare D z ∂freeMeasure D) ≤ B / p :=
    (setIntegral_mono_set hTt
      (ae_of_all _ fun z => (SKSharp.Energy.physicalThermalSquare_mem D z).1)
      (ae_of_all _ fun z hz => hsubT hz)).trans htail
  have hsubM : ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p}) ⊆
      {q : Level | cdf D q ≤ 2 * p} := fun z hz => show cdf D z ≤ 2 * p from hz.2
  have hmass : (freeMeasure D).real ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p})
      ≤ 2 * p :=
    (measureReal_mono (μ := freeMeasure D) hsubM (measure_ne_top _ _)).trans
      (sho_mass_le D (t := 2 * p) (by linarith))
  have hval : 2 * p * (r / p) ^ 2 = B / p := by
    rw [div_pow, hr2]
    field_simp
  have h2 : (freeMeasure D).real ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p})
      * (r / p) ^ 2 ≤ 2 * p * (r / p) ^ 2 :=
    mul_le_mul_of_nonneg_right hmass (sq_nonneg _)
  have hmain : 2 * (r / p) * (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
      √(physicalThermalSquare D z) ∂freeMeasure D) ≤ 2 * B / p := by
    calc 2 * (r / p) * (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
          √(physicalThermalSquare D z) ∂freeMeasure D)
        ≤ (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
            physicalThermalSquare D z ∂freeMeasure D)
          + (freeMeasure D).real ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p})
            * (r / p) ^ 2 := hmono
      _ ≤ B / p + 2 * p * (r / p) ^ 2 := add_le_add hTS h2
      _ = 2 * B / p := by rw [hval]; ring
  have h3 : 2 * r * (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
      √(physicalThermalSquare D z) ∂freeMeasure D) ≤ 2 * B := by
    have e1 : 2 * (r / p) * (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
        √(physicalThermalSquare D z) ∂freeMeasure D) * p
        = 2 * r * (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
        √(physicalThermalSquare D z) ∂freeMeasure D) := by
      field_simp
    have e2 : 2 * B / p * p = 2 * B := by
      field_simp
    have := mul_le_mul_of_nonneg_right hmain hp.le
    linarith [e1, e2, this]
  have hI2 : (∫ z in {z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p},
      √(physicalThermalSquare D z) ∂freeMeasure D) ≤ 2 * r := by
    nlinarith [h3, hr0, hr2]
  rw [hsq]
  exact hI2

private theorem sho_empty_above (D : Trial) {p : ℝ} (hp : 1 ≤ p) :
    {z : Level | p < cdf D z} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  exact (sho_cdf_le_one D z).trans hp

private theorem sho_dyadic (D : Trial) [IsFiniteMeasure (freeMeasure D)]
    (hT : Integrable (physicalThermalSquare D) (freeMeasure D))
    {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (htail : ∀ w : ℝ, a ≤ w → w ≤ 1 →
      (∫ z in {z : Level | w ≤ cdf D z}, physicalThermalSquare D z ∂freeMeasure D) ≤ B / w) :
    ∀ N : ℕ, ∀ p : ℝ, a ≤ p → 1 ≤ p * 2 ^ N →
      (∫ z in {z : Level | p < cdf D z}, √(physicalThermalSquare D z) ∂freeMeasure D)
        ≤ (N : ℝ) * √(2 * B) := by
  intro N
  induction N with
  | zero =>
    intro p _ hp
    simp only [pow_zero, mul_one] at hp
    rw [sho_empty_above D hp, setIntegral_empty]
    simp
  | succ N ih =>
    intro p hap hp
    by_cases hle : p ≤ 1
    · have hpos : 0 < p := lt_of_lt_of_le ha hap
      have hp2 : 1 ≤ (2 * p) * 2 ^ N := by
        have e : p * 2 ^ (N + 1) = (2 * p) * 2 ^ N := by ring
        linarith
      have hsplit : {z : Level | p < cdf D z} =
          {z : Level | 2 * p < cdf D z} ∪
            ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p}) := by
        ext z
        simp only [mem_union, Set.mem_ofPred_eq, mem_inter_iff]
        constructor
        · intro h
          by_cases h2 : 2 * p < cdf D z
          · exact Or.inl h2
          · exact Or.inr ⟨h, not_lt.1 h2⟩
        · rintro (h | ⟨h, _⟩)
          · linarith
          · exact h
      have hdisj : Disjoint {z : Level | 2 * p < cdf D z}
          ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p}) := by
        rw [Set.disjoint_left]
        intro z h1 h2
        have h1' : 2 * p < cdf D z := h1
        have h2' : cdf D z ≤ 2 * p := h2.2
        exact absurd h1' (not_lt.2 h2')
      have hmeas : MeasurableSet ({z : Level | p < cdf D z} ∩ {z : Level | cdf D z ≤ 2 * p}) :=
        (measurableSet_lt measurable_const (sho_cdf_meas D)).inter
          (measurableSet_le (sho_cdf_meas D) measurable_const)
      have hint := sho_sqrt_int D hT
      rw [hsplit, setIntegral_union hdisj hmeas hint.integrableOn hint.integrableOn]
      have h1 := ih (2 * p) (by linarith) hp2
      have h2 := sho_band_bound D hT hpos hB (htail p hap hle)
      have h3 : ((N + 1 : ℕ) : ℝ) * √(2 * B) = (N : ℝ) * √(2 * B) + √(2 * B) := by
        push_cast
        ring
      rw [h3]
      linarith
    · rw [sho_empty_above D (le_of_lt (not_le.1 hle)), setIntegral_empty]
      positivity

private theorem sho_count (A u : ℝ) (hA : 1 ≤ A) (hu : A ^ (-(1001 / 500 : ℝ)) ≤ u) :
    ∃ N : ℕ, 1 ≤ u ^ 2 * 2 ^ N ∧ (N : ℝ) ≤ 8 * (1 + Real.log A) := by
  have hA0 : 0 < A := by linarith
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, 5 * Real.log A / Real.log 2 ≤ N ∧
      (N : ℝ) < 5 * Real.log A / Real.log 2 + 1 :=
    ⟨⌈5 * Real.log A / Real.log 2⌉₊, Nat.le_ceil _,
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hlog2.le)⟩
  have hN1' : 5 * Real.log A ≤ (N : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).1 hN1
  have hA5 : A ^ 5 ≤ (2 : ℝ) ^ N := by
    rw [← Real.log_le_log_iff (pow_pos hA0 5) (pow_pos two_pos N), Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h58 : 5 * Real.log A / Real.log 2 ≤ 8 * Real.log A := by
    rw [div_le_iff₀ hlog2]
    nlinarith [mul_nonneg hL (sub_nonneg.2 hl2.le)]
  have hNle : (N : ℝ) ≤ 8 * (1 + Real.log A) := by linarith
  have hsq : (A ^ (-(1001 / 500 : ℝ))) ^ 2 = A ^ (-(2002 / 500 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
    congr 1
    norm_num
  have hpow : A ^ (-(2002 / 500 : ℝ)) ≤ u ^ 2 := by
    rw [← hsq]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hA0.le _) hu 2
  have hprod : 1 ≤ A ^ (-(2002 / 500 : ℝ)) * A ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hA0]
    exact Real.one_le_rpow hA (by norm_num)
  have hmul : A ^ (-(2002 / 500 : ℝ)) * A ^ 5 ≤ u ^ 2 * 2 ^ N :=
    mul_le_mul hpow hA5 (pow_nonneg hA0.le 5) (sq_nonneg u)
  exact ⟨N, le_trans hprod hmul, hNle⟩

private theorem sho_budget (D : Trial) [IsFiniteMeasure (freeMeasure D)]
    (hT : Integrable (physicalThermalSquare D) (freeMeasure D))
    {A kr v M W : ℝ} (hA : 1 ≤ A) (hkr : 100000 ≤ kr) (hkrA : kr ≤ A)
    (hvl : A ^ (-(501 / 500 : ℝ)) ≤ v) (hv1 : v ≤ 1) (hM : 0 < M)
    (hW : W = kr * (1 + Real.log A))
    (htail : ∀ w : ℝ, (v / kr) ^ 2 ≤ w → w ≤ 1 →
      (∫ z in {z : Level | w ≤ cdf D z}, physicalThermalSquare D z ∂freeMeasure D)
        ≤ W ^ 2 / (M * w)) :
    (∫ z in {z : Level | (v / kr) ^ 2 < cdf D z}, √(physicalThermalSquare D z) ∂freeMeasure D)
      ≤ 16 * (1 + Real.log A) * W / √M := by
  have hA0 : 0 < A := by linarith
  have hkr0 : 0 < kr := by linarith
  have hL : 0 ≤ Real.log A := Real.log_nonneg hA
  have hW0 : 0 < W := by
    rw [hW]
    exact mul_pos hkr0 (by linarith)
  have hv0 : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hvl
  have hmulk : v / kr * kr = v := div_mul_cancel₀ v hkr0.ne'
  have hlow0 : A ^ (-(1001 / 500 : ℝ)) ≤ v / kr := by
    have e : A ^ (-(1001 / 500 : ℝ)) = A ^ (-(501 / 500 : ℝ)) / A := by
      rw [show (-(1001 / 500 : ℝ)) = -(501 / 500 : ℝ) - 1 by norm_num,
        Real.rpow_sub_one hA0.ne']
    rw [e]
    exact (div_le_div_of_nonneg_right hvl hA0.le).trans
      (div_le_div_of_nonneg_left hv0.le hkr0 hkrA)
  set u := v / kr with hu_def
  have hu0 : 0 < u := div_pos hv0 hkr0
  have hu1 : u ≤ 1 := by nlinarith
  have hB : 0 < W ^ 2 / M := div_pos (pow_pos hW0 2) hM
  have htail' : ∀ w : ℝ, u ^ 2 ≤ w → w ≤ 1 →
      (∫ z in {z : Level | w ≤ cdf D z}, physicalThermalSquare D z ∂freeMeasure D)
        ≤ W ^ 2 / M / w := by
    intro w h1 h2
    rw [div_div]
    exact htail w h1 h2
  have hdy := sho_dyadic D hT (pow_pos hu0 2) hB htail'
  obtain ⟨N, hN1, hN8⟩ := sho_count A u hA hlow0
  have hmain := hdy N (u ^ 2) le_rfl hN1
  have hq : 0 ≤ W ^ 2 / M := div_nonneg (sq_nonneg _) hM.le
  have hsM : 0 < √M := Real.sqrt_pos.2 hM
  have hnn : 0 ≤ 2 * W / √M := div_nonneg (by linarith) hsM.le
  have hsq : √(2 * (W ^ 2 / M)) ≤ 2 * W / √M := by
    have key2 : (2 * W / √M) ^ 2 = 4 * (W ^ 2 / M) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hM.le]
      ring
    calc √(2 * (W ^ 2 / M)) ≤ √((2 * W / √M) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [key2]; linarith)
      _ = 2 * W / √M := Real.sqrt_sq hnn
  calc (∫ z in {z : Level | u ^ 2 < cdf D z}, √(physicalThermalSquare D z) ∂freeMeasure D)
      ≤ (N : ℝ) * √(2 * (W ^ 2 / M)) := hmain
    _ ≤ (8 * (1 + Real.log A)) * (2 * W / √M) :=
          mul_le_mul hN8 hsq (Real.sqrt_nonneg _) (by linarith)
    _ = 16 * (1 + Real.log A) * W / √M := by ring

private theorem sho_arith (L W : ℝ) (hW1 : 100000 ≤ W) (hWL : L ≤ W) :
    √(69120 : ℝ) + 32 * L * W ≤ W ^ 3 := by
  have hs : √(69120 : ℝ) ≤ 300 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 69120 by norm_num), Real.sqrt_nonneg (69120 : ℝ)]
  have hW0 : 0 ≤ W := by linarith
  have h1 : 100000 * W ^ 2 ≤ W ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg W) (sub_nonneg.2 hW1)]
  have h2 : 32 * L * W ≤ 32 * W ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hWL hW0]
  have h3 : 300 ≤ W ^ 2 := by
    nlinarith [mul_le_mul hW1 hW1 (by norm_num) hW0]
  linarith

public theorem ShortOrderedTailBands : SKSharp.ShortOrderedTailBandsStatement := by
  intro s n d k hG hT hS
  have hk100 : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hG.large
  have hkA : (k : ℝ) ≤ d.x.A := hG.high
  have hA1 : (1 : ℝ) ≤ d.x.A := by linarith
  have hA0 : 0 < d.x.A := by linarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hvlow : d.x.A ^ (-(501 / 500 : ℝ)) ≤ d.x.v := d.x.high
  have hvle : d.x.v ≤ 1 := d.x.band
  have hvpos : 0 < d.x.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) hvlow
  have hN : 2 ≤ d.D.N := by
    have h1 := d.x.time.1
    have h2 := d.x.size
    show 2 ≤ d.x.O.N
    omega
  have hρ : 0 < d.D.ρ := by
    have hpos : 0 < d.D.ρ / SKPortable.hardStart d.D.N := hA0
    have hs : 0 ≤ SKPortable.hardStart d.D.N := by
      unfold SKPortable.hardStart
      positivity
    rcases div_pos_iff.1 hpos with h | h
    · exact h.1
    · linarith [h.2]
  have hM : 0 < d.x.M := SKSharp.Energy.clockMass_pos d.D hρ
  have : IsFiniteMeasure (freeMeasure d.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hTint : Integrable (physicalThermalSquare d.D) (freeMeasure d.D) := hT.1
  have hK := sho_budget d.D hTint (A := d.x.A) (kr := (k : ℝ)) (v := d.x.v) (M := d.x.M)
    (W := d.W k) hA1 hk100 hkA hvlow hvle hM rfl
    (fun w h1 h2 => hT.2.2 w ⟨h1, h2⟩)
  have hu0 : 0 < d.x.v / (k : ℝ) := div_pos hvpos hk0
  have hmulk : d.x.v / (k : ℝ) * (k : ℝ) = d.x.v := div_mul_cancel₀ _ hk0.ne'
  have hu1 : d.x.v / (k : ℝ) ≤ 1 := by nlinarith
  have hsmall : d.x.v / (k : ℝ) * 100000 ≤ d.x.v := by nlinarith
  have hu2 : (d.x.v / (k : ℝ)) ^ 2 < d.x.v := by nlinarith
  have hEnv := SKSharp.UpperFlank.earlierSquareEnvelope_integral d.D hN hρ hu0 hu1 hK
  have hLpos : (1 : ℝ) ≤ 1 + Real.log d.x.A := by linarith [Real.log_nonneg hA1]
  have hW1 : (100000 : ℝ) ≤ d.W k := by
    show (100000 : ℝ) ≤ (k : ℝ) * (1 + Real.log d.x.A)
    nlinarith
  have hWL : (1 + Real.log d.x.A) ≤ d.W k := by
    show (1 + Real.log d.x.A) ≤ (k : ℝ) * (1 + Real.log d.x.A)
    nlinarith
  have harith := sho_arith (1 + Real.log d.x.A) (d.W k) hW1 hWL
  have hsM : 0 < √d.x.M := Real.sqrt_pos.2 hM
  have hfinal : √(69120 : ℝ) / √d.x.M + 2 * (16 * (1 + Real.log d.x.A) * d.W k / √d.x.M)
      ≤ (d.W k) ^ 3 / √d.x.M := by
    have e : √(69120 : ℝ) / √d.x.M + 2 * (16 * (1 + Real.log d.x.A) * d.W k / √d.x.M)
        = (√(69120 : ℝ) + 32 * (1 + Real.log d.x.A) * d.W k) / √d.x.M := by
      ring
    rw [e]
    exact div_le_div_of_nonneg_right harith hsM.le
  have hwu : 16 * (1 + Real.log d.x.A) * d.W k ≤ (d.W k) ^ 3 := by
    have h0 : 0 ≤ (1 + Real.log d.x.A) * d.W k :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [Real.sqrt_nonneg (69120 : ℝ)]
  refine ⟨⟨hEnv.1, ?_⟩, hS, ⟨hT.1, ?_⟩, hT.2.1⟩
  · exact hEnv.2.trans hfinal
  · have hsub : {z : Level | d.x.v ≤ cdf d.D z} ⊆
        {z : Level | (d.x.v / (k : ℝ)) ^ 2 < cdf d.D z} :=
      fun z hz => lt_of_lt_of_le hu2 (show d.x.v ≤ cdf d.D z from hz)
    calc (∫ z in {z : Level | d.x.v ≤ cdf d.D z},
            Real.sqrt (physicalThermalSquare d.D z) ∂freeMeasure d.D)
        ≤ ∫ z in {z : Level | (d.x.v / (k : ℝ)) ^ 2 < cdf d.D z},
            Real.sqrt (physicalThermalSquare d.D z) ∂freeMeasure d.D :=
          setIntegral_mono_set (sho_sqrt_int d.D hTint).integrableOn
            (ae_of_all _ fun z => Real.sqrt_nonneg _) (ae_of_all _ fun z hz => hsub hz)
      _ ≤ 16 * (1 + Real.log d.x.A) * d.W k / √d.x.M := hK
      _ ≤ (d.W k) ^ 3 / √d.x.M := div_le_div_of_nonneg_right hwu hsM.le

end SKSharp.Short.Proofs
