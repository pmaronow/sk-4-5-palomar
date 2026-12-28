module
public import SKUpper.Assemblies.VI.ReservedAddressChartsV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

abbrev reservedRankLawV4 (D : Trial) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => freeRanks D.s

private theorem addressRank_ae_of_charts {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    (P : AddressChoice v → Prop)
    (hP : ∀ b : ReservedAddressIndexV4 v,
      ∀ᵐ w ∂reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount,
        addressCoefficient D T (reservedAddressReadV4 b w) ≠ 0 → P (reservedAddressReadV4 b w)) :
    ∀ᵐ b ∂addressRankMeasure D T, P b := by
  let bad (x : AddressChoice v) : ℝ := if P x then 0 else 1
  have hZero b : reservedAddressChartV4 D T b bad =ᵐ[reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount] 0 := by
    filter_upwards [hP b] with w hw
    by_cases h : addressCoefficient D T (reservedAddressReadV4 b w) = 0
    · simp [reservedAddressChartV4, h]
    · simp [reservedAddressChartV4, bad, hw h]
  have hBad : Integrable bad (addressRankMeasure D T) :=
    (integrable_addressRankMeasure_iff_chartsV4 D T bad).mpr fun b =>
      (integrable_zero _ _ _).congr (hZero b).symm
  have hIntegral : (∫ x, bad x ∂addressRankMeasure D T) = 0 := by
    rw [integral_addressRankMeasure_eq_chartsV4 D T bad hBad]
    apply Finset.sum_eq_zero
    intro b _
    exact (integral_congr_ae (hZero b)).trans (by simp)
  have h := (integral_eq_zero_iff_of_nonneg (show 0 ≤ bad by
    intro x
    change 0 ≤ if P x then (0 : ℝ) else 1
    split_ifs <;> norm_num) hBad).mp hIntegral
  filter_upwards [h] with x hx
  simpa [bad] using hx

private theorem addressRank_nested_products {D : Trial} {v k : ℕ} (T : MarkedSkeleton v k)
    {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (G : (j : ι) → AddressChoice v → (Fin (n j) → ℝ) → ℝ) (J : AddressChoice v → ℝ)
    (hG : ∀ (b : ReservedAddressIndexV4 v) (j : ι),
      Integrable (fun z => reservedAddressChartV4 D T b (fun x => G j x z.2) z.1)
        ((reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount).prod (reservedRankLawV4 D (n j))))
    (hJ : ∀ x, (∀ j, Integrable (G j x) (reservedRankLawV4 D (n j))) →
      J x = ∑ j, ∫ w, G j x w ∂reservedRankLawV4 D (n j)) :
    (∀ᵐ x ∂addressRankMeasure D T, ∀ j, Integrable (G j x) (reservedRankLawV4 D (n j))) ∧
    Integrable J (addressRankMeasure D T) ∧
    (∫ x, J x ∂addressRankMeasure D T) = ∑ b : ReservedAddressIndexV4 v, ∑ j,
      ∫ z, reservedAddressChartV4 D T b (fun x => G j x z.2) z.1
        ∂((reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount).prod (reservedRankLawV4 D (n j))) := by
  let _ := Marked.freeRanks_finite D
  let H (b : ReservedAddressIndexV4 v) (j : ι)
      (z : (Fin (reservedAddressShapeV4 b).rankCount → ℝ) × (Fin (n j) → ℝ)) :=
    reservedAddressChartV4 D T b (fun x => G j x z.2) z.1
  have hInner (b : ReservedAddressIndexV4 v) :
      ∀ᵐ w ∂reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount,
        ∀ j, Integrable (fun u => H b j (w,u)) (reservedRankLawV4 D (n j)) :=
    ae_all_iff.mpr fun j => (hG b j).prod_right_ae
  have hActive (b : ReservedAddressIndexV4 v) :
      ∀ᵐ w ∂reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount,
        addressCoefficient D T (reservedAddressReadV4 b w) ≠ 0 →
          ∀ j, Integrable (G j (reservedAddressReadV4 b w)) (reservedRankLawV4 D (n j)) := by
    filter_upwards [hInner b] with w hw hc j
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) _).mp (hw j)
  have hOuter (b : ReservedAddressIndexV4 v) : reservedAddressChartV4 D T b J
      =ᵐ[reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount]
        fun w => ∑ j, ∫ u, H b j (w,u) ∂reservedRankLawV4 D (n j) := by
    filter_upwards [hActive b] with w hw
    let x := reservedAddressReadV4 b w
    by_cases h : addressCoefficient D T x = 0
    · simp [reservedAddressChartV4, H, show addressCoefficient D T (reservedAddressReadV4 b w) = 0 from h]
    · change addressCoefficient D T x * J x =
        ∑ j, ∫ u, addressCoefficient D T x * G j x u ∂reservedRankLawV4 D (n j)
      rw [hJ x (hw h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  have hSum (b : ReservedAddressIndexV4 v) :
      Integrable (fun w => ∑ j, ∫ u, H b j (w,u) ∂reservedRankLawV4 D (n j))
        (reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount) :=
    integrable_finsetSum _ fun j _ => (hG b j).integral_prod_left
  have hInt : Integrable J (addressRankMeasure D T) :=
    (integrable_addressRankMeasure_iff_chartsV4 D T J).mpr fun b => (hSum b).congr (hOuter b).symm
  refine ⟨addressRank_ae_of_charts T _ hActive, hInt, ?_⟩
  rw [integral_addressRankMeasure_eq_chartsV4 D T J hInt]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_congr_ae (hOuter b), integral_finsetSum _ (fun j _ => (hG b j).integral_prod_left)]
  exact Finset.sum_congr rfl fun j _ => (integral_prod _ (hG b j)).symm

def reservedAddressPairChartV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (b c : ReservedAddressIndexV4 v) (F : AddressChoice v → AddressChoice v → ℝ)
    (w : Fin ((reservedAddressShapeV4 b).rankCount + (reservedAddressShapeV4 c).rankCount) → ℝ) : ℝ :=
  let z := (reservedRankAppendV4 (reservedAddressShapeV4 b).rankCount (reservedAddressShapeV4 c).rankCount).symm w
  reservedAddressChartV4 D T b (fun x => reservedAddressChartV4 D T c (F x) z.2) z.1

theorem reservedAddressPairChartV4_append (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (b c : ReservedAddressIndexV4 v) (F : AddressChoice v → AddressChoice v → ℝ)
    (u : Fin (reservedAddressShapeV4 b).rankCount → ℝ)
    (w : Fin (reservedAddressShapeV4 c).rankCount → ℝ) :
    reservedAddressPairChartV4 D T b c F (Fin.append u w) =
      addressCoefficient D T (reservedAddressReadV4 b u) *
        addressCoefficient D T (reservedAddressReadV4 c w) *
        F (reservedAddressReadV4 b u) (reservedAddressReadV4 c w) := by
  rw [← reservedRankAppendV4_apply]
  simp only [reservedAddressPairChartV4, MeasurableEquiv.symm_apply_apply, reservedAddressChartV4, mul_assoc]

theorem reservedAddressPairIntegral_eq_chartsV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (F : AddressChoice v → AddressChoice v → ℝ)
    (hF : ∀ b c : ReservedAddressIndexV4 v, Integrable (reservedAddressPairChartV4 D T b c F)
      (reservedRankLawV4 D ((reservedAddressShapeV4 b).rankCount + (reservedAddressShapeV4 c).rankCount))) :
    let ω := addressRankMeasure D T
    (∀ᵐ x ∂ω, Integrable (F x) ω) ∧ Integrable (fun x => ∫ y, F x y ∂ω) ω ∧
      (∫ x, (∫ y, F x y ∂ω) ∂ω) = ∑ b : ReservedAddressIndexV4 v, ∑ c : ReservedAddressIndexV4 v,
        ∫ w, reservedAddressPairChartV4 D T b c F w
          ∂reservedRankLawV4 D ((reservedAddressShapeV4 b).rankCount + (reservedAddressShapeV4 c).rankCount) := by
  let G := fun c x => reservedAddressChartV4 D T c (F x)
  have hProduct b c : Integrable (fun z => reservedAddressChartV4 D T b (fun x => G c x z.2) z.1)
      ((reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount).prod (reservedRankLawV4 D (reservedAddressShapeV4 c).rankCount)) := by
    have h := (reservedRankAppendV4_preserving D _ _).integrable_comp (hF b c).aestronglyMeasurable |>.mpr (hF b c)
    simpa only [Function.comp_def, reservedAddressPairChartV4, MeasurableEquiv.symm_apply_apply, G] using h
  have hInner x (hx : ∀ c, Integrable (G c x) (reservedRankLawV4 D (reservedAddressShapeV4 c).rankCount)) :
      (∫ y, F x y ∂addressRankMeasure D T) = ∑ c : ReservedAddressIndexV4 v,
        ∫ w, G c x w ∂reservedRankLawV4 D (reservedAddressShapeV4 c).rankCount :=
    integral_addressRankMeasure_eq_chartsV4 D T (F x) ((integrable_addressRankMeasure_iff_chartsV4 D T _).mpr hx)
  obtain ⟨hAE, hInt, hEqual⟩ := addressRank_nested_products T _ G _ hProduct hInner
  refine ⟨hAE.mono (fun x hx => (integrable_addressRankMeasure_iff_chartsV4 D T (F x)).mpr hx), hInt, ?_⟩
  rw [hEqual]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  have hm := reservedRankAppendV4_preserving D (reservedAddressShapeV4 b).rankCount (reservedAddressShapeV4 c).rankCount
  rw [← hm.integral_comp (reservedRankAppendV4 _ _).measurableEmbedding]
  simp only [ reservedAddressPairChartV4, MeasurableEquiv.symm_apply_apply, G]

def reservedBranchRankPayoffV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (F : AddressChoice v → ℝ → ℝ) (x : AddressChoice v) (w : ℝ) : ℝ :=
  if w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T x).2 < freeQuantile D w then F x w else 0

def reservedAddressBranchChartV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (b : ReservedAddressIndexV4 v) (F : AddressChoice v → ℝ → ℝ)
    (w : Fin ((reservedAddressShapeV4 b).rankCount + 1) → ℝ) : ℝ :=
  let z := (reservedRankAppendV4 (reservedAddressShapeV4 b).rankCount 1).symm w
  reservedAddressChartV4 D T b (fun x => reservedBranchRankPayoffV4 D T F x (z.2 0)) z.1

theorem reservedAddressBranchChartV4_append (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (b : ReservedAddressIndexV4 v) (F : AddressChoice v → ℝ → ℝ)
    (u : Fin (reservedAddressShapeV4 b).rankCount → ℝ) (w : Fin 1 → ℝ) :
    reservedAddressBranchChartV4 D T b F (Fin.append u w) =
      let x := reservedAddressReadV4 b u
      if w 0 ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T x).2 < freeQuantile D (w 0)
      then addressCoefficient D T x * F x (w 0) else 0 := by
  rw [← reservedRankAppendV4_apply]
  simp only [reservedAddressBranchChartV4, MeasurableEquiv.symm_apply_apply, reservedAddressChartV4,
    reservedBranchRankPayoffV4, mul_ite, mul_zero]

theorem reservedAddressBranchIntegral_eq_chartsV4 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (F : AddressChoice v → ℝ → ℝ)
    (hF : ∀ b : ReservedAddressIndexV4 v, Integrable (reservedAddressBranchChartV4 D T b F)
      (reservedRankLawV4 D ((reservedAddressShapeV4 b).rankCount + 1))) :
    let ω := addressRankMeasure D T
    let ν := fun x : AddressChoice v => (freeRanks D.s).restrict {w | (choiceAddress D T x).2 < freeQuantile D w}
    (∀ᵐ x ∂ω, Integrable (F x) (ν x)) ∧ Integrable (fun x => ∫ w, F x w ∂ν x) ω ∧
      (∫ x, (∫ w, F x w ∂ν x) ∂ω) = ∑ b : ReservedAddressIndexV4 v,
        ∫ w, reservedAddressBranchChartV4 D T b F w ∂reservedRankLawV4 D ((reservedAddressShapeV4 b).rankCount + 1) := by
  let G := fun (_ : Unit) x (w : Fin 1 → ℝ) => reservedBranchRankPayoffV4 D T F x (w 0)
  let S := fun x : AddressChoice v => {w | (choiceAddress D T x).2 < freeQuantile D w}
  let ν := fun x => (freeRanks D.s).restrict (S x)
  have hS x : MeasurableSet (S x) := measurableSet_lt measurable_const
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  have hMask x : (S x).indicator (F x) =ᵐ[freeRanks D.s] reservedBranchRankPayoffV4 D T F x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioo 0 (1-D.s)) measurableSet_Ioo] with w hw
    simp [S, reservedBranchRankPayoffV4, hw, Set.indicator]
  have hProduct b j : Integrable (fun z => reservedAddressChartV4 D T b (fun x => G j x z.2) z.1)
      ((reservedRankLawV4 D (reservedAddressShapeV4 b).rankCount).prod (reservedRankLawV4 D 1)) := by
    have h := (reservedRankAppendV4_preserving D _ _).integrable_comp (hF b).aestronglyMeasurable |>.mpr (hF b)
    simpa only [Function.comp_def, reservedAddressBranchChartV4, MeasurableEquiv.symm_apply_apply, G] using h
  have hInner x (_ : ∀ j, Integrable (G j x) (reservedRankLawV4 D 1)) :
      (∫ w, F x w ∂ν x) = ∑ j : Unit, ∫ w, G j x w ∂reservedRankLawV4 D 1 := by
    simp only [Fintype.sum_unique, G]
    rw [reservedRankIntegral_oneV4 D, ← integral_congr_ae (hMask x), integral_indicator (hS x)]
  obtain ⟨hAE, hInt, hEqual⟩ := addressRank_nested_products T (fun _ : Unit => 1) G _ hProduct hInner
  refine ⟨?_, hInt, ?_⟩
  · filter_upwards [hAE] with x hx
    apply (integrable_indicator_iff (hS x)).mp
    exact ((reservedRankIntegrable_oneV4 D _).mp (hx ())).congr (hMask x).symm
  · rw [hEqual]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Fintype.sum_unique]
    have hm := reservedRankAppendV4_preserving D (reservedAddressShapeV4 b).rankCount 1
    rw [← hm.integral_comp (reservedRankAppendV4 _ _).measurableEmbedding]
    simp only [ reservedAddressBranchChartV4, MeasurableEquiv.symm_apply_apply, G]

end SKUpper
