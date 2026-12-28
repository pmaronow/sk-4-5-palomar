module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Statements.II.BandThermalTrace
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Route.MixedExteriorScheduledPrice
public import SKUpper.Assemblies.III.SingleForkMixedPriceV4
public import SKUpper.Route.MixedRankPhysical
public import SKUpper.Assemblies.VI.ReservedSelectedIntactStemV1
public import SKUpper.Route.BothFreshDemo
public import SKUpper.Assemblies.III.SingleForkMixedPartsV4
public import SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.Assemblies.III.SingleForkMixedPartsV4
import SKUpper.Assemblies.VI.ReservedAddressRankIntegralV4
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4
import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
import all SKUpper.Assemblies.VI.ReservedCanonicalMarkGeometryV11
import all SKUpper.Assemblies.VI.ReservedCanonicalMarkListsV11
import all SKUpper.Joint.ContractedMeets
import all SKUpper.W.K_III_9_6_752e9b4ac08e.Main
import SKUpper.Assemblies.VI.ReservedClassScalarScheduleV5

noncomputable section

open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper QuantitativeFollowup Set
open scoped Classical ENNReal BigOperators

namespace SKUpper

private theorem singleFork_twoThermals_le
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (hρ : 0 < D.ρ) (A : ConnectedAppends D 2) (u : A.FirstChoice) (v : A.SecondChoice u) :
    let X := A.summand u v
    |singleForkPartMomentV4 D X .bothThermal| ≤
      Real.sqrt (physicalThermalSquare D (pairMeet X.history.original X.first)) *
        Real.sqrt (physicalThermalSquare D (pairMeet X.history.original X.second)) := by
  let X := A.summand u v
  let G := X.history.original
  let μ := physicalSummandLaw D X 0 1
  let U : ObservedTreeSample D.N X.arity 3 → ℝ := fun y =>
    physicalPairPart D G X.first y.1 y.2.1 (y.2.2 1) .thermal
  let V : ObservedTreeSample D.N X.arity 3 → ℝ := fun y =>
    physicalPairPart D G X.second y.1 y.2.1 (y.2.2 2) .thermal
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _
    ((Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  have hLp (ab : Fin X.arity × Fin X.arity) (j : Fin 3) :
      MemLp (fun y : ObservedTreeSample D.N X.arity 3 =>
        physicalPairPart D G ab y.1 y.2.1 (y.2.2 j) .thermal) 2 μ :=
    (memLp_const (2 : ℝ)).mono' (measurable_physicalPairPart D G ab j .thermal).aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_physicalPairPart_le D G ab y.1 y.2.1 (y.2.2 j) .thermal)
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := U) (g := V)
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (by simpa using hLp X.first 1) (by simpa using hLp X.second 2)
  have hne₁ : X.first.1 ≠ X.first.2 :=
    fun h => (u.apply A.first).distinct ((v.apply (A.second u)).keep.spin_injective h)
  have hne₂ : X.second.1 ≠ X.second.2 := (v.apply (A.second u)).distinct
  have hU : (∫ y, U y ^ 2 ∂μ) = physicalThermalSquare D (pairMeet G X.first) :=
    physicalSummand_thermalSquare_eqV6 domain hρ X 0 1 1 hne₁
  have hV : (∫ y, V y ^ 2 ∂μ) = physicalThermalSquare D (pairMeet G X.second) :=
    physicalSummand_thermalSquare_eqV6 domain hρ X 0 1 2 hne₂
  simp only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.rpow_two, sq_abs, hU, hV] at hCS
  change |∫ y, U y * V y ∂μ| ≤ _
  exact abs_integral_le_integral_abs.trans (by simpa only [abs_mul] using hCS)

private def reciprocalRank (s w : ℝ) : ℝ := (s + max w 0)⁻¹

private theorem reciprocalRank_nonneg {s : ℝ} (hs : 0 < s) (w : ℝ) :
    0 ≤ reciprocalRank s w :=
  inv_nonneg.mpr (add_nonneg hs.le (le_max_right _ _))

private theorem reciprocalRank_integrable (D : Trial) :
    Integrable (reciprocalRank D.s) (freeRanks D.s) := by
  let _ := Marked.freeRanks_finite D
  refine (integrable_const D.s⁻¹).mono' (show Measurable (reciprocalRank D.s) from
    (measurable_const.add (measurable_id.max measurable_const)).inv).aestronglyMeasurable ?_
  exact .of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (reciprocalRank_nonneg D.floorRange.1 w)]
    exact inv_anti₀ D.floorRange.1 (le_add_of_nonneg_right (le_max_right _ _))

private theorem reciprocalRank_integral_le (D : Trial) (hs : (D.N : ℝ)⁻¹ ≤ D.s) :
    (∫ w, reciprocalRank D.s w ∂freeRanks D.s) ≤ logSize D.N := by
  have hs1 : D.s ≤ 1 := D.floorRange.2.trans (by norm_num)
  have he :
      (∫ w, reciprocalRank D.s w ∂freeRanks D.s) =
        ∫ w in (0 : ℝ)..(1 - D.s), (D.s + w)⁻¹ := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hs1), integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioo 0 (1 - D.s))
      measurableSet_Ioo] with w hw
    rw [reciprocalRank, max_eq_left hw.1.le]
  have hLog :
      (∫ w in (0 : ℝ)..(1 - D.s), (D.s + w)⁻¹) = Real.log D.s⁻¹ := by
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹), add_zero,
      show D.s + (1 - D.s) = 1 by ring,
      integral_inv_of_pos D.floorRange.1 zero_lt_one, one_div]
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hInv : D.s⁻¹ ≤ (D.N : ℝ) := (inv_anti₀ (inv_pos.mpr hN) hs).trans_eq (inv_inv _)
  rw [he, hLog]
  have h := Real.log_le_log (inv_pos.mpr D.floorRange.1) (hInv.trans
    (show (D.N : ℝ) ≤ 2 + D.N by linarith))
  unfold logSize
  linarith

private theorem reciprocalCDF_le_rank (D : Trial) {w : ℝ} (hw : w ∈ Ioo 0 (1 - D.s)) :
    (cdf D (freeQuantile D w))⁻¹ ≤ reciprocalRank D.s w := by
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have h := parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hw
  rw [reciprocalRank, max_eq_left hw.1.le]
  exact inv_anti₀ (add_pos D.floorRange.1 hw.1) h

private theorem reciprocalCDF_thermal_bound (D : Trial) {B : ℝ}
    (hB : 0 ≤ B) {q : Level} (h : physicalThermalSquare D q ≤ B / cdf D q ^ 2) :
    Real.sqrt (physicalThermalSquare D q) ≤ Real.sqrt B * (cdf D q)⁻¹ := by
  have hc := (scalarFloor_cdf_lower D.profile.property q.property.1)
  change D.s ≤ cdf D q at hc
  have hpos := D.floorRange.1.trans_le hc
  rw [← div_eq_mul_inv, ← Real.sqrt_sq hpos.le, ← Real.sqrt_div hB]
  exact Real.sqrt_le_sqrt h

private theorem bothThermalTest_le_rank
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (A : ConnectedAppends D 2) (q : Level) (u : A.FirstChoice) (v : A.SecondChoice u)
    {B : ℝ} (hB : 0 ≤ B)
    (hthermal : ∀ r ∈ freeSupport D, physicalThermalSquare D r ≤ B / cdf D r ^ 2)
    (hq : q ∈ freeSupport D)
    (hselected : let X := A.summand u v
      ¬(singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X) →
      ∃ w ∈ u.creationRanks ++ v.creationRanks,
        w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w ∈ freeSupport D ∧
        ((pairMeet X.history.original X.first = q ∧
          pairMeet X.history.original X.second = freeQuantile D w) ∨
         (pairMeet X.history.original X.second = q ∧
          pairMeet X.history.original X.first = freeQuantile D w))) :
    |singleForkMixedPartTestV4 A q .bothThermal u v| ≤
      (6 * B * (cdf D q)⁻¹) *
        ((u.creationRanks ++ v.creationRanks).map (reciprocalRank D.s)).sum := by
  let X := A.summand u v
  let L := (u.creationRanks ++ v.creationRanks).map (reciprocalRank D.s)
  have hCdf := (scalarFloor_cdf_lower D.profile.property q.property.1)
  change D.s ≤ cdf D q at hCdf
  have hCdf₀ : 0 ≤ cdf D q := D.floorRange.1.le.trans hCdf
  have hnonneg : ∀ a ∈ L, 0 ≤ a := by
    intro a ha
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    exact reciprocalRank_nonneg D.floorRange.1 w
  have hs : |scalarSourceCumulant D X 0 1| ≤ 6 := by
    simpa only [mul_one] using scalar_cumulant_abs_le_of_odd_blocks D clock mass X 0 1
      1 zero_le_one (fun i => scalar_moment_abs_le_one D clock mass X 0 1 {i})
      (scalar_moment_abs_le_one D clock mass X 0 1 {0, 1, 2})
  unfold singleForkMixedPartTestV4
  change |if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0
      else scalarSourceCumulant D X 0 1 * singleForkPartMomentV4 D X .bothThermal| ≤
    (6 * B * (cdf D q)⁻¹) * L.sum
  split_ifs with hm
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (List.sum_nonneg hnonneg)
  rw [abs_mul]
  obtain ⟨w, hw, hwr, hws, hmeet⟩ := hselected hm
  have hp := singleFork_twoThermals_le domain clock.1.1 A u v
  change |singleForkPartMomentV4 D X .bothThermal| ≤ _ at hp
  have hQ := reciprocalCDF_thermal_bound D hB (hthermal q hq)
  have hW := (reciprocalCDF_thermal_bound D hB (hthermal _ hws)).trans
    (mul_le_mul_of_nonneg_left (reciprocalCDF_le_rank D hwr) (Real.sqrt_nonneg _))
  have hprod : |singleForkPartMomentV4 D X .bothThermal| ≤
      Real.sqrt (physicalThermalSquare D q) * Real.sqrt (physicalThermalSquare D (freeQuantile D w)) := by
    rcases hmeet with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · rwa [h₁, h₂] at hp
    · rw [h₁, h₂, mul_comm] at hp
      exact hp
  calc
    _ ≤ 6 * ((Real.sqrt B * (cdf D q)⁻¹) * (Real.sqrt B * reciprocalRank D.s w)) :=
      mul_le_mul hs (hprod.trans (mul_le_mul hQ hW (Real.sqrt_nonneg _) (by positivity)))
        (abs_nonneg _) (by norm_num)
    _ = 6 * (Real.sqrt B)^2 * (cdf D q)⁻¹ * reciprocalRank D.s w := by ring
    _ = (6 * B * (cdf D q)⁻¹) * reciprocalRank D.s w := by rw [Real.sq_sqrt hB]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (List.single_le_sum hnonneg (reciprocalRank D.s w) (List.mem_map_of_mem hw)) (by positivity)

private def rankOfAddress {n : ℕ} (g : ℝ → ℝ) : AddressChoice n → ℝ
  | .inl _ => 0
  | .inr a => g a.2

private theorem rankOfAddress_nonneg {n : ℕ} {g : ℝ → ℝ} (hn : ∀ w, 0 ≤ g w)
    (a : AddressChoice n) : 0 ≤ rankOfAddress g a := by
  cases a <;> simp [rankOfAddress, hn]

private theorem rankOfAddress_integral {D : Trial} {n k : ℕ} (T : MarkedSkeleton n k)
    {g : ℝ → ℝ} (hg : Integrable g (freeRanks D.s)) (hn : ∀ w, 0 ≤ g w) :
    Integrable (rankOfAddress g) (addressRankMeasure D T) ∧
    (∫ a, rankOfAddress g a ∂addressRankMeasure D T) ≤
      (n + 1 : ℝ) * ∫ w, g w ∂freeRanks D.s := by
  have hInt : Integrable (rankOfAddress g) (addressRankMeasure D T) := by
    rw [integrable_addressRankMeasure_iff_fibersV4]
    intro i
    have he : (fun w => addressCoefficient D T (.inr (i,w)) * rankOfAddress g (.inr (i,w))) =
        {w | legalChoice D T (.inr (i,w))}.indicator g := by
      funext w
      by_cases hw : legalChoice D T (.inr (i,w)) <;> simp [addressCoefficient, rankOfAddress, hw]
    rw [he]
    refine hg.indicator ?_
    change MeasurableSet (Ioo 0 (1-D.s) ∩ {w | legalAddress T (i, freeQuantile D w)})
    exact measurableSet_Ioo.inter (reservedLegalRankFiber_measurableV4 D T i)
  refine ⟨hInt, ?_⟩
  rw [integral_addressRankMeasure_eq_fibersV4 D T _ hInt]
  simp only [rankOfAddress, mul_zero, zero_add]
  calc
    _ ≤ ∑ _i : Fin (n+1), ∫ w, g w ∂freeRanks D.s :=
      Finset.sum_le_sum fun _ _ => integral_mono_measure Measure.restrict_le_self (.of_forall hn) hg
    _ = _ := by simp [nsmul_eq_mul]

private def sumRankWeights {n k : ℕ} (g : ℝ → ℝ) (u : WithinMove n k) : ℝ :=
  (u.creationRanks.map g).sum

private theorem sumRankWeights_nonneg {n k : ℕ} {g : ℝ → ℝ} (hn : ∀ w, 0 ≤ g w)
    (u : WithinMove n k) : 0 ≤ sumRankWeights g u :=
  List.sum_nonneg fun _ hx => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    exact hn r

private theorem sumRankWeights_smul {n k : ℕ} (t : ℝ) (g : ℝ → ℝ) (u : WithinMove n k) :
    sumRankWeights (fun w => t * g w) u = t * sumRankWeights g u := by
  unfold sumRankWeights
  induction u.creationRanks with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

private theorem abs_integral_le_affine {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f w : Ω → ℝ} {b : ℝ}
    (hw : Integrable w μ) (h : ∀ᵐ x ∂μ, |f x| ≤ b + w x) :
    |∫ x, f x ∂μ| ≤ b * μ.real univ + ∫ x, w x ∂μ := by
  have hh := norm_integral_le_of_norm_le (f := f) ((integrable_const b).add hw)
    (h.mono fun _ hx => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hx)
  rwa [Real.norm_eq_abs, integral_add' (integrable_const b) hw, integral_const, smul_eq_mul,
    mul_comm (μ.real univ) b] at hh

set_option maxHeartbeats 650000 in
private theorem withinMove_abs_le_rankWeights {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) (hk' : k ≤ 4) (hv : H.vertices + 1 ≤ 10)
    {g : ℝ → ℝ} (hg : Integrable g (freeRanks D.s)) (hn : ∀ r, 0 ≤ g r)
    {F : WithinMove H.vertices k → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hF : ReservedWithinMoveAEV6 D H fun u => |F u| ≤ b + sumRankWeights g u) :
    |withinMoveIntegral (D := D) H F| ≤ 200 * (b + ∫ w, g w ∂freeRanks D.s) := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  let R := rankOfAddress (n := H.vertices) g
  let I := ∫ a, R a ∂ω
  let J := ∫ w, g w ∂ν
  have hI : 0 ≤ I := integral_nonneg (rankOfAddress_nonneg hn)
  have hJ : 0 ≤ J := integral_nonneg hn
  obtain ⟨hRi, hRb⟩ := rankOfAddress_integral H.skeleton hg hn
  have hRint : Integrable R ω := hRi
  have hIle : I ≤ 10 * J := hRb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hJ)
  have hω : ω.real univ ≤ 4 := (Marked.addressRankMeasure_real_univ_le D H.skeleton hk).trans
    (by exact_mod_cast hk')
  have hν : ν.real univ ≤ 1 := Marked.freeRanks_real_univ_le D
  have hcount : (k : ℝ) ≤ 4 := by exact_mod_cast hk'
  have hs (a : AddressChoice H.vertices) : ((choiceRanks a).map g).sum = R a := by
    cases a <;> simp [choiceRanks, R, rankOfAddress]
  obtain ⟨ho, hof, hseparate, hsame, hbranch⟩ := hF
  have hSingle {f : AddressChoice H.vertices → ℝ} {c : ℝ} (hc : 0 ≤ c)
      (hf : ∀ᵐ a ∂ω, |f a| ≤ c + R a) : |∫ a, f a ∂ω| ≤ 4 * c + I := by
    refine (abs_integral_le_affine hRint hf).trans ?_
    rw [mul_comm (4 : ℝ) c]
    exact add_le_add (mul_le_mul_of_nonneg_left hω hc) le_rfl
  let old (i j : Fin k) := if hij : i ≠ j then F (.oldPair i j hij) else 0
  have hOld : |∑ i, ∑ j, old i j| ≤ 16 * b := by
    have hEach (i j : Fin k) : |old i j| ≤ b := by
      by_cases hij : i = j
      · simpa [old, hij] using hb
      · simpa [old, hij, sumRankWeights, WithinMove.creationRanks] using ho i j hij
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, (k : ℝ) * b := Finset.sum_le_sum fun i _ => by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum (fun j _ => hEach i j) : (∑ j : Fin k, |old i j|) ≤ ∑ _j : Fin k, b)
      _ = (k : ℝ) * ((k : ℝ) * b) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ hb
        calc
          _ ≤ (4 : ℝ) * 4 := mul_le_mul hcount hcount (Nat.cast_nonneg _) (by norm_num)
          _ = 16 := by norm_num
  have hOF : |2 * (∑ i : Fin k, ∫ a, F (.oldFresh i a) ∂ω)| ≤ 8 * (4 * b + I) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hi (i : Fin k) : |∫ a, F (.oldFresh i a) ∂ω| ≤ 4 * b + I :=
      hSingle hb (by simpa only [sumRankWeights, WithinMove.creationRanks, hs] using hof i)
    calc
      _ ≤ 2 * (∑ _i : Fin k, (4 * b + I)) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hi i)) (by norm_num)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h := mul_le_mul_of_nonneg_right hcount (show 0 ≤ 4*b + I by positivity)
        linarith
  have hSep : |∫ a, (∫ z, F (.separate a z) ∂ω) ∂ω| ≤ 16 * b + 8 * I := by
    have hTight : ∀ᵐ a ∂ω, |∫ z, F (.separate a z) ∂ω| ≤ (4*b + I) + 4*R a := by
      filter_upwards [hseparate] with a ha
      have h := hSingle (add_nonneg hb (rankOfAddress_nonneg hn a)) (f := fun z => F (.separate a z))
        (ha.mono fun z hz => by
          simpa only [sumRankWeights, WithinMove.creationRanks, List.map_append, List.sum_append, hs,
            add_assoc] using hz)
      linarith
    have ht := abs_integral_le_affine (hRint.const_mul 4) hTight
    rw [integral_const_mul] at ht
    exact ht.trans (by linarith [mul_le_mul_of_nonneg_left hω (show 0 ≤ 4*b+I by positivity)])
  have hSame : |∫ a, cdf D (choiceAddress D H.skeleton a).2 * F (.same a) ∂ω| ≤ 4*b + I := by
    apply hSingle hb
    filter_upwards [hsame] with a ha
    rw [abs_mul, abs_of_nonneg (show 0 ≤ cdf D (choiceAddress D H.skeleton a).2 from
      Paper.parisiCDF_nonneg _ _)]
    by_cases hc : cdf D (choiceAddress D H.skeleton a).2 = 0
    · rw [hc, zero_mul]
      exact add_nonneg hb (rankOfAddress_nonneg hn a)
    refine (mul_le_of_le_one_left (abs_nonneg _) (Paper.parisiCDF_le_one _ _)).trans ?_
    simpa only [sumRankWeights, WithinMove.creationRanks, hs] using ha hc
  have hBranch : |∫ a, (∫ w in {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w},
      F (.branch a w) ∂ν) ∂ω| ≤ 4*(b+J) + I := by
    apply hSingle (add_nonneg hb hJ)
    filter_upwards [hbranch] with a ha
    let W := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
    have hnW : (ν.restrict W).real univ ≤ 1 := by
      rw [measureReal_restrict_apply_univ]
      exact (measureReal_mono (subset_univ _)).trans hν
    have hBound : ∀ᵐ w ∂ν.restrict W, |F (.branch a w)| ≤ (b + R a) + g w := by
      filter_upwards [ha] with w hw
      simpa only [sumRankWeights, WithinMove.creationRanks, List.map_append, List.sum_append, hs,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using hw
    have h := abs_integral_le_affine (hg.mono_measure Measure.restrict_le_self) hBound
    have hG := integral_mono_measure (μ := ν.restrict W) Measure.restrict_le_self (.of_forall hn) hg
    have hB := mul_le_of_le_one_right (add_nonneg hb (rankOfAddress_nonneg hn a)) hnW
    linarith
  have hOldEval (i j : Fin k) : (if i = j then 0 else if h : i ≠ j then F (.oldPair i j h) else 0) =
      old i j := by
    by_cases h : i = j <;> simp [old, h]
  simp only [withinMoveIntegral, rankedSourceEvaluation, integral_zero, mul_zero, add_zero, hOldEval]
  apply (triangle_five _ _ _ _ _).trans
  linarith only [hOld, hOF, hSep, hSame, hBranch, hIle, hb, hJ]

private def nativeFieldPathsLocal : {d : ℕ} → FiniteTerminalGenealogy d → List (List FieldStep)
  | _, .leaf => [[]]
  | _, .advance T => [] :: (nativeFieldPathsLocal T).map (.advance :: ·)
  | _, .fork T U => [] :: ((nativeFieldPathsLocal T).map (.left :: ·) ++ (nativeFieldPathsLocal U).map (.right :: ·))

private theorem fieldPath_memLocal {d : ℕ} (T : FiniteTerminalGenealogy d) (p : List FieldStep) {j : ℕ}
    (h : fieldNodeDepth T p = some j) : p ∈ nativeFieldPathsLocal T := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => simp [nativeFieldPathsLocal]
    | cons head tail => cases head <;> simp [fieldNodeDepth] at h
  | advance T ih =>
    cases p with
    | nil => simp [nativeFieldPathsLocal]
    | cons head tail =>
      cases head <;> simp [fieldNodeDepth] at h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨tail, ih tail h, rfl⟩)
  | fork T U ihT ihU =>
    cases p with
    | nil => simp [nativeFieldPathsLocal]
    | cons head tail =>
      cases head <;> simp [fieldNodeDepth] at h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨tail, ihT tail h, rfl⟩))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map.mpr ⟨tail, ihU tail h, rfl⟩))

private theorem appendVertexCard_leLocal {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (attachments : List (TreeAddress H.vertices)) (extra : List (Fin (A.after.vertices+1)))
    (h : OnlyAppendVertices A attachments extra) :
    A.after.vertices+1 ≤ H.vertices+1 + attachments.length + extra.length := by
  let old := Finset.univ.image A.keep.vertex
  let insertions := (attachments.map fun b => (A.keep.point b).1).toFinset
  let new := extra.toFinset
  have cover : (Finset.univ : Finset (Fin (A.after.vertices + 1))) ⊆ old ∪ insertions ∪ new := by
    intro i _
    rcases h i with ⟨j,e⟩ | ⟨b,hb,e⟩ | he
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,e⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨b,hb,congrArg Prod.fst e⟩)))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr he)
  have ho : old.card ≤ H.vertices+1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin (H.vertices+1)))) (f := A.keep.vertex))
  have hi : insertions.card ≤ attachments.length := by
    simpa only [List.length_map] using (List.toFinset_card_le (attachments.map (fun b => (A.keep.point b).1)))
  have hn : new.card ≤ extra.length := extra.toFinset_card_le
  have hcard := Finset.card_le_card cover
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans ((Finset.card_union_le _ _).trans
    (add_le_add ((Finset.card_union_le _ _).trans (add_le_add ho hi)) hn))

private theorem legalAppendVertex_leLocal {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geometry : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : ReservedMoveLegalV4 D H u) : (u.apply A).after.vertices+1 ≤ H.vertices+1 + 4 := by
  cases u with
  | oldPair i j hij =>
    have hm := appendVertexCard_leLocal _ _ _ (geometry.1 i j hij).2.2.1
    simp only [List.length_nil,add_zero] at hm
    exact hm.trans (Nat.le_add_right _ _)
  | oldFresh i b =>
    obtain ⟨v, _, _, _, hV, _⟩ := geometry.2.1 i b hu
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_singleton] at hm
    simp only [WithinMove.apply]
    omega
  | separate b c =>
    obtain ⟨v,w, _, _, _, _, _, hV, _⟩ := geometry.2.2.1 b c hu.1 hu.2
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega
  | same b =>
    obtain ⟨v, _, _, _, _, hV, _⟩ := geometry.2.2.2.1 b hu
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega
  | branch b w =>
    obtain ⟨v,z, _, _, _, _, _, _, _, _, hV, _⟩ := geometry.2.2.2.2.1 b w hu.1 hu.2.1 hu.2.2
    have hm := appendVertexCard_leLocal _ _ _ hV
    simp only [List.length_cons,List.length_nil] at hm
    simp only [WithinMove.apply]
    omega

private theorem singleForkBase_vertex_bound {q : Level} {H : HistoryTree 2}
    (h : IsSingleForkOriginal q H.original) : H.vertices + 1 ≤ 6 := by
  let paths := (nativeFieldPathsLocal H.original.tree).toFinset
  have onto : Function.Surjective (fun u : paths => (H.contraction.point u).1) := by
    intro i
    obtain ⟨p, j, hp, e⟩ := H.contraction.onto i
    exact ⟨⟨p, List.mem_toFinset.mpr (fieldPath_memLocal _ p hp)⟩, congrArg Prod.fst e⟩
  have n : H.vertices + 1 ≤ paths.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_surjective _ onto
  obtain ⟨hs, e⟩ := h
  have eq := congrArg (fun G : OriginalTree 2 => (nativeFieldPathsLocal G.tree).length) e
  have len : (nativeFieldPathsLocal H.original.tree).length ≤ 6 := by
    rw [eq]
    change (nativeFieldPathsLocal singleForkTree).length ≤ 6
    decide
  exact n.trans ((List.toFinset_card_le _).trans len)

private theorem append_integral_rank_bound {D : Trial} {q : Level}
    (A : singleForkAppendsChoice D q)
    {g : ℝ → ℝ} (hg : Integrable g (freeRanks D.s)) (hn : ∀ w, 0 ≤ g w)
    (F : (u : A.val.FirstChoice) → A.val.SecondChoice u → ℝ)
    (hF : ReservedWithinMoveAEV6 D A.val.base fun u =>
      ReservedWithinMoveAEV6 D (u.apply A.val.first).after fun v =>
        |F u v| ≤ sumRankWeights g u + sumRankWeights g v) :
    |A.val.integral F| ≤ 80000 * (∫ w, g w ∂freeRanks D.s) := by
  let J := ∫ w, g w ∂freeRanks D.s
  have hJ : 0 ≤ J := integral_nonneg hn
  have h₀ := singleForkBase_vertex_bound A.property.1
  have hGeom := reservedWithinMove_ae_legalV9 D A.val.base (by decide)
  have hi (u : A.val.FirstChoice) (hu : ReservedMoveLegalV4 D A.val.base u)
      (hBound : ReservedWithinMoveAEV6 D (u.apply A.val.first).after fun v =>
        |F u v| ≤ sumRankWeights g u + sumRankWeights g v) :
      |withinMoveIntegral (D := D) (u.apply A.val.first).after (F u)| ≤
        200 * J + sumRankWeights (fun w => 200 * g w) u := by
    let U := u.apply A.val.first
    have hv := (legalAppendVertex_leLocal A.val.first A.val.firstGeometry u hu).trans (by omega : A.val.base.vertices+1+4 ≤ 10)
    have hk := Marked.addressedAppend_arity_bounds U
    have hB := withinMove_abs_le_rankWeights U.after (by omega) (by omega) hv hg hn
      (sumRankWeights_nonneg hn u) hBound
    rw [sumRankWeights_smul]
    linarith
  have hOuter : ReservedWithinMoveAEV6 D A.val.base fun u =>
      |withinMoveIntegral (D := D) (u.apply A.val.first).after (F u)| ≤
        200 * J + sumRankWeights (fun w => 200 * g w) u := by
    exact hGeom.of_and hF hi
  have h := withinMove_abs_le_rankWeights A.val.base (by decide) (by decide) (by omega)
    (hg.const_mul 200) (fun r => mul_nonneg (by norm_num) (hn r)) (by positivity : 0 ≤ 200 * J) hOuter
  rw [integral_const_mul] at h
  exact h.trans_eq (by unfold J; ring)

private def HasSingleTrunk {n k : ℕ} (T : MarkedSkeleton n k) : Prop :=
  ∃ c, c ≠ 0 ∧ T.parent c = 0 ∧ ∀ i, i ≠ 0 → onAncestry T c i

private theorem rootChild_ancestor {n k : ℕ} (T : MarkedSkeleton n k) (i : Fin (n+1))
    (hi : i ≠ 0) : ∃ c, c ≠ 0 ∧ T.parent c = 0 ∧ onAncestry T c i := by
  have h : ∀ a : ℕ, ∀ j : Fin (n+1), j.val = a → j ≠ 0 →
      ∃ c, c ≠ 0 ∧ T.parent c = 0 ∧ onAncestry T c j := by
    intro a
    induction a using Nat.strong_induction_on with
    | h m ih =>
      intro j hj hne
      by_cases hp : T.parent j = 0
      · exact ⟨j, hne, hp, ancestry_refl T j⟩
      · have hlt : (T.parent j).val < m := hj ▸ (T.parentEarlier j hne).1
        obtain ⟨c, hc, hroot, ha⟩ := ih _ hlt _ rfl hp
        exact ⟨c, hc, hroot, ancestry_trans ha (ancestry_parent T j)⟩
  exact h _ _ rfl hi

private theorem rootChild_of_common_descendant {n k : ℕ} {T : MarkedSkeleton n k}
    {c i j : Fin (n+1)} (hc : T.parent c = 0) (hi : i ≠ 0)
    (hac : onAncestry T c j) (hai : onAncestry T i j) : onAncestry T c i := by
  rcases ancestry_comparable hac hai with h | h
  · exact h
  · by_cases he : i = c
    · rw [he]; exact ancestry_refl T _
    · have hz := ancestry_to_parent h he
      rw [hc] at hz
      obtain ⟨n, _, hn⟩ := hz
      rw [ascend_zero] at hn
      exact (hi hn.symm).elim

private theorem trunk_root_degree {n k : ℕ} {T : MarkedSkeleton n k}
    (h : HasSingleTrunk T) : outgoingCount T 0 = 1 := by
  obtain ⟨c, hc, hpc, ha⟩ := h
  have hchildren : Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = (0 : Fin (n+1))) = {c} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hp⟩
      by_contra hne
      have hx := ancestry_to_parent (ha j hj) (fun e => hne e.symm)
      rw [hp] at hx
      obtain ⟨n, _, hn⟩ := hx
      rw [ascend_zero] at hn
      exact hc hn.symm
    · rintro rfl
      exact ⟨hc, hpc⟩
  have ht : ∀ a : Fin k, T.terminal a ≠ 0 := by
    intro a h
    have ht := T.ends a
    rw [h, T.rootLevel] at ht
    exact zero_ne_one ht
  simp [outgoingCount, hchildren, ht]

private theorem injective_terminal_degree {n k : ℕ} {T : MarkedSkeleton n k}
    (ht : Function.Injective T.terminal) {i : Fin (n+1)} (hi : T.level i = 1) :
    outgoingCount T i = 1 := by
  obtain ⟨a, ha⟩ := T.occupied i hi
  have hchildren : Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hne, hp⟩ := (Finset.mem_filter.mp hj).2
    have h := (T.parentEarlier j hne).2
    rw [hp, hi] at h
    exact (not_lt_of_ge (T.level j).property.2) h
  have hterm : Finset.univ.filter (fun j => T.terminal j = i) = {a} := by
    ext b
    simp [← ha, ht.eq_iff]
  simp [outgoingCount, hchildren, hterm]

private theorem testedVertex_ancestors {k : ℕ} (H : HistoryTree k) (i j : Fin k) :
    onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal i) ∧
      onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal j) := by
  have hl := testedVertex_ancestryV11 H i j
  obtain ⟨s, hs⟩ := (Subdivision.commonFieldPath_geometryV7 H.original.tree (H.original.labels i)
    (H.original.labels j)).2.2
  have h := contractionAncestry H.contraction _ s
    (hs.symm ▸ Marked.fieldNodeDepth_terminalNode H.original.tree (H.original.labels j))
  rw [hs, H.contraction.terminals] at h
  exact ⟨hl, h⟩

private theorem pairMeet_mem_interior {k : ℕ} (H : HistoryTree k)
    (hs : HasSingleTrunk H.skeleton) (ht : Function.Injective H.skeleton.terminal)
    (i j : Fin k) (hij : i ≠ j) : pairMeet H.original (i,j) ∈ physicalInterior := by
  obtain ⟨c, hc, _, hAnc⟩ := hs
  have hne (a : Fin k) : H.skeleton.terminal a ≠ 0 := by
    intro ha
    have h := H.skeleton.ends a
    rw [ha, H.skeleton.rootLevel] at h
    exact zero_ne_one h
  have hcpos : (0 : Level) < H.skeleton.level c := level_ne_zero hc
  have hMeet : 0 < pairMeet H.original (i,j) := by
    change 0 < meetLevel H.original.level (H.original.labels i) (H.original.labels j)
    rw [sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ i j]
    unfold addressMeet
    split
    · rw [min_self]; exact zero_lt_one
    split
    · exact zero_lt_one
    split
    · exact zero_lt_one
    let common : Set ℝ := {r | ∃ a, onAncestry H.skeleton a (H.skeleton.terminal i) ∧
      onAncestry H.skeleton a (H.skeleton.terminal j) ∧ r = (H.skeleton.level a : ℝ)}
    have hm : (H.skeleton.level c : ℝ) ∈ common := ⟨c, hAnc _ (hne i), hAnc _ (hne j), rfl⟩
    have hTop : ∀ x ∈ common, x ≤ (1 : ℝ) := by
      rintro _ ⟨a, _, _, rfl⟩
      exact (H.skeleton.level a).property.2
    have hs := le_csSup (show BddAbove common from ⟨1, hTop⟩) hm
    change 0 < projIcc 0 1 (by norm_num) (sSup common)
    rw [projIcc_of_mem _ ⟨(H.skeleton.level c).property.1.trans hs, csSup_le ⟨_, hm⟩ hTop⟩]
    exact (show (0 : ℝ) < (H.skeleton.level c : ℝ) from hcpos).trans_le hs
  refine ⟨hMeet, ?_⟩
  have hLvl := testedVertex_hasLevelV11 H i j
  obtain ⟨hi, hj⟩ := testedVertex_ancestors H i j
  apply lt_of_le_of_ne (pairMeet H.original (i,j)).property.2
  intro he
  have hEq (a : Fin k) (ha : onAncestry H.skeleton (H.testedVertex (i,j)) (H.skeleton.terminal a)) :
      H.testedVertex (i,j) = H.skeleton.terminal a := by
    by_contra hne
    have ht := ancestry_level_lt ha hne
    rw [hLvl, H.skeleton.ends] at ht
    exact ht.ne (Subtype.ext he)
  exact hij (ht ((hEq i hi).symm.trans (hEq j hj)))

private theorem terminal_has_ancestor {n k : ℕ} (T : MarkedSkeleton n k) (i : Fin (n+1)) :
    ∃ a, onAncestry T i (T.terminal a) := by
  have walk (m : ℕ) : ∀ j : Fin (n+1), n - j.val = m →
      ∃ a, onAncestry T j (T.terminal a) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro j hj
      obtain he | hl := eq_or_lt_of_le (T.level j).property.2
      · obtain ⟨a, rfl⟩ := T.occupied j (Subtype.ext he)
        exact ⟨a, ancestry_refl T _⟩
      · obtain ⟨child, hc, hp⟩ := T.continues j hl
        have hLater : j.val < child.val := hp ▸ (T.parentEarlier child hc).1
        obtain ⟨a, ha⟩ := ih (n - child.val) (by omega) child rfl
        exact ⟨a, ancestry_trans (hp ▸ ancestry_parent T child) ha⟩
  exact walk _ i rfl

private def GoodCreationRank (D : Trial) (w : ℝ) : Prop :=
  w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w ∈ freeSupport D ∧
    freeQuantile D w ∈ physicalInterior

private structure TrackedHistory (D : Trial) (q : Level) {k : ℕ}
    (H : HistoryTree k) (rs : List ℝ) : Prop where
  trunk : HasSingleTrunk H.skeleton
  terminal : Function.Injective H.skeleton.terminal
  hasMark : ∀ i, H.skeleton.level i ∈ physicalInterior → ∃ m ∈ H.marks, m.vertex = i
  marks : ∀ m ∈ H.marks, match m.rank with
    | none => H.skeleton.level m.vertex = q
    | some w => w ∈ rs ∧ GoodCreationRank D w ∧ H.skeleton.level m.vertex = freeQuantile D w

private theorem singleForkBase_tracked (D : Trial) (q : Level) (hq : q ∈ physicalInterior)
    (H : HistoryTree 2) (h : IsSingleForkOriginal q H.original)
    (hmark : NamedOriginalFork H 0 [.advance]) (hnext : H.nextMark = 1) : TrackedHistory D q H [] := by
  obtain ⟨hs, hG⟩ := h
  obtain ⟨m, hm, hname, hrank, hpoint⟩ := hmark
  let c := H.testedVertex (0,1)
  have hpath : commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1) =
      [.advance] :=
    congrArg (fun G : OriginalTree 2 => commonFieldPath G.tree (G.labels 0) (G.labels 1)) hG
  have hcm : c = m.vertex := by
    change (H.contraction.point
      (commonFieldPath H.original.tree (H.original.labels 0) (H.original.labels 1))).1 = _
    rw [hpath]
    exact congrArg Prod.fst hpoint
  have hcq : H.skeleton.level c = q :=
    (testedVertex_hasLevelV11 H 0 1).trans
      (congrArg (fun G : OriginalTree 2 => pairMeet G (0,1)) hG)
  have hca (a : Fin 2) : onAncestry H.skeleton c (H.skeleton.terminal a) := by
    obtain ⟨ha,hb⟩ := testedVertex_ancestors H 0 1
    fin_cases a
    · exact ha
    · exact hb
  have hc₀ : c ≠ 0 := by
    intro h0
    rw [h0, H.skeleton.rootLevel] at hcq
    exact hq.1.ne (congrArg Subtype.val hcq)
  obtain ⟨r, hr, hroot, hrAnc⟩ := rootChild_ancestor H.skeleton c hc₀
  have hInteriorLevel (i : Fin (H.vertices+1)) (hi : H.skeleton.level i ∈ physicalInterior) :
      H.skeleton.level i = q := by
    obtain ⟨p, d, hd, hp⟩ := H.contraction.onto i
    have hL := (H.contraction.location p d hd).2
    rw [hp] at hL
    change H.skeleton.level i = H.original.level d at hL
    rw [hG] at hL
    change H.skeleton.level i = singleForkSchedule q d at hL
    cases d with
    | zero =>
        exact (hi.2.ne (congrArg Subtype.val hL)).elim
    | succ d =>
        cases d with
        | zero => exact hL
        | succ d =>
            exact (hi.1.ne (congrArg Subtype.val hL).symm).elim
  refine ⟨⟨r, hr, hroot, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, ha⟩ := terminal_has_ancestor H.skeleton i
    exact rootChild_of_common_descendant hroot hi (ancestry_trans hrAnc (hca a)) ha
  · have hne : H.skeleton.terminal 0 ≠ H.skeleton.terminal 1 := by
      intro he
      have hmeet := sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ 0 1
      have hq' : pairMeet H.original (0,1) = q :=
        congrArg (fun G : OriginalTree 2 => pairMeet G (0,1)) hG
      change pairMeet H.original (0,1) = _ at hmeet
      rw [hq', addressMeet, ite_eq_left he, min_self] at hmeet
      exact hq.2.ne (congrArg Subtype.val hmeet)
    intro a b he
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  · intro i hi
    obtain ⟨a, ha⟩ := terminal_has_ancestor H.skeleton i
    have hci := reservedSameAncestorLevelV11 (hca a) ha (hcq.trans (hInteriorLevel i hi).symm)
    exact ⟨m, hm, hcm.symm.trans hci⟩
  · intro j hj
    have hn := H.marksBelow j hj
    rw [hnext] at hn
    have hE := H.marksNamed j hj m hm (by omega)
    subst j
    rw [hrank, ← hcm]
    exact hcq

private def GoodForkAddress (D : Trial) {n k : ℕ} (T : MarkedSkeleton n k)
    (a : AddressChoice n) : Prop :=
  legalChoice D T a ∧ (choiceAddress D T a).2 ∈ physicalInterior ∧
    ∀ w ∈ choiceRanks a, GoodCreationRank D w

private theorem GoodForkAddress.legal {D : Trial} {n k : ℕ} {T : MarkedSkeleton n k}
    {a : AddressChoice n} (h : GoodForkAddress D T a) :
    legalAddress T (choiceAddress D T a) := by
  cases a
  · exact Or.inl rfl
  · exact h.1.2

private theorem goodCreationRank_ae (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) : ∀ᵐ w ∂freeRanks D.s, GoodCreationRank D w := by
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hS : ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ∈ freeSupport D :=
    ae_of_ae_map hm.aemeasurable (hMap.symm ▸ Measure.support_mem_ae)
  have h0 : ∀ᵐ z ∂freeMeasure D, z ≠ 0 :=
    ae_iff.mpr (by simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using
      free_measure_atom_zero D clock mass 0)
  have h0' := ae_of_ae_map hm.aemeasurable (hMap.symm ▸ h0)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioo 0 (1-D.s))
    measurableSet_Ioo, hS, h0'] with w hw hs hne
  have htop : freeQuantile D w ≠ 1 := fun h => clock.1.2 (h ▸ hs)
  refine ⟨hw, hs, ?_, ?_⟩
  · exact lt_of_le_of_ne (freeQuantile D w).property.1 (fun h => hne (Subtype.ext h.symm))
  · exact lt_of_le_of_ne (freeQuantile D w).property.2 (fun h => htop (Subtype.ext h))

private theorem goodForkAddress_ae {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {n k : ℕ} (T : MarkedSkeleton n k)
    (htrunk : HasSingleTrunk T) (ht : Function.Injective T.terminal) :
    ∀ᵐ a ∂addressRankMeasure D T, GoodForkAddress D T a := by
  have hRankMeas : MeasurableSet {w | GoodCreationRank D w} := by
    have hq := parisiFreeQuantile_measurable D.profile.val D.s
    have hi : MeasurableSet physicalInterior :=
      (measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_lt measurable_subtype_coe measurable_const)
    exact measurableSet_Ioo.inter (hq ((freeMeasure D).isClosed_support.measurableSet.inter hi))
  have hGoodMeas : MeasurableSet {a | GoodForkAddress D T a} := by
    rw [measurableSet_sum_iff]
    refine ⟨MeasurableSet.of_discrete, ?_⟩
    have he : {z : Fin (n+1) × ℝ | GoodForkAddress D T (.inr z)} =
        {z | legalAddress T (z.1, freeQuantile D z.2)} ∩ Prod.snd ⁻¹' {w | GoodCreationRank D w} := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, GoodForkAddress, legalChoice,
        choiceAddress, choiceRanks, List.mem_singleton, forall_eq]
      exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2.2.2,h.2⟩⟩
    change MeasurableSet {z : Fin (n+1) × ℝ | GoodForkAddress D T (.inr z)}
    rw [he]
    have hFiber := fun i : Fin (n+1) => reservedLegalRankFiber_measurableV4 D T i
    have hset : {z : Fin (n+1) × ℝ | legalAddress T (z.1, freeQuantile D z.2)} =
        ⋃ i : Fin (n+1), {i} ×ˢ {w | legalAddress T (i, freeQuantile D w)} := by
      ext z
      simp
    rw [hset]
    exact (MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod (hFiber i))).inter
      (measurable_snd hRankMeas)
  unfold addressRankMeasure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_add_measure_iff]
  constructor
  · by_cases hi : T.level i ∈ physicalInterior
    · apply Measure.ae_smul_measure
      rw [ae_dirac_iff hGoodMeas]
      exact ⟨trivial, hi, by simp [choiceRanks]⟩
    have hd : outgoingCount T i = 1 := by
      by_cases h : i = 0
      · simpa only [h] using trunk_root_degree htrunk
      · have hp : 0 < T.level i := level_ne_zero h
        have htt : T.level i = 1 := by
          apply Subtype.ext
          apply le_antisymm (T.level i).property.2
          by_contra! h'
          exact hi ⟨hp, h'⟩
        exact injective_terminal_degree ht htt
    simp [hd]
  · have hi : Measurable (fun w : ℝ => (Sum.inr (i,w) : AddressChoice n)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    rw [ae_map_iff hi.aemeasurable hGoodMeas]
    filter_upwards [ae_restrict_of_ae (s := {w | legalAddress T (i, freeQuantile D w)})
      (goodCreationRank_ae D clock mass),
      ae_restrict_mem (μ := freeRanks D.s) (reservedLegalRankFiber_measurableV4 D T i)] with w hw hl
    refine ⟨⟨hw.1, hl⟩, hw.2.2, ?_⟩
    simpa only [choiceRanks, List.mem_singleton, forall_eq] using hw

private def GoodForkMove (D : Trial) {k : ℕ} (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ a | .same a => GoodForkAddress D H.skeleton a
  | .separate a b => GoodForkAddress D H.skeleton a ∧ GoodForkAddress D H.skeleton b
  | .branch a w => GoodForkAddress D H.skeleton a ∧ GoodCreationRank D w ∧
      (choiceAddress D H.skeleton a).2 < freeQuantile D w

private theorem goodForkMove_ae {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {q : Level} {k : ℕ} {H : HistoryTree k}
    {ranks : List ℝ} (h : TrackedHistory D q H ranks) :
    ReservedWithinMoveAEV6 D H (GoodForkMove D H) := by
  have ha := goodForkAddress_ae clock mass H.skeleton h.trunk h.terminal
  have hr := goodCreationRank_ae D clock mass
  refine ⟨fun _ _ _ => trivial, fun _ => ha, ?_, ha.mono (fun _ h _ => h), ?_⟩
  · filter_upwards [ha] with a ha'
    exact ha.mono fun _ hb => ⟨ha', hb⟩
  · filter_upwards [ha] with a ha'
    have hm : MeasurableSet {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w} :=
      parisiFreeQuantile_measurable D.profile.val D.s measurableSet_Ioi
    filter_upwards [ae_restrict_of_ae hr, ae_restrict_mem (μ := freeRanks D.s) hm] with w hw hlt
    exact ⟨ha', hw, hlt⟩

private theorem freshExit_below {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {v : Fin (U.after.vertices+1)} {a : Fin U.arity} (h : FreshExit U v a)
    (hv : U.after.skeleton.level v < 1) :
    onAncestry U.after.skeleton v (U.after.skeleton.terminal a) ∧
      OutsideOld U (U.after.skeleton.terminal a) := by
  have hh := h.2
  simp only [ite_eq_right hv.ne] at hh
  exact ⟨hh.2.1 ▸ ancestry_parent _ _, hh.2.2⟩

private theorem append_terminal_inj {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (hi : Function.Injective H.skeleton.terminal)
    (hO : ∀ a, (∀ j, U.keep.spin j ≠ a) → OutsideOld U (U.after.skeleton.terminal a))
    (hN : (∀ j, U.keep.spin j ≠ U.first) → (∀ j, U.keep.spin j ≠ U.second) →
      U.after.skeleton.terminal U.first ≠ U.after.skeleton.terminal U.second) :
    Function.Injective U.after.skeleton.terminal := by
  have outside (a b : Fin U.arity) (hb : ∀ j, U.keep.spin j ≠ b) (i : Fin k)
      (hi' : U.keep.spin i = a) (h : U.after.skeleton.terminal a = U.after.skeleton.terminal b) :
      False := by
    apply hO b hb (H.skeleton.terminal i, H.skeleton.level (H.skeleton.terminal i)) (Or.inl rfl)
    rw [← h, ← hi', ← U.keep.terminals]
    exact U.keep.keep_vertex _
  intro a b he
  by_cases ha : ∃ i, U.keep.spin i = a
  · obtain ⟨i, h⟩ := ha
    by_cases hb : ∃ j, U.keep.spin j = b
    · obtain ⟨j, hj⟩ := hb
      have hh : U.keep.vertex (H.skeleton.terminal i) = U.keep.vertex (H.skeleton.terminal j) := by
        rw [U.keep.terminals, U.keep.terminals, h, hj, he]
      have hkey := congrArg U.after.vertexKey hh
      rw [U.keep.vertex_key, U.keep.vertex_key] at hkey
      exact h.symm.trans ((congrArg U.keep.spin (hi (H.vertexKeyInjective hkey))).trans hj)
    · exact (outside a b (not_exists.mp hb) i h he).elim
  · by_cases hb : ∃ j, U.keep.spin j = b
    · obtain ⟨j, hj⟩ := hb
      exact (outside b a (not_exists.mp ha) j hj he.symm).elim
    · rcases (U.exhaustive a).resolve_left ha with rfl | rfl <;>
        rcases (U.exhaustive b).resolve_left hb with rfl | rfl
      · rfl
      · exact (hN (not_exists.mp ha) (not_exists.mp hb) he).elim
      · exact (hN (not_exists.mp hb) (not_exists.mp ha) he.symm).elim
      · rfl

private theorem exitPair_terminal_inj {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    (hT : Function.Injective H.skeleton.terminal)
    {a b : Fin (U.after.vertices+1)} (ha : FreshExit U a U.first) (hb : FreshExit U b U.second)
    (h₁ : U.after.skeleton.level a < 1) (h₂ : U.after.skeleton.level b < 1)
    (hd : DistinctExitFields U a b) : Function.Injective U.after.skeleton.terminal := by
  apply append_terminal_inj U hT ?_ (fun _ _ h => h₁.ne (hd h).2)
  intro l hl
  rcases (U.exhaustive l).resolve_left (fun ⟨j,h⟩ => hl j h) with rfl | rfl
  · exact (freshExit_below ha h₁).2
  · exact (freshExit_below hb h₂).2

private def AppendAttachment {D : Trial} {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (a : AddressChoice H.vertices) : Prop :=
  GoodForkAddress D H.skeleton a ∧
    ∃ v, Located U (choiceAddress D H.skeleton a) v ∧
      ((∃ i, U.keep.vertex i = v) ∨ ∃ m ∈ U.after.marks, m.vertex = v)

private theorem appendAttachment_of_mark {D : Trial} {k : ℕ} {H : HistoryTree k}
    {U : AddressedAppend H} {a : AddressChoice H.vertices} (hg : GoodForkAddress D H.skeleton a)
    {v : Fin (U.after.vertices+1)} (hl : Located U (choiceAddress D H.skeleton a) v)
    {extra : List (HistoryMark U.after.vertices)} (hm : AppendMarks U extra) (n : ℕ)
    (hMem : ∀ m ∈ newChoiceMark n v a, m ∈ extra) :
    AppendAttachment (D := D) U a := by
  refine ⟨hg, v, hl, ?_⟩
  rcases a with i | ⟨i,w⟩
  · exact Or.inl ⟨i, located_unique (U.keep.keep_vertex i) hl⟩
  · right
    refine ⟨⟨n, some w, v⟩, ?_, rfl⟩
    rw [hm.2]
    exact List.mem_append_right _ (hMem _ (by simp [newChoiceMark]))

private theorem newChoiceMark_valid {D : Trial} {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {a : AddressChoice H.vertices} (hg : GoodForkAddress D H.skeleton a)
    {v : Fin (U.after.vertices+1)} (hl : Located U (choiceAddress D H.skeleton a) v) (n : ℕ)
    (m : HistoryMark U.after.vertices) (hm : m ∈ newChoiceMark n v a) :
    ∃ w ∈ choiceRanks a, m.rank = some w ∧ GoodCreationRank D w ∧
      U.after.skeleton.level m.vertex = freeQuantile D w := by
  rcases a with i | ⟨i,w⟩
  · simp [newChoiceMark] at hm
  · simp only [newChoiceMark, List.mem_singleton] at hm
    subst m
    have hw : w ∈ choiceRanks (.inr (i,w)) := by simp [choiceRanks]
    exact ⟨w, hw, rfl, hg.2.2 w hw, located_time hg.legal hl⟩

private def AppendExtra {D : Trial} {k : ℕ} {H : HistoryTree k} (U : AddressedAppend H)
    (attach : List (AddressChoice H.vertices)) (i : Fin (U.after.vertices+1)) : Prop :=
  (∃ a ∈ attach, ∃ v, Located U (choiceAddress D H.skeleton a) v ∧
    onAncestry U.after.skeleton v i) ∧
  (U.after.skeleton.level i = 1 ∨ ∃ m ∈ U.after.marks, m.vertex = i)

private theorem appendExtra_exit {D : Trial} {k : ℕ} {H : HistoryTree k} {U : AddressedAppend H}
    {attach : List (AddressChoice H.vertices)} {a : AddressChoice H.vertices} (ha : a ∈ attach)
    {v : Fin (U.after.vertices+1)} (hl : Located U (choiceAddress D H.skeleton a) v)
    {l : Fin U.arity} (hF : FreshExit U v l) (hv : U.after.skeleton.level v < 1) :
    AppendExtra (D := D) U attach (U.after.skeleton.terminal l) :=
  ⟨⟨a, ha, v, hl, (freshExit_below hF hv).1⟩, Or.inl (U.after.skeleton.ends l)⟩

set_option maxHeartbeats 350000 in
private theorem tracked_append {D : Trial} {q : Level} {k : ℕ} {H : HistoryTree k}
    {rs : List ℝ} (h : TrackedHistory D q H rs) (U : AddressedAppend H)
    (attach : List (AddressChoice H.vertices)) (extraV : List (Fin (U.after.vertices+1)))
    (newRanks : List ℝ) (newMarks : List (HistoryMark U.after.vertices))
    (hOnly : OnlyAppendVertices U (attach.map (choiceAddress D H.skeleton)) extraV)
    (hAtt : ∀ a ∈ attach, AppendAttachment (D := D) U a)
    (hExtra : ∀ i ∈ extraV, AppendExtra (D := D) U attach i)
    (hTerm : Function.Injective U.after.skeleton.terminal)
    (hMarks : AppendMarks U newMarks)
    (hValid : ∀ m ∈ newMarks, ∃ w ∈ newRanks, m.rank = some w ∧ GoodCreationRank D w ∧
      U.after.skeleton.level m.vertex = freeQuantile D w) :
    TrackedHistory D q U.after (rs ++ newRanks) := by
  obtain ⟨c, hc, _, hAnc⟩ := h.trunk
  have hkc : U.keep.vertex c ≠ 0 := by
    intro he
    have hl := keep_level U.keep c
    rw [he, U.after.skeleton.rootLevel] at hl
    exact (level_ne_zero hc).ne' hl.symm
  obtain ⟨r, hr, hrRoot, hrAnc⟩ := rootChild_ancestor U.after.skeleton (U.keep.vertex c) hkc
  have hKeep (i : Fin (H.vertices+1)) (hi : i ≠ 0) :
      onAncestry U.after.skeleton r (U.keep.vertex i) := by
    apply ancestry_trans hrAnc
    exact (located_ancestry (Or.inl rfl) (Or.inl rfl) (U.keep.keep_vertex c)
      (U.keep.keep_vertex i)).2 ⟨hAnc i hi, ancestry_level_le (hAnc i hi)⟩
  have hLoc {a : AddressChoice H.vertices} {i : Fin (U.after.vertices+1)}
      (hg : GoodForkAddress D H.skeleton a) (hl : Located U (choiceAddress D H.skeleton a) i) :
      onAncestry U.after.skeleton r i := by
    let b := choiceAddress D H.skeleton a
    have hb := hg.legal
    have hn : b.1 ≠ 0 := by
      intro he
      have hlevel := legal_le_level hb
      rw [he, H.skeleton.rootLevel] at hlevel
      exact (not_lt_of_ge hlevel) hg.2.1.1
    have hi : i ≠ 0 := by
      intro he
      have hlevel := located_time hb hl
      rw [he, U.after.skeleton.rootLevel] at hlevel
      exact hg.2.1.1.ne (congrArg Subtype.val hlevel)
    apply rootChild_of_common_descendant hrRoot hi (hKeep b.1 hn)
    exact (located_ancestry hb (Or.inl rfl) hl (U.keep.keep_vertex b.1)).2
      ⟨ancestry_refl _ _, legal_le_level hb⟩
  refine ⟨⟨r, hr, hrRoot, ?_⟩, hTerm, ?_, ?_⟩
  · intro i hi
    rcases hOnly i with ⟨j, rfl⟩ | ⟨b, hb, hl⟩ | he
    · apply hKeep j
      intro he
      exact hi (he.symm ▸ keep_root U.keep)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact hLoc (hAtt a ha).1 hl
    · obtain ⟨⟨a, ha, v, hl, hv⟩, _⟩ := hExtra i he
      exact ancestry_trans (hLoc (hAtt a ha).1 hl) hv
  · have hOld (j : Fin (H.vertices+1)) (hj : U.after.skeleton.level (U.keep.vertex j) ∈ physicalInterior) :
        ∃ m ∈ U.after.marks, m.vertex = U.keep.vertex j := by
        have hh := h.hasMark j ((keep_level U.keep j) ▸ hj)
        obtain ⟨m, hm, hEq⟩ := hh
        refine ⟨⟨m.name, m.rank, U.keep.vertex m.vertex⟩, ?_, congrArg U.keep.vertex hEq⟩
        rw [hMarks.2]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨m, hm, rfl⟩)
    intro i hi
    rcases hOnly i with ⟨j, rfl⟩ | ⟨b, hb, hl⟩ | he
    · exact hOld j hi
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      obtain ⟨_, v, hv, hmark⟩ := hAtt a ha
      have hi' := located_unique hl hv
      subst v
      rcases hmark with ⟨j, rfl⟩ | hs
      · exact hOld j hi
      · exact hs
    · rcases (hExtra i he).2 with hh | hs
      · exact (hi.2.ne (congrArg Subtype.val hh)).elim
      · exact hs
  · intro m hm
    rw [hMarks.2, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have hm := h.marks p hp
      rcases hRank : p.rank with _ | w
      · simpa only [hRank, keep_level] using hm
      · obtain ⟨hw, hg, ht⟩ := (show w ∈ rs ∧ GoodCreationRank D w ∧
          H.skeleton.level p.vertex = freeQuantile D w by simpa only [hRank] using hm)
        simpa only [hRank, keep_level] using And.intro (List.mem_append_left newRanks hw) (And.intro hg ht)
    · obtain ⟨w, hw, hr, hg, hq⟩ := hValid m hm
      rw [hr]
      exact ⟨List.mem_append_right _ hw, hg, hq⟩

set_option maxHeartbeats 850000 in
private theorem tracked_move {D : Trial} {q : Level} {k : ℕ} {H : HistoryTree k}
    {rs : List ℝ} (h : TrackedHistory D q H rs) (A : AddressedSource D H)
    (geom : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : GoodForkMove D H u) :
    TrackedHistory D q (u.apply A).after (rs ++ u.creationRanks) := by
  cases u with
  | oldPair i j ne =>
      let U := A.oldPair i j ne
      obtain ⟨h₁, h₂, hOnly, hMarks⟩ := geom.1 i j ne
      have hTerm : Function.Injective U.after.skeleton.terminal := by
        apply append_terminal_inj U h.terminal
        · intro a ha
          rcases U.exhaustive a with ⟨l, e⟩ | e | e
          · exact (ha l e).elim
          · exact (ha i (h₁.symm.trans e.symm)).elim
          · exact (ha j (h₂.symm.trans e.symm)).elim
        · intro hf _
          exact (hf i h₁.symm).elim
      exact tracked_append h U [] [] [] [] hOnly (by simp) (by simp) hTerm hMarks (by simp)
  | oldFresh i a =>
      let U := A.oldFresh i a
      have ha : GoodForkAddress D H.skeleton a := hu
      obtain ⟨v, hv, h₁, hf, hOnly, hm⟩ := geom.2.1 i a ha.1
      have hc : U.after.skeleton.level v < 1 := (located_time ha.legal hv).symm ▸ ha.2.1.2
      have hTerm : Function.Injective U.after.skeleton.terminal := by
        apply append_terminal_inj U h.terminal
        · intro l hl
          rcases (U.exhaustive l).resolve_left (fun ⟨j,he⟩ => hl j he) with he | rfl
          · exact (hl i (h₁.symm.trans he.symm)).elim
          · exact (freshExit_below hf hc).2
        · intro ht _
          exact (ht i h₁.symm).elim
      refine tracked_append h U [a] [U.after.skeleton.terminal U.second] (choiceRanks a)
        (newChoiceMark H.nextMark v a) hOnly ?_ ?_ hTerm hm (newChoiceMark_valid ha hv _)
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact appendAttachment_of_mark ha hv hm _ (fun _ h => h)
      · intro z hz
        obtain rfl := List.mem_singleton.mp hz
        exact appendExtra_exit (by simp) hv hf hc
  | separate a b =>
      let U := A.separate a b
      obtain ⟨ha, hb⟩ := (show GoodForkAddress D H.skeleton a ∧ GoodForkAddress D H.skeleton b from hu)
      obtain ⟨v, w, hv, hw, hf, hg, hd, hOnly, hm⟩ := geom.2.2.1 a b ha.1 hb.1
      have hc : U.after.skeleton.level v < 1 := (located_time ha.legal hv).symm ▸ ha.2.1.2
      have he : U.after.skeleton.level w < 1 := (located_time hb.legal hw).symm ▸ hb.2.1.2
      refine tracked_append h U [a,b] [U.after.skeleton.terminal U.first, U.after.skeleton.terminal U.second]
        (choiceRanks a ++ choiceRanks b)
        (newChoiceMark H.nextMark v a ++ newChoiceMark (H.nextMark+1) w b)
        hOnly ?_ ?_ (exitPair_terminal_inj h.terminal hf hg hc he hd) hm ?_
      · intro a' ha'
        rcases (show a' = a ∨ a' = b by simpa using ha') with rfl | rfl
        · exact appendAttachment_of_mark ha hv hm _ (fun _ => List.mem_append_left _)
        · exact appendAttachment_of_mark hb hw hm _ (fun _ => List.mem_append_right _)
      · intro i hi
        rcases (show i = _ ∨ i = _ by simpa using hi) with rfl | rfl
        · exact appendExtra_exit (by simp) hv hf hc
        · exact appendExtra_exit (by simp) hw hg he
      · intro m hM
        rcases List.mem_append.mp hM with hM | hM
        · obtain ⟨r, hr, hx⟩ := newChoiceMark_valid ha hv _ m hM
          exact ⟨r, List.mem_append_left _ hr, hx⟩
        · obtain ⟨r, hr, hx⟩ := newChoiceMark_valid hb hw _ m hM
          exact ⟨r, List.mem_append_right _ hr, hx⟩
  | same a =>
      let U := A.same a
      have ha : GoodForkAddress D H.skeleton a := hu
      obtain ⟨v, hv, hf, hg, hd, hOnly, hm⟩ := geom.2.2.2.1 a ha.1
      have hc : U.after.skeleton.level v < 1 := (located_time ha.legal hv).symm ▸ ha.2.1.2
      refine tracked_append h U [a] [U.after.skeleton.terminal U.first, U.after.skeleton.terminal U.second]
        (choiceRanks a) (newChoiceMark H.nextMark v a)
        hOnly ?_ ?_ (exitPair_terminal_inj h.terminal hf hg hc hc hd) hm (newChoiceMark_valid ha hv _)
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact appendAttachment_of_mark ha hv hm _ (fun _ h => h)
      · intro i hi
        rcases (show i = _ ∨ i = _ by simpa using hi) with rfl | rfl
        · exact appendExtra_exit (by simp) hv hf hc
        · exact appendExtra_exit (by simp) hv hg hc
  | branch a r =>
      let U := A.branch a r
      obtain ⟨ha, hr, hl⟩ := (show GoodForkAddress D H.skeleton a ∧ GoodCreationRank D r ∧
        (choiceAddress D H.skeleton a).2 < freeQuantile D r from hu)
      obtain ⟨v, z, hv, _, hLevel, _, hp, hf, hg, hd, hOnly, hm⟩ :=
        geom.2.2.2.2.1 a r ha.1 hr.1 hl
      have hc : U.after.skeleton.level z < 1 := hLevel.symm ▸ hr.2.2.2
      have hvz : onAncestry U.after.skeleton v z := hp ▸ ancestry_parent U.after.skeleton z
      refine tracked_append h U [a] [z, U.after.skeleton.terminal U.first, U.after.skeleton.terminal U.second]
        (choiceRanks a ++ [r]) (newChoiceMark H.nextMark v a ++ [⟨H.nextMark+1, some r, z⟩])
        hOnly ?_ ?_ (exitPair_terminal_inj h.terminal hf hg hc hc hd) hm ?_
      · intro b hb
        obtain rfl := List.mem_singleton.mp hb
        exact appendAttachment_of_mark ha hv hm _ (fun _ => List.mem_append_left _)
      · intro i hi
        rcases (show i = z ∨ i = U.after.skeleton.terminal U.first ∨
            i = U.after.skeleton.terminal U.second by simpa using hi) with hZ | hZ | hZ
        · rw [hZ]
          refine ⟨⟨a, by simp, v, hv, hvz⟩, Or.inr ⟨⟨H.nextMark+1, some r, z⟩, ?_, rfl⟩⟩
          rw [hm.2]
          exact List.mem_append_right _ (by simp)
        · rw [hZ]
          exact ⟨⟨a, by simp, v, hv, ancestry_trans hvz (freshExit_below hf hc).1⟩,
            Or.inl (U.after.skeleton.ends U.first)⟩
        · rw [hZ]
          exact ⟨⟨a, by simp, v, hv, ancestry_trans hvz (freshExit_below hg hc).1⟩,
            Or.inl (U.after.skeleton.ends U.second)⟩
      · intro m hM
        rcases List.mem_append.mp hM with hM | hM
        · obtain ⟨w, hw, hx⟩ := newChoiceMark_valid ha hv _ m hM
          exact ⟨w, List.mem_append_left _ hw, hx⟩
        · obtain rfl := List.mem_singleton.mp hM
          exact ⟨r, List.mem_append_right _ (by simp), rfl, hr, hLevel⟩

private theorem tracked_testedPair {D : Trial} {q : Level} {k : ℕ} {H : HistoryTree k}
    {rs : List ℝ} (h : TrackedHistory D q H rs) (ab : Fin k × Fin k) (hne : ab.1 ≠ ab.2) :
    atOriginalTag H ab q ∨
      ∃ w ∈ rs, GoodCreationRank D w ∧ pairMeet H.original ab = freeQuantile D w ∧
        isDrawn (H.testedOrigin ab) = true := by
  rcases ab with ⟨i,j⟩
  let t := H.testedVertex (i,j)
  have hLvl : H.skeleton.level t = pairMeet H.original (i,j) := testedVertex_hasLevelV11 H i j
  have hI : H.skeleton.level t ∈ physicalInterior :=
    hLvl ▸ pairMeet_mem_interior H h.trunk h.terminal i j hne
  obtain ⟨m, hm, hv⟩ := h.hasMark t hI
  have hv' : decide (m.vertex = t) = true := decide_eq_true hv
  cases hFind : H.marks.find? (fun M => decide (M.vertex = t)) with
  | none =>
      exact (((List.find?_eq_none.mp hFind) m hm) hv').elim
  | some p =>
      have hp := List.mem_of_find?_eq_some hFind
      have hx : p.vertex = t := of_decide_eq_true
        (List.find?_some (p := fun M : HistoryMark H.vertices => decide (M.vertex = t)) hFind)
      have ho : H.testedOrigin (i,j) = (match p.rank with
        | none => if p.name = 0 then TestedOrigin.earlier else TestedOrigin.later
        | some w => TestedOrigin.drawn p.name w) := by
          unfold HistoryTree.testedOrigin
          change (match H.marks.find? (fun M => decide (M.vertex = t)) with
            | none => TestedOrigin.unmarked
            | some P => _) = _
          rw [hFind]
          cases hr : p.rank <;> simp [hr]
      have hSpec := h.marks p hp
      cases hr : p.rank with
      | none =>
          left
          refine ⟨?_, ?_⟩
          · rwa [hr, hx, hLvl] at hSpec
          · rw [ho, hr]
            split_ifs <;> simp
      | some w =>
          right
          obtain ⟨hw, hgood, hq⟩ := (show w ∈ rs ∧ GoodCreationRank D w ∧
            H.skeleton.level p.vertex = freeQuantile D w by simpa only [hr] using hSpec)
          rw [hx, hLvl] at hq
          exact ⟨w, hw, hgood, hq, by simp [ho, hr, isDrawn]⟩

private theorem tracked_summand_selected {D : Trial} {q : Level} (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u)
    (h : TrackedHistory D q (v.apply (A.second u)).after (u.creationRanks ++ v.creationRanks)) :
    let X := A.summand u v
    ¬(singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X) →
    ∃ w ∈ u.creationRanks ++ v.creationRanks,
      w ∈ Ioo 0 (1-D.s) ∧ freeQuantile D w ∈ freeSupport D ∧
      ((pairMeet X.history.original X.first = q ∧
        pairMeet X.history.original X.second = freeQuantile D w) ∨
       (pairMeet X.history.original X.second = q ∧
        pairMeet X.history.original X.first = freeQuantile D w)) := by
  let X := A.summand u v
  dsimp only
  intro hm
  change ¬(singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X) at hm
  have hne₁ : X.first.1 ≠ X.first.2 :=
    fun e => (u.apply A.first).distinct ((v.apply (A.second u)).keep.spin_injective e)
  have hne₂ : X.second.1 ≠ X.second.2 := (v.apply (A.second u)).distinct
  rcases tracked_testedPair h X.first hne₁ with ho | ⟨w, hw, hg, hl, hd⟩ <;>
    rcases tracked_testedPair h X.second hne₂ with ho' | ⟨r, hr, hg', hl', hd'⟩
  · exact (hm (Or.inr ⟨ho, ho'⟩)).elim
  · exact ⟨r, hr, hg'.1, hg'.2.1, Or.inl ⟨ho.1, hl'⟩⟩
  · exact ⟨w, hw, hg.1, hg.2.1, Or.inr ⟨ho'.1, hl⟩⟩
  · apply (hm (Or.inl ?_)).elim
    change (isDrawn ((v.apply (A.second u)).after.testedOrigin X.first) &&
      isDrawn ((v.apply (A.second u)).after.testedOrigin X.second)) = true
    simp only [hd, hd', Bool.and_self]

private theorem bothThermal_at_level
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (S : SingleForkRealizedSourceV4 D) (q : Level) (hq : q ∈ physicalInterior) (hqs : q ∈ freeSupport D)
    {B : ℝ} (hB : 0 ≤ B)
    (hthermal : ∀ r ∈ freeSupport D, physicalThermalSquare D r ≤ B / cdf D r ^ 2)
    (hs : (D.N : ℝ)⁻¹ ≤ D.s) :
    |S.mixedPart .bothThermal q| ≤ 60000 * D.β^4 * B * logSize D.N * (cdf D q)⁻¹ := by
  let A := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  let t := 6 * B * (cdf D q)⁻¹
  have ht : 0 ≤ t := by
    dsimp only [t]
    positivity [Paper.parisiCDF_nonneg D.profile.val (q : ℝ)]
  let g : ℝ → ℝ := fun w => t * reciprocalRank D.s w
  let F := singleForkMixedPartTestV4 A.val q .bothThermal
  have hh : TrackedHistory D q A.val.base [] :=
    singleForkBase_tracked D q hq _ A.property.1 A.property.2.1 A.property.2.2
  have hF : ReservedWithinMoveAEV6 D A.val.base fun u =>
      ReservedWithinMoveAEV6 D (u.apply A.val.first).after fun v =>
        |F u v| ≤ sumRankWeights g u + sumRankWeights g v := by
    apply (goodForkMove_ae clock mass hh).mono
    intro u hu
    have hU := tracked_move hh _ A.val.firstGeometry u hu
    apply (goodForkMove_ae clock mass hU).mono
    intro v hv
    have hV := tracked_move hU _ (A.val.secondGeometry u) v hv
    have hs := tracked_summand_selected A.val u v (by simpa only [List.nil_append] using hV)
    have h := bothThermalTest_le_rank domain clock mass A.val q u v hB hthermal hqs hs
    rw [sumRankWeights_smul, sumRankWeights_smul]
    simpa only [F, t, sumRankWeights, List.map_append, List.sum_append, mul_add] using h
  have h := append_integral_rank_bound A ((reciprocalRank_integrable D).const_mul t)
    (fun w => mul_nonneg ht (reciprocalRank_nonneg D.floorRange.1 w)) F hF
  rw [integral_const_mul] at h
  change |sourcePrefactor D false * A.val.integral F| ≤ _
  rw [abs_mul]
  calc
    _ ≤ (D.β^4 / 8) * (80000 * (t * ∫ w, reciprocalRank D.s w ∂freeRanks D.s)) :=
      mul_le_mul (sourcePrefactor_bound D) h (abs_nonneg _) (by positivity)
    _ ≤ (D.β^4 / 8) * (80000 * (t * logSize D.N)) := by
      gcongr
      exact reciprocalRank_integral_le D hs
    _ = _ := by dsimp only [t]; ring

private theorem cdfBand_mass_le_two (D : Trial) (j : ℕ) :
    (freeMeasure D).real (cdfBand D j) ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hq : Measurable (freeQuantile D) := parisiFreeQuantile_measurable _ _
  have hc : Measurable (fun z : Level => cdf D z) :=
    (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hb : MeasurableSet (cdfBand D j) :=
    (MeasurableSet.const _).inter ((measurableSet_le measurable_const hc).inter
      ((measurableSet_lt hc measurable_const).union
        ((MeasurableSet.const _).inter (measurableSet_eq_fun hc measurable_const))))
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hle : (freeQuantile D ⁻¹' cdfBand D j) ∩ Ioo 0 (1-D.s) ⊆ Ioc 0 (2*v) := by
    intro w hw
    have hLow := parisiFreeQuantile_printed_cumulative D.profile.val D.s
      ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩ hw.2
    change D.s + w ≤ cdf D (freeQuantile D w) at hLow
    have hHi : cdf D (freeQuantile D w) ≤ 2*v := by
      rcases hw.1.2.2 with hh | ⟨hh, heq⟩
      · exact hh.le
      · rw [heq]; exact hh.le
    exact ⟨hw.2.1, by linarith [D.floorRange.1]⟩
  rw [Measure.real, ← hMap, Measure.map_apply hq hb]
  change ((volume.restrict (Ioo 0 (1-D.s))) (freeQuantile D ⁻¹' cdfBand D j)).toReal ≤ _
  rw [Measure.restrict_apply (hq hb)]
  calc
    _ ≤ (volume (Ioc 0 (2*v))).toReal :=
      ENNReal.toReal_mono (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (measure_mono hle)
    _ = 2*v := by
      rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal]
      unfold v bandValue
      positivity [D.floorRange.1]

private theorem nonordinary_moment_and_floor (slope : PenalizedSlopeSupportSlopeStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hn : tag ≠ .ordinary)
    (h : SectionFive D K tag) : MomentTrial D ∧ (D.N : ℝ)⁻¹ ≤ D.s := by
  rcases h with ⟨hβ, hN, ht⟩
  have hfloor (standing : Standing K D.N) (he : D.s = scheduledFloor D.N D.β) :
      (D.N : ℝ)⁻¹ ≤ D.s := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hb⟩ := standing
    rwa [he]
  cases tag with
  | ordinary => exact (hn rfl).elim
  | hard =>
      obtain ⟨hs, _, μ, he, _, hp⟩ := ht
      exact ⟨⟨hN, hβ, hp.1, (slope D _ hp).2⟩, hfloor hs he⟩
  | middle =>
      obtain ⟨hs, _, he, μ, _, hp⟩ := ht
      exact ⟨⟨hN, hβ, hp.1, (slope D _ hp).2⟩, hfloor hs he⟩

private theorem mixedTwoThermals_scheduled_price
    (thermal : BandThermalTraceStatement)
    (slope : PenalizedSlopeSupportSlopeStatement)
    (transport : VarianceMapTransportStatement) :
    Route.SingleForkMixedTwoThermalsScheduledPriceV1Statement := by
  intro β hβ
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  obtain ⟨c, hc, hTrace⟩ := thermal.2 β hβ₀
  refine ⟨120000 * β^4 * c, c + 1, by positivity, by positivity, 0, ?_⟩
  intro D K tag hEq _ hTag hD j J hJ hBand a ha hb
  let η := (freeMeasure D).restrict J
  let _ : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hclock : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    have h := transport D K tag hD
    cases tag with
    | ordinary => exact (hTag rfl).elim
    | hard => exact h
    | middle => exact h
  obtain ⟨clock, mass⟩ := hclock
  obtain ⟨hmoment, hf⟩ := nonordinary_moment_and_floor slope D K tag hTag hD
  let M := clockMass D.N D.β D.ρ
  let L := logSize D.N
  let B := c * L^c / M
  let v := bandValue D.s j
  have hM : 0 < M := by
    unfold M clockMass fieldSpeed
    have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
    positivity [D.positiveBeta, clock.1.1]
  have hL : 0 < L := by
    have h := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1 : ℝ) ≤ 2 + D.N)
    unfold L logSize
    linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv : 0 < v := by dsimp [v, bandValue]; positivity [D.floorRange.1]
  have hSupp : ∀ᵐ x ∂η, x ∈ freeSupport D :=
    ae_mono Measure.restrict_le_self Measure.support_mem_ae
  have hthermal (x : Level) (hx : x ∈ freeSupport D) :
      physicalThermalSquare D x ≤ B / cdf D x ^ 2 := by
    have hs := (hTrace D hEq.symm hmoment).1 x hx
    have hn : 0 ≤ longitudinal D x := integral_nonneg (fun _ => sq_nonneg _)
    exact (le_add_of_nonneg_left hn).trans (hs.trans_eq (by
      dsimp only [B, L, M]
      rw [div_div]))
  let E := 60000 * D.β^4 * B * L
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let domain : sourceTestDomain D K tag := ⟨hD.1, hD.2.1, hD⟩
  let choices := Marked.NativeSchedule.selectedChoices K tag domain
  let geometry := Marked.NativeSchedule.selectedGeometry K tag domain
  let realized : RealizedSourceChoices D choices :=
    (Marked.chooseRealizedSource Marked.sourceRealizationV2 K tag domain).choose_spec
  let S : SingleForkRealizedSourceV4 D := ⟨choices, realized⟩
  let readout := Route.singleForkScheduledMixedReadout choices geometry .bothThermal
  have hSupport := Route.singleForkScheduledMixed_support geometry .bothThermal clock mass
  have hNative : Measurable (fun q : Marked.NativeSchedule.SingleForkExterior => sourcePrefactor D false *
      Route.ScheduledMoveRows.nativeValue (Marked.NativeSchedule.singleForkAppends choices geometry)
        readout q) :=
    measurable_const.mul hSupport.measurableNative
  let f : Level → ℝ := Route.selectedSingleForkMixedPartExterior K tag hD .bothThermal
  have hInterior : MeasurableSet physicalInterior :=
    measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  have hfMeas : Measurable f := by
    apply measurable_of_restrict_of_restrict_compl hInterior
    · change Measurable (fun q : Marked.NativeSchedule.SingleForkExterior => f q.val)
      have he : (fun q : Marked.NativeSchedule.SingleForkExterior => f q.val) =
          fun q => sourcePrefactor D false *
            Route.ScheduledMoveRows.nativeValue
              (Marked.NativeSchedule.singleForkAppends choices geometry) readout q := by
        funext q
        have hq : q.val ∈ physicalInterior := q.property
        change Route.selectedSingleForkMixedPartExterior K tag hD .bothThermal q.val = _
        rw [Route.selectedSingleForkMixedPartExterior, dite_eq_left hq]
      rw [he]
      exact hNative
    · change Measurable (fun q : (physicalInteriorᶜ : Set Level) => f q.val)
      have hz : (fun q : (physicalInteriorᶜ : Set Level) => f q.val) = fun _ => 0 := by
        funext q
        have hq : q.val ∉ physicalInterior := q.property
        change Route.selectedSingleForkMixedPartExterior K tag hD .bothThermal q.val = 0
        rw [Route.selectedSingleForkMixedPartExterior, dite_eq_right hq]
      rw [hz]
      exact measurable_const
  have hEnv : ∀ᵐ x ∂η, |f x| ≤ E / v := by
    filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ, hSupp] with x hx hs
    have hq : x ∈ physicalInterior := (hBand hx).2
    have hDom : sourceTestDomain D K tag := domain
    have hPoint := bothThermal_at_level hDom clock mass S x hq hs hB hthermal hf
    have hRealized : f x = S.mixedPart .bothThermal x := by
      exact Route.selectedSingleForkMixedPartExterior_eq_realized clock mass K tag hD S
        .bothThermal hq
    have hCdf : bandValue D.s j ≤ cdf D x := (hBand hx).1.2.1
    change |S.mixedPart .bothThermal x| ≤ E * (cdf D x)⁻¹ at hPoint
    rw [← hRealized] at hPoint
    have hRank : E * (cdf D x)⁻¹ ≤ E / v := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hv hCdf) hE
    exact hPoint.trans hRank
  have hIntegrable : Integrable (fun x => a x * f x) η := by
    apply Integrable.of_bound ((ha.mul hfMeas).aestronglyMeasurable) (E / v)
    filter_upwards [hEnv] with x hx
    calc
      ‖a x * f x‖ = |a x * f x| := Real.norm_eq_abs _
      _ = |a x| * |f x| := abs_mul _ _
      _ ≤ |f x| := mul_le_of_le_one_left (abs_nonneg _) (hb x)
      _ ≤ E / v := hx
  have hη : η.real univ ≤ 2 * v := by
    rw [measureReal_restrict_apply_univ]
    exact (measureReal_mono (fun x hx => (hBand hx).1)).trans (cdfBand_mass_le_two D j)
  have hBound : ∀ᵐ x ∂η, ‖a x * f x‖ ≤ E / v := hEnv.mono fun x hx => by
    calc
      ‖a x * f x‖ = |a x * f x| := Real.norm_eq_abs _
      _ = |a x| * |f x| := abs_mul _ _
      _ ≤ |f x| := mul_le_of_le_one_left (abs_nonneg _) (hb x)
      _ ≤ E / v := hx
  have hNorm : ‖∫ x, a x * f x ∂η‖ ≤ (E / v) * η.real univ :=
    norm_integral_le_of_norm_le_const hBound
  change (∫ x, a x * f x ∂η) ≤ _
  calc
    _ ≤ |∫ x, a x * f x ∂η| := le_abs_self _
    _ = ‖∫ x, a x * f x ∂η‖ := (Real.norm_eq_abs _).symm
    _ ≤ (E / v) * η.real univ := hNorm
    _ ≤ (E / v) * (2 * v) := mul_le_mul_of_nonneg_left hη (div_nonneg hE hv.le)
    _ = 2 * E := by field_simp [hv.ne']
    _ = 120000 * β^4 * c * L^(c + 1) / M := by
      rw [Real.rpow_add hL, Real.rpow_one, hEq]
      dsimp only [E, B, M, L]
      ring

end SKUpper

public theorem SKUpper.W.K_route_III_mixed_two_thermals_scheduled_price_V1_500d701a58a4.main :
    SKUpper.PhysicalSourceEndpointStatement → SKUpper.BandThermalTraceStatement →
    SKUpper.PenalizedSlopeSupportSlopeStatement → SKUpper.VarianceMapTransportStatement →
    SKUpper.Route.SingleForkMixedTwoThermalsScheduledPriceV1Statement := by
  intro _hPhys hThermal hSlope hTransport
  exact SKUpper.mixedTwoThermals_scheduled_price hThermal hSlope hTransport
