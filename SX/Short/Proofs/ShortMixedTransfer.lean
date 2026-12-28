module
public import SX.Short.Statements.Mixed
import EnergyReplacementPrice
import UShortRankFamilyEnergy

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open UpperFlank BudgetScale History
open scoped BigOperators

private theorem measurable_residual_comp {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {χ : Measure Z} {F : Z → Y} {S : Set Y} {R : Y → ℝ}
    (hF : AEMeasurable F χ) (hS : ∀ᵐ z ∂χ, F z ∈ S)
    (hR : Measurable (fun y : S => R y.val)) : AEStronglyMeasurable (R ∘ F) χ := by
  by_cases hχ : χ = 0
  · subst χ
    exact aestronglyMeasurable_zero_measure _
  · have : (ae χ).NeBot := ae_neBot.2 hχ
    obtain ⟨z, hz⟩ := hS.exists
    obtain ⟨F', hF', hmem, heq⟩ := hF.exists_ae_eq_range_subset hS ⟨F z, hz⟩
    have hInto : Measurable (fun z => (⟨F' z, hmem (mem_range_self z)⟩ : S)) :=
      hF'.subtype_mk
    exact (hR.comp hInto).aestronglyMeasurable.congr (heq.fun_comp R).symm

private theorem majorant_sum {Z I : Type} [MeasurableSpace Z] [Fintype I]
    {χ : Measure Z} {F : I → Z → ℝ} {B : ℝ}
    (hF : ∀ i, Moving.Majorant χ (F i) B) :
    Moving.Majorant χ (fun z => ∑ i, F i z) ((Fintype.card I : ℝ) * B) := by
  classical
  choose G hGi hGB hG using hF
  refine ⟨fun z => ∑ i, G i z, integrable_finsetSum _ (fun i _ => hGi i), ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => hGi i)]
    calc
      _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hGB i
      _ = _ := by simp [nsmul_eq_mul]
  · filter_upwards [ae_all_iff.2 hG] with z hz
    exact ⟨Finset.sum_nonneg fun i _ => (hz i).1, Finset.sum_le_sum fun i _ => (hz i).2⟩

private theorem thermal_nonneg (D : Trial) (q : Level) : 0 ≤ physicalThermalSquare D q :=
  integral_nonneg fun _ => sq_nonneg _

private theorem sqrt_thermal_sq (D : Trial) (q : Level) :
    (Real.sqrt (physicalThermalSquare D q)) ^ 2 = physicalThermalSquare D q :=
  Real.sq_sqrt (thermal_nonneg D q)

private theorem thermal_majorant {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    {η : Measure Level} {q : Z → Level} {D : Trial} {B : ℝ} (hq : Measurable q)
    (hmap : χ.map q ≤ η) (hB : ShortBill η (physicalThermalSquare D) B) :
    Moving.Majorant χ (fun z => physicalThermalSquare D (q z)) B := by
  obtain ⟨hI, hBound⟩ := hB
  have hMapI := hI.mono_measure hmap
  have hCompI := (integrable_map_measure hMapI.aestronglyMeasurable hq.aemeasurable).1 hMapI
  refine ⟨_, hCompI, ?_, .of_forall fun z => ⟨thermal_nonneg D (q z), le_rfl⟩⟩
  change (∫ z, physicalThermalSquare D (q z) ∂χ) ≤ B
  rw [← integral_map hq.aemeasurable hMapI.aestronglyMeasurable]
  refine (integral_mono_measure hmap (.of_forall (thermal_nonneg D)) hI).trans ?_
  simpa only [listAbs, abs_of_nonneg (thermal_nonneg D _)] using hBound

private theorem pull_ae {Z : Type} [MeasurableSpace Z] {χ : Measure Z}
    {η : Measure Level} {q : Z → Level} (hq : Measurable q) (hmap : χ.map q ≤ η)
    {P : Level → Prop} (hP : ∀ᵐ p ∂η, P p) : ∀ᵐ z ∂χ, P (q z) :=
  ae_of_ae_map hq.aemeasurable (hP.filter_mono (ae_mono hmap))

private theorem constant_majorant {Z : Type} [MeasurableSpace Z]
    {χ : Measure Z} [IsFiniteMeasure χ] {B : ℝ} {F : Z → ℝ} (hB : 0 ≤ B)
    (hχ : χ.real univ ≤ 1) (hF : ∀ᵐ z ∂χ, F z ≤ B) : Moving.Majorant χ F B := by
  refine ⟨fun _ => B, integrable_const _, ?_, hF.mono fun _ hz => ⟨hB, hz⟩⟩
  rw [integral_const, smul_eq_mul, mul_comm]
  exact mul_le_of_le_one_right hB hχ

section Run

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private theorem upper_domain (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (b : Bool)
    (hMarks : u.Marks w) (hStage : u.Stage w) (hHistory : u.HistoryLaw f w) :
    ∀ᵐ z ∂u.χ, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) ∧
      (∀ l, (u.upper w b z).1 l < (u.upper w b z).2) ∧
      shortTieIgnores x.D (u.centered f w z) := by
  filter_upwards [hMarks.2.2.2.2, hStage.2.2, hHistory] with z hm hs hh
  obtain ⟨_, hBase, hGap, _, _, _, _, hDomain⟩ := hs
  refine ⟨hDomain b, ?_, (hh.2 b).1⟩
  intro l
  have hCurrent : u.base w z < u.p w.length b z := by
    cases b
    · exact hBase
    · exact hBase.trans hGap
  exact (hm.2.2 l).trans_lt hCurrent

set_option maxHeartbeats 600000 in
private theorem residual_measurable (u : ShortRun x Z) (f : ShortFrame x) (w : Word) (b : Bool)
    (hBorel : ShortResidualBorelStatement) (hLimit : ShortReplacementLimitStatement)
    (hMarks : u.Marks w) (hStage : u.Stage w) (hHistory : u.HistoryLaw f w)
    (hCenter : ∀ y, AEStronglyMeasurable (fun z => u.centered f w z y) u.χ)
    (i j : ℕ) (hne : i ≠ j) (aug : Bool) (c : ShortLocation) :
    AEStronglyMeasurable
      (fun z => shortResidual f (u.upper w b z) (u.centered f w z) i j aug c) u.χ := by
  let F (z : Z) : JointTimes (u.len w) × JointTest (u.len w) x.D.N :=
    (u.upper w b z, u.centered f w z)
  let R (y : JointTimes (u.len w) × JointTest (u.len w) x.D.N) :=
    shortResidual f y.1 y.2 i j aug c
  let S := {t ∈ jointDomain x.D (u.len w) (· ≤ ·) | ∀ l, t.1 l < t.2} ×ˢ
    {G : JointTest (u.len w) x.D.N | shortTieIgnores x.D G}
  have ht : Measurable (u.upper w b) :=
    (Measurable.of_eval hMarks.2.2.1).prodMk (hStage.1 b).1
  have hG : AEMeasurable (u.centered f w) u.χ :=
    AEMeasurable.of_eval fun y => (hCenter y).aemeasurable
  have hF : AEMeasurable F u.χ := ht.aemeasurable.prodMk hG
  have hMem : ∀ᵐ z ∂u.χ, F z ∈ S :=
    (upper_domain u f w b hMarks hStage hHistory).mono fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have hR : Measurable (fun y : S => R y.val) := hBorel hLimit f (u.len w) i j hne aug c
  change AEStronglyMeasurable (R ∘ F) u.χ
  exact measurable_residual_comp hF hMem hR

private theorem list_mass (u : ShortRun x Z) {p : Z → Level} (hp : Measurable p)
    (hmap : u.χ.map p ≤ x.η₀) : u.χ.real univ ≤ 1 := by
  have := freeMeasure_finite_reserve x.D
  have hfree : x.η₀ ≤ freeMeasure x.D := x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hmass := Measure.le_iff'.1 (hmap.trans hfree) univ
  rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ] at hmass
  calc
    u.χ.real univ ≤ (freeMeasure x.D).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) hmass
    _ = 1 - x.D.s := freeMeasure_real_univ_reserve x.D
    _ ≤ 1 := sub_le_self _ x.D.floorRange.1.le

private theorem arm_scales (k : ℕ) (hM : 0 < x.M) (hkA : (k : ℝ) ≤ x.A) :
    0 ≤ x.pathScale k ∧ x.pathScale k ≤ x.A ^ 3 / x.M ∧ x.shock k ≤ x.A ^ 3 / x.M := by
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hv : 0 < x.v := (Real.rpow_pos_of_pos hA _).trans_le x.high
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkPow : (k : ℝ) * x.A ^ 2 ≤ x.A ^ 3 := by
    rw [pow_succ' x.A 2]
    exact mul_le_mul_of_nonneg_right hkA (sq_nonneg _)
  have hPath : x.A ^ (6/5 : ℝ) ≤ x.A ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le x.one (by norm_num)
  have hShock : x.A ^ (1/10 : ℝ) ≤ x.A ^ 2 * x.v := by
    calc
      _ ≤ x.A ^ ((2 : ℝ) + -(501/500 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le x.one (by norm_num)
      _ = x.A ^ 2 * x.A ^ (-(501/500 : ℝ)) := by rw [Real.rpow_add hA, Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_left x.high (sq_nonneg _)
  refine ⟨div_nonneg (mul_nonneg hk (Real.rpow_nonneg hA.le _)) hM.le, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hPath hk).trans hkPow) hM.le
  · unfold ShortCase.shock
    rw [mul_comm x.M x.v, ← div_div]
    apply div_le_div_of_nonneg_right _ hM.le
    refine le_trans ?_ hkPow
    rw [div_le_iff₀ hv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hShock hk

private theorem arm_square_majorant (u : ShortRun x Z) (hu : u.Valid) (w : Word) (b : Bool)
    (hMarks : u.Marks w) (hStage : u.Stage w) (k : ℕ) (c : ShortLocation) {B L : ℝ}
    (hB : 0 ≤ B) (hL : 2 ≤ L) (hlen : (u.len w : ℝ) ≤ L)
    (hShock : ShortBill x.η₀ (physicalThermalSquare x.D) B)
    (hPath : x.pathScale k ≤ B) (hBefore : x.BeforeEst k) (hAfter : x.AfterEst k) :
    Moving.Majorant u.χ (fun z => (shortArm x.D (u.upper w b z) (x.pathScale k) c) ^ 2)
      (L ^ 2 * B) := by
  have := hu.finite
  have := hu.listFinite
  obtain ⟨_, hCaps⟩ := hu.caps
  obtain ⟨hp, hpMap⟩ := hStage.1 b
  have hCurrent := hpMap.trans hCaps.sub
  have hFour : 4 * B ≤ L ^ 2 * B := by
    have hSq : (2 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
    exact mul_le_mul_of_nonneg_right (by norm_num at hSq ⊢; exact hSq) hB
  cases c with
  | prescribed =>
      have hSlot (l : Fin (u.len w)) : u.χ.map (fun z => u.past w z l) ≤ x.η₀ :=
        (rankHistory_marginal hu.growth.rankMeas hu.growth.rankDom hu.growth.markDom
          (hMarks.1 l)).trans hCaps.sub
      have hSum := majorant_sum fun l => thermal_majorant (hMarks.2.2.1 l) (hSlot l) hShock
      have hScaled := hSum.scale (Nat.cast_nonneg (α := ℝ) (u.len w))

      refine (hScaled.mono (.of_forall fun z => ?_)).enlarge ?_
      · have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (u.len w) => (1 : ℝ))
          (fun l => Real.sqrt (physicalThermalSquare x.D (u.past w z l)))
        simpa only [shortArm, ShortRun.upper, one_mul, one_pow, sqrt_thermal_sq, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] using h
      · rw [Fintype.card_fin, ← mul_assoc, ← pow_two]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2) hB
  | added =>
      have hThermal := (thermal_majorant hp hCurrent hShock).scale (show (0 : ℝ) ≤ 4 by norm_num)
      refine (hThermal.mono (.of_forall fun z => ?_)).enlarge hFour
      let p := u.p w.length b z
      change ((cdf x.D p + (varianceMap x.D p : ℝ)) * Real.sqrt (physicalThermalSquare x.D p)) ^ 2
        ≤ 4 * physicalThermalSquare x.D p
      rw [mul_pow, sqrt_thermal_sq]
      have hlo : 0 ≤ cdf x.D p + (varianceMap x.D p : ℝ) :=
        add_nonneg (Paper.parisiCDF_nonneg _ _) (varianceMap x.D p).prop.1
      have hhi : cdf x.D p + (varianceMap x.D p : ℝ) ≤ 2 := by
        calc
          _ ≤ 1 + 1 := add_le_add (Paper.parisiCDF_le_one _ _) (varianceMap x.D p).prop.2
          _ = 2 := by norm_num
      have hsq := pow_le_pow_left₀ hlo hhi 2
      exact mul_le_mul_of_nonneg_right (by norm_num at hsq ⊢; exact hsq) (thermal_nonneg x.D p)
  | freshBefore =>
      refine (constant_majorant hB (list_mass u hp hCurrent) ?_).enlarge (le_trans ?_ hFour)
      · filter_upwards [pull_ae hp hCurrent hBefore] with z hz
        let p := u.p w.length b z
        change (∫ q in Iio p, Real.sqrt (exteriorResidualEnergy x.D q p) ∂freeMeasure x.D) ^ 2 ≤ B
        calc
          _ ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ (integral_nonneg fun _ => Real.sqrt_nonneg _)
            (hz.2.trans (Real.sqrt_le_sqrt hPath)) 2
          _ = B := Real.sq_sqrt hB
      · linarith only [hB]
  | after =>
      refine (constant_majorant (show 0 ≤ 4 * B by positivity) (list_mass u hp hCurrent) ?_).enlarge hFour
      filter_upwards [pull_ae hp hCurrent hAfter] with z hz
      let p := u.p w.length b z
      change (Real.sqrt (x.pathScale k) +
        ∫ q in Ioi p, Real.sqrt (physicalThermalSquare x.D q) ∂freeMeasure x.D) ^ 2 ≤ 4 * B
      have hNonneg : 0 ≤ Real.sqrt (x.pathScale k) +
          ∫ q in Ioi p, Real.sqrt (physicalThermalSquare x.D q) ∂freeMeasure x.D :=
        add_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => Real.sqrt_nonneg _)
      have hUpper := add_le_add (Real.sqrt_le_sqrt hPath) (hz.2.trans (Real.sqrt_le_sqrt hPath))
      calc
        _ ≤ (2 * Real.sqrt B) ^ 2 := pow_le_pow_left₀ hNonneg (by linarith only [hUpper]) 2
        _ = 4 * B := by rw [mul_pow, Real.sq_sqrt hB]; norm_num

end Run

private theorem length_bound (m : ℕ) : (m : ℝ) + 2 ≤ (2 : ℝ) ^ ((m + 1) ^ 2) := by
  have h : m + 2 ≤ 2 ^ (m + 1) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  have h' : (m : ℝ) + 2 ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h
  have hsq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
  exact h'.trans (pow_le_pow_right₀ (by norm_num) hsq)

private theorem rate_bound (m h a e k j : ℕ) {A M : ℝ} (hA : 1 ≤ A) (hM : 0 < M)
    (hh : h + 1 ≤ 3 * (m + 1)) (hk : a + 9 * e + 1 ≤ k) :
    (2 : ℝ) ^ (e * (h + 1) ^ 2) *
      (Real.sqrt ((2 : ℝ) ^ (a * (m + 1) ^ 2) * ((j : ℝ) + 1) ^ 120 * A ^ 20 / M) *
        Real.sqrt (((2 : ℝ) ^ ((m + 1) ^ 2)) ^ 2 * (A ^ 3 / M))) ≤
      (2 : ℝ) ^ (k * (m + 1) ^ 2) * ((j : ℝ) + 1) ^ 120 * A ^ 850 / M := by
  let S : ℕ := (m + 1) ^ 2
  let P : ℝ := ((j : ℝ) + 1) ^ 120
  let T : ℝ := P * A ^ 20 / M
  let X : ℝ := (2 : ℝ) ^ (a * S)
  let U : ℝ := (2 : ℝ) ^ S
  let C : ℝ := (2 : ℝ) ^ (e * (h + 1) ^ 2)
  have hP : 1 ≤ P := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hT : 0 ≤ T := div_nonneg (mul_nonneg (zero_le_one.trans hP) (pow_nonneg hA0 _)) hM.le
  have hBT : A ^ 3 / M ≤ T := by
    apply div_le_div_of_nonneg_right _ hM.le
    exact (pow_le_pow_right₀ hA (by norm_num : 3 ≤ (20 : ℕ))).trans
      (le_mul_of_one_le_left (pow_nonneg hA0 _) hP)
  have hroot : Real.sqrt T * Real.sqrt (A ^ 3 / M) ≤ T :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBT) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hT)
  have hs : e * (h + 1) ^ 2 ≤ (9 * e) * S := by
    calc
      _ ≤ e * (3 * (m + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2)
      _ = _ := by dsimp [S]; ring
  have he : e * (h + 1) ^ 2 + a * S + S ≤ k * S := by
    calc
      _ ≤ (9 * e) * S + a * S + S := Nat.add_le_add_right (Nat.add_le_add_right hs _) _
      _ = (a + 9 * e + 1) * S := by ring
      _ ≤ _ := Nat.mul_le_mul_right S hk
  have hCUX : C * X * U ≤ (2 : ℝ) ^ (k * S) := by
    dsimp only [C, X, U]
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) he
  change C * (Real.sqrt (X * P * A ^ 20 / M) * Real.sqrt (U ^ 2 * (A ^ 3 / M))) ≤ _
  have hEq : X * P * A ^ 20 / M = X * T := by dsimp only [T]; ring
  rw [hEq, Real.sqrt_mul hX0, Real.sqrt_mul (sq_nonneg U), Real.sqrt_sq hU]
  calc
    _ = (C * U) * (Real.sqrt X * (Real.sqrt T * Real.sqrt (A ^ 3 / M))) := by ring
    _ ≤ (C * U) * (X * T) := mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_self_iff.2 (Or.inr hX)) hroot
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hX0) (mul_nonneg hC hU)
    _ = (C * X * U) * T := by ring
    _ ≤ (2 : ℝ) ^ (k * S) * T := mul_le_mul_of_nonneg_right hCUX hT
    _ = (2 : ℝ) ^ (k * S) * P * A ^ 20 / M := by dsimp only [T]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by norm_num : 20 ≤ (850 : ℕ)))
        (mul_nonneg (by positivity) (zero_le_one.trans hP))) hM.le

private theorem transfer_run {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid) (f : ShortFrame x) (w : Word)
    (hBorel : ShortResidualBorelStatement) (hLimit : ShortReplacementLimitStatement)
    {a e k : ℕ} {c : ShortLocation} (hk : a + 9 * e + 1 ≤ k) (hkA : (k : ℝ) ≤ x.A)
    (hLocal : u.Local f w a) (hEnergy : shortEnergyRule u f w a) (hArms : x.arms k)
    (hKernel : ∀ t : JointTimes (u.len w), t ∈ jointDomain x.D (u.len w) (· ≤ ·) →
      (∀ l, t.1 l < t.2) → ∀ G, shortTieIgnores x.D G →
      ∀ L, 0 ≤ L → ShortLaterPath x.D t.2 L → ∀ i ∈ shortTiePool, ∀ j ∈ shortTiePool,
      i ≠ j → ∀ aug, |shortResidual f t G i j aug c| ≤
        (2 : ℝ) ^ (e * (u.len w + 1) ^ 2) * Real.sqrt (shortEnergy x.D t G) * shortArm x.D t L c) :
    u.Residual f w k c := by
  obtain ⟨hMarks, hStage, hHistory, hCenter, _, _⟩ := hLocal
  obtain ⟨⟨hThermal, hThermalBound⟩, hBefore, hAfter, hLater⟩ := hArms
  obtain ⟨_, hCaps⟩ := hu.caps
  have hM : 0 < x.M := Energy.clockMass_pos x.D f.ht.1
  let B := x.A ^ 3 / x.M
  have hA0 : 0 ≤ x.A := zero_le_one.trans x.one
  have hB : 0 ≤ B := div_nonneg (pow_nonneg hA0 _) hM.le
  obtain ⟨hL0, hPath, hShock⟩ := arm_scales (x := x) k hM hkA
  have hBill : ShortBill x.η₀ (physicalThermalSquare x.D) B :=
    ⟨hThermal, hThermalBound.trans hShock⟩
  have hSeed : u.seed ≤ 2 := by unfold ShortRun.seed; split <;> decide
  have hLen : u.len w ≤ w.length + 2 := Nat.add_le_add_left hSeed _
  have hFactor : u.len w + 1 ≤ 3 * (w.length + 1) := by omega
  let U : ℝ := (2 : ℝ) ^ ((w.length + 1) ^ 2)
  have hU : 2 ≤ U := (le_add_of_nonneg_left (Nat.cast_nonneg w.length)).trans (length_bound w.length)
  have hLenU : (u.len w : ℝ) ≤ U :=
    (show (u.len w : ℝ) ≤ (w.length : ℝ) + 2 by exact_mod_cast hLen).trans (length_bound w.length)
  intro b i hi j hj hne aug
  have hArm := arm_square_majorant u hu w b hMarks hStage k c hB hU hLenU hBill hPath hBefore hAfter
  have hPair := Energy.sqrtProduct_majorant (hEnergy b) hArm
  let C : ℝ := (2 : ℝ) ^ (e * (u.len w + 1) ^ 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hScaled := hPair.scale hC
  have hLater' := pull_ae (hStage.1 b).1 ((hStage.1 b).2.trans hCaps.sub) hLater
  have hMajorant : Moving.Majorant u.χ
      (fun z => |shortResidual f (u.upper w b z) (u.centered f w z) i j aug c|) (u.rate w k 850) := by
    refine (hScaled.mono ?_).enlarge ?_
    · filter_upwards [upper_domain u f w b hMarks hStage hHistory, hLater'] with z hz hl
      have h := hKernel (u.upper w b z) hz.1 hz.2.1 _ hz.2.2 _ hL0 hl i hi j hj hne aug
      refine h.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le le_rfl)
        (mul_nonneg hC (Real.sqrt_nonneg _))
    · exact rate_bound w.length (u.len w) a e k u.j x.one hM hFactor hk
  have hMeas := residual_measurable u f w b hBorel hLimit hMarks hStage hHistory hCenter i j hne aug c
  refine ⟨?_, hMajorant.bound (.of_forall fun _ => abs_nonneg _)⟩
  obtain ⟨_, hg, _, hdom⟩ := hMajorant
  exact hg.mono' hMeas (hdom.mono fun _ hz => by rw [Real.norm_eq_abs]; exact hz.2)

public theorem ShortMixedTransfer : SKSharp.ShortMixedTransferStatement := by
  unfold ShortMixedTransferStatement ShortThen
  intro hBorel hLimit hArms c hKernel Z _ s a
  obtain ⟨e, he⟩ := hKernel s.β s.beta
  filter_upwards [hArms s, eventually_ge_atTop (a + 9 * e + 1)] with k hkArms hk
  filter_upwards [hkArms] with n hn
  intro x hkA u hu f w _ h
  exact transfer_run u hu f w hBorel hLimit hk hkA h.1 h.2 (hn x hkA f)
    (he f (show x.D.β = s.β from x.time.2.1) (u.len w))

end SKSharp.Short.Proofs
