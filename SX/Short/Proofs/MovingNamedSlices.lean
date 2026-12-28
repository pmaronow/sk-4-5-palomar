module
public import SX.Short.Statements.MovingDistinct
import SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.Main

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper
open scoped Classical ENNReal
open SKSharp.Heat SKSharp.MovingPlacement

noncomputable section

private theorem price_two_sq (hh j k : ℕ) (hk : 2 * j + 1 ≤ k) :
    2 * (Sides.price hh j) ^ 2 ≤ Sides.price hh k := by
  unfold Sides.price
  have hN : 1 ≤ (hh + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos hh)
  have hExp : 1 + 2 * (j * (hh + 1) ^ 2) ≤ k * (hh + 1) ^ 2 := by
    have := Nat.mul_le_mul_right ((hh + 1) ^ 2) hk
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
    omega
  have e : 2 * ((2:ℝ) ^ (j * (hh + 1) ^ 2)) ^ 2 =
      (2:ℝ) ^ (1 + 2 * (j * (hh + 1) ^ 2)) := by
    rw [← pow_mul, pow_add, pow_one, Nat.mul_comm (j * (hh + 1) ^ 2) 2]
  rw [e]
  exact pow_le_pow_right₀ (by norm_num) hExp

private theorem freeMass_le (D : Trial) : freeMeasure D univ ≤ 1 := by
  have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hm : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [← hmap, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  unfold freeRanks
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_le_one.mpr (by linarith [D.floorRange.1])

private theorem freeFinite (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  ⟨(freeMass_le D).trans_lt ENNReal.one_lt_top⟩

private theorem marks_le (D : Trial) : marks D univ ≤ 2 := by
  have h1 : marks D univ = freeMeasure D univ + 1 := by
    simp [marks]
  rw [h1]
  calc freeMeasure D univ + 1 ≤ 1 + 1 := add_le_add_left (freeMass_le D) 1
    _ = 2 := one_add_one_eq_two

private theorem marksFinite (D : Trial) : IsFiniteMeasure (marks D) :=
  ⟨(marks_le D).trans_lt (by simp)⟩

private theorem marks_real_le (D : Trial) : (marks D).real univ ≤ 2 := by
  rw [Measure.real_def]
  have : (2:ℝ) = (2:ℝ≥0∞).toReal := by simp
  rw [this]
  exact ENNReal.toReal_mono (by simp) (marks_le D)

private theorem free_real_le (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [Measure.real_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (freeMass_le D)

private theorem rhoFinite (D : Trial) (b : Bool) : IsFiniteMeasure (rho D b) := by
  have := freeFinite D
  have := marksFinite D
  unfold rho
  split_ifs <;> infer_instance

private theorem rho_real_le (D : Trial) (b : Bool) : (rho D b).real univ ≤ 2 := by
  unfold rho
  split_ifs
  · exact (free_real_le D).trans (by norm_num)
  · exact marks_real_le D

private theorem real_integral_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : α → ℝ} {C : ℝ}
    (hF : ∀ᵐ z ∂μ, |F z| ≤ C) : |∫ z, F z ∂μ| ≤ C * μ.real univ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := C) (by
    simpa only [Real.norm_eq_abs] using hF)
  simpa only [Real.norm_eq_abs] using h

private theorem coeff_delta_bound {u v P Δ : ℝ} (hP : 0 ≤ P)
    (hu : |u| ≤ P) (hv : |v| ≤ P * Δ) : |u * v| ≤ P ^ 2 * Δ := by
  rw [abs_mul]
  calc |u| * |v| ≤ P * (P * Δ) := mul_le_mul hu hv (abs_nonneg _) hP
    _ = P ^ 2 * Δ := by ring

variable {h : ℕ}

private def H2 (D : Trial) (z : Level × Level) (q : Level) : Level :=
  liftTwo D z.1 z.2 q

private theorem vm_meas {D : Trial} (hD : WeakClock D) : Measurable (varianceMap D) := by
  obtain ⟨e, he⟩ := hD.2.2.2.1
  have : varianceMap D = e := funext fun q => (he q).symm
  rw [this]; exact e.continuous.measurable

private theorem H2_meas {D : Trial} (hD : WeakClock D) (q : Level) :
    Measurable fun z : Level × Level => H2 D z q := by
  by_cases h0 : q = 0
  · simp only [H2, liftTwo, h0, ite_true]; exact (vm_meas hD).comp measurable_fst
  · by_cases h1 : q = 1
    · have h10 : (1:Level) ≠ 0 := by
        intro h10
        have := congrArg Subtype.val h10
        norm_num at this
      simp only [H2, liftTwo, h1, h10, ↓reduceIte]
      exact (vm_meas hD).comp measurable_snd
    · simp only [H2, liftTwo, h0, h1, ite_false]; exact measurable_const

mutual
  private theorem tree_cm (k : Level × Level → Level → Level)
      (hk : ∀ q, Measurable fun z => k z q) (T : Tree h) :
      CompactTree.ClockMeasurable (fun z : Level × Level => T.retimeClocks (k z)) := by
    cases T with
    | leaf A => exact CompactTree.ClockMeasurable.const (.leaf A)
    | fork q cs => exact CompactTree.ClockMeasurable.fork (hk q) (forest_cm k hk cs)
  termination_by structural T

  private theorem forest_cm (k : Level × Level → Level → Level)
      (hk : ∀ q, Measurable fun z => k z q) (cs : CompactForest (N h)) :
      CompactForest.ClockMeasurable (fun z : Level × Level => cs.retimeClocks (k z)) := by
    cases cs with
    | nil => exact CompactForest.ClockMeasurable.const .nil
    | cons T ts => exact CompactForest.ClockMeasurable.cons (tree_cm k hk T) (forest_cm k hk ts)
  termination_by structural cs
end

private theorem spine_cm (k : Level × Level → Level → Level)
    (hk : ∀ q, Measurable fun z => k z q)
    (P : Spine (N h)) : ∃ (S : SpineShape (N h)) (c : Level × Level → SpineShape.clocks S),
      Measurable c ∧ ∀ z, ren (k z) P = S.realize (c z) := by
  induction P with
  | hole => exact ⟨.hole, fun _ => (), measurable_const, fun _ => rfl⟩
  | fork q L P R ih =>
    obtain ⟨A, cl, hcl, hl⟩ := forest_cm k hk L
    obtain ⟨S, cs, hcs, hs⟩ := ih
    obtain ⟨B, cr, hcr, hr⟩ := forest_cm k hk R
    refine ⟨.fork A S B, fun z => (k z q, cl z, cs z, cr z),
      (hk q).prodMk (hcl.prodMk (hcs.prodMk hcr)), fun z => ?_⟩
    simp only [ren, SpineShape.realize, ← hs z]
    rw [← hl z, ← hr z]

private theorem meas_F {D : Trial} (hD : WeakClock D) {F : Spine (N h) → ℝ} (hF : ok F)
    (P : Spine (N h)) :
    Measurable fun z : Level × Level => F (ren (liftTwo D z.1 z.2) P) := by
  obtain ⟨S, c, hc, he⟩ := spine_cm (H2 D) (H2_meas hD) P
  have : (fun z : Level × Level => F (ren (liftTwo D z.1 z.2) P)) =
      fun z => F (S.realize (c z)) := funext fun z => by rw [← he]; rfl
  rw [this]
  exact (hF.1 S).comp ((measurable_const (a := ())).prodMk hc)

private theorem meas_slice {D : Trial} (hD : WeakClock D) {F : Spine (N h) → ℝ} (hF : ok F)
    (P : Spine (N h)) (r : Level) :
    Measurable fun y : Level => F (ren (liftTwo D r y) P) :=
  Measurable.of_uncurry_left (f := fun r y : Level => F (ren (liftTwo D r y) P))
    (meas_F hD hF P)

private theorem weighted_centered_pair_bound (D : Trial) (b sz : ℝ)
    (hb : 0 ≤ b) (hsz : 0 ≤ sz)
    (hpin : MovingPin D b) (g : Sample D → ℝ)
    (hg : MemLp g 2 (physicalLaw D)) (hg2 : ∫ ω, g ω ^ 2 ∂physicalLaw D ≤ sz ^ 2)
    (w : Level → ℝ) (hw : Measurable w) (hw1 : ∀ q, |w q| ≤ 1) :
    Integrable (fun q => w q * (∫ ω, g ω * centeredSelf D q ω ∂physicalLaw D))
        (freeMeasure D) ∧
      |∫ q, w q * (∫ ω, g ω * centeredSelf D q ω ∂physicalLaw D)
        ∂freeMeasure D| ≤ sz * b := by
  let μ := freeMeasure D
  let Q := physicalLaw D
  have : IsFiniteMeasure μ := freeFinite D
  have : IsProbabilityMeasure Q :=
    SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.physicalLaw_prob D
  let cS : Level → Sample D → ℝ := fun q ω => centeredSelf D q ω
  let F : Sample D → ℝ := fun ω => ∫ q, w q * cS q ω ∂μ
  obtain ⟨hFm, hF2⟩ := hpin.2.2 w hw hw1
  have hcs : Measurable (Function.uncurry cS) :=
    SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.centeredSelf_measurable D
  have hcs1 : ∀ q ω, |cS q ω| ≤ 1 := fun q ω =>
    SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.centeredSelf_bound D q ω
  have hgi : Integrable g Q := hg.integrable (by norm_num)
  have hbase : Integrable (fun z : Level × Sample D => g z.2) (μ.prod Q) :=
    hgi.comp_snd μ
  have hint : Integrable (fun z : Level × Sample D =>
      w z.1 * (g z.2 * cS z.1 z.2)) (μ.prod Q) := by
    refine Integrable.mono' hbase.norm ?_ (ae_of_all _ fun z => ?_)
    · exact (hw.comp measurable_fst).aestronglyMeasurable.mul
        (hbase.aestronglyMeasurable.mul hcs.aestronglyMeasurable)
    · have hwz : |w z.1| ≤ 1 := hw1 z.1
      have hcz : |cS z.1 z.2| ≤ 1 := hcs1 z.1 z.2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      calc |w z.1| * (|g z.2| * |cS z.1 z.2|) ≤ 1 * (|g z.2| * 1) :=
            mul_le_mul hwz (mul_le_mul_of_nonneg_left hcz (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
        _ = |g z.2| := by ring
  have hpairInt : Integrable (fun q => w q *
      (∫ ω, g ω * cS q ω ∂Q)) μ := by
    refine hint.integral_prod_left.congr (ae_of_all _ fun q => ?_)
    show ∫ ω, w q * (g ω * cS q ω) ∂Q = w q * ∫ ω, g ω * cS q ω ∂Q
    exact integral_const_mul (w q) _
  have hswap := integral_integral_swap (μ := μ) (ν := Q)
    (f := fun q ω => w q * (g ω * cS q ω)) hint
  have hEq : (∫ q, w q * (∫ ω, g ω * cS q ω ∂Q) ∂μ) =
      ∫ ω, g ω * F ω ∂Q := by
    calc
      _ = ∫ q, ∫ ω, w q * (g ω * cS q ω) ∂Q ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        show w q * (∫ ω, g ω * cS q ω ∂Q) = ∫ ω, w q * (g ω * cS q ω) ∂Q
        exact (integral_const_mul (w q) _).symm
      _ = ∫ ω, ∫ q, w q * (g ω * cS q ω) ∂μ ∂Q := hswap
      _ = ∫ ω, g ω * F ω ∂Q := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        change _ = g ω * ∫ q, w q * cS q ω ∂μ
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun q => ?_)
        change w q * (g ω * cS q ω) = g ω * (w q * cS q ω)
        ring
  have hcsb := SKUpper.W.K_III_8V3_recovery_2_126c0a31cbdb.cs_bound Q g F hg hFm
  have hgroot : Real.sqrt (∫ ω, g ω ^ 2 ∂Q) ≤ sz := by
    calc Real.sqrt (∫ ω, g ω ^ 2 ∂Q) ≤ Real.sqrt (sz ^ 2) := Real.sqrt_le_sqrt hg2
      _ = sz := Real.sqrt_sq hsz
  have hFroot : Real.sqrt (∫ ω, F ω ^ 2 ∂Q) ≤ b := by
    calc Real.sqrt (∫ ω, F ω ^ 2 ∂Q) ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt hF2
      _ = b := Real.sqrt_sq hb
  refine ⟨hpairInt, ?_⟩
  rw [hEq]
  exact hcsb.trans (mul_le_mul hgroot hFroot (Real.sqrt_nonneg _) hsz)

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}

private theorem J_integrable (hD : WeakClock x.D) (c : Grid h) (i : Fin c.m)
    {F : Spine (N h) → ℝ} (hF : ok F)
    (hA : Measurable (c.a i)) {B : ℝ} (hAB : ∀ z, |c.a i z| ≤ B) :
    Integrable (fun r => ∫ y, c.a i (r,y) * F (c.slot x.D i r y) ∂rho x.D (c.fresh i))
      (marks x.D) := by
  have := marksFinite x.D
  have := rhoFinite x.D (c.fresh i)
  obtain ⟨B1, hB1⟩ := hF.2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hAB (0, 0))
  have hHmeas : Measurable (fun z : Level × Level => c.a i z * F (c.slot x.D i z.1 z.2)) :=
    hA.mul (meas_F hD hF (c.P i))
  have hHb : ∀ z : Level × Level, |c.a i z * F (c.slot x.D i z.1 z.2)| ≤ B * max B1 0 := by
    intro z
    rw [abs_mul]
    exact mul_le_mul (hAB z) ((hB1 _).trans (le_max_left _ _)) (abs_nonneg _) hB0
  have hJmeas : Measurable (fun r => ∫ y, c.a i (r,y) * F (c.slot x.D i r y)
      ∂rho x.D (c.fresh i)) :=
    (hHmeas.stronglyMeasurable.integral_prod_right'
      (ν := rho x.D (c.fresh i))).measurable
  refine Integrable.of_bound hJmeas.aestronglyMeasurable (B * max B1 0 * 2)
    (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs]
  have hC : 0 ≤ B * max B1 0 := mul_nonneg hB0 (le_max_right _ _)
  exact (real_integral_bound (ae_of_all _ fun y => hHb (r, y))).trans
    (mul_le_mul_of_nonneg_left (rho_real_le x.D _) hC)

private theorem old_bound (d : MovingProbe f h) (c : Grid h) (i : Fin c.m) (a b : Level)
    {j : ℕ} (hs : d.strict) (hfixed : fixed d j) {P0 Δ : ℝ} (hP0 : 0 ≤ P0) (hΔ : 0 ≤ Δ)
    (hAB : ∀ z, |c.a i z| ≤ P0) (hδB : ∀ P, |delta d a b (c.e i) P| ≤ P0 * Δ)
    (hchEq : ∀ P, Regular d (view d (c.e i) P) → change d a b (c.e i) P =
      (charge d (view d (c.e i) P) - project d (level (view d (c.e i) P))) *
        delta d a b (c.e i) P)
    (r : Level)
    (hcovR : ∀ᵐ y ∂marks x.D, c.a i (r,y) ≠ 0 →
      Regular d (c.U d i r y) ∧ level (c.U d i r y) ∈ range d.v) :
    |∫ y, c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y) ∂marks x.D| ≤
      2 * (P0 ^ 2 * Δ) * d.size * ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l)) := by
  have := marksFinite x.D
  have hsize : 0 ≤ d.size := Real.sqrt_nonneg _
  have hsum : 0 ≤ ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l)) :=
    Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _
  have hK : 0 ≤ P0 ^ 2 * Δ := mul_nonneg (sq_nonneg _) hΔ
  have hpt : ∀ᵐ y ∂marks x.D, |c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y)| ≤
      P0 ^ 2 * Δ * d.size * ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l)) := by
    filter_upwards [hcovR] with y hcv
    by_cases hc0 : c.a i (r,y) = 0
    · rw [hc0, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hK hsize) hsum
    · obtain ⟨hreg, hlevel⟩ := hcv hc0
      have hfx := hfixed hs _ hreg hlevel
      have hproj : project d (level (c.U d i r y)) = d.pair (level (c.U d i r y)) := by
        simp only [project, hlevel, ↓reduceIte]
      obtain ⟨l, hl⟩ := hlevel
      have hroot : Real.sqrt (physicalThermalSquare x.D (level (c.U d i r y))) ≤
          ∑ z, Real.sqrt (physicalThermalSquare x.D (d.v z)) := by
        rw [← hl]
        exact Finset.single_le_sum (f := fun z => Real.sqrt (physicalThermalSquare x.D (d.v z)))
          (fun z _ => Real.sqrt_nonneg _) (Finset.mem_univ l)
      have hrepr := hchEq (c.slot x.D i r y) hreg
      have hmult := coeff_delta_bound hP0 (hAB (r,y)) (hδB (c.slot x.D i r y))
      have hdiff : |charge d (c.U d i r y) - project d (level (c.U d i r y))| ≤
          d.size * ∑ z, Real.sqrt (physicalThermalSquare x.D (d.v z)) := by
        rw [hproj]
        exact hfx.trans (mul_le_mul_of_nonneg_left hroot hsize)
      change |c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y)| ≤ _
      rw [hrepr]
      change |c.a i (r,y) * ((charge d (c.U d i r y) - project d (level (c.U d i r y))) *
        delta d a b (c.e i) (c.slot x.D i r y))| ≤ _
      calc _ = |c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y)| *
              |charge d (c.U d i r y) - project d (level (c.U d i r y))| := by
            rw [← abs_mul]; ring_nf
        _ ≤ (P0 ^ 2 * Δ) * (d.size * ∑ z, Real.sqrt (physicalThermalSquare x.D (d.v z))) :=
            mul_le_mul hmult hdiff (abs_nonneg _) hK
        _ = _ := by ring
  have hC : 0 ≤ P0 ^ 2 * Δ * d.size * ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l)) :=
    mul_nonneg (mul_nonneg hK hsize) hsum
  calc _ ≤ (P0 ^ 2 * Δ * d.size * ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l))) *
        (marks x.D).real univ := real_integral_bound hpt
    _ ≤ (P0 ^ 2 * Δ * d.size * ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l))) * 2 :=
        mul_le_mul_of_nonneg_left (marks_real_le x.D) hC
    _ = _ := by ring

private theorem fresh_bound (d : MovingProbe f h) (c : Grid h) (i : Fin c.m) (a b : Level)
    {P0 Δ : ℝ} (hP0 : 0 ≤ P0) (hΔ : 0 ≤ Δ)
    (hA : Measurable (c.a i)) (hAB : ∀ z, |c.a i z| ≤ P0)
    (hδok : ok (delta d a b (c.e i))) (hδB : ∀ P, |delta d a b (c.e i) P| ≤ P0 * Δ)
    (hchok : ok (change d a b (c.e i)))
    (hchEq : ∀ P, Regular d (view d (c.e i) P) → change d a b (c.e i) P =
      (charge d (view d (c.e i) P) - project d (level (view d (c.e i) P))) *
        delta d a b (c.e i) P)
    (hpin : MovingPin x.D (x.r^(7/5:ℝ))) (hb : 0 ≤ x.r^(7/5:ℝ))
    {o : N h} {V : Tree h}
    (g : Sample x.D → ℝ) (hg : MemLp g 2 (physicalLaw x.D))
    (hg2 : ∫ ω, g ω ^ 2 ∂physicalLaw x.D ≤ d.size ^ 2)
    (hgc : ∀ U, Good d o V U → |charge d U -
      (∫ ω, g ω * centeredSelf x.D (level U) ω ∂physicalLaw x.D)| ≤
        d.size * Real.sqrt (physicalThermalSquare x.D (level U)))
    (r : Level)
    (hcovR : ∀ᵐ y ∂freeMeasure x.D, c.a i (r,y) ≠ 0 →
      Regular d (c.U d i r y) ∧ (level (c.U d i r y) = y ∧ y ∉ range d.v))
    (hgood : ∀ᵐ y ∂freeMeasure x.D, c.a i (r,y) ≠ 0 → Good d o V (c.U d i r y)) :
    |∫ y, c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y) ∂freeMeasure x.D| ≤
      2 * (P0 ^ 2 * Δ) * d.size * x.r^(7/5:ℝ) := by
  have := freeFinite x.D
  have hsize : 0 ≤ d.size := Real.sqrt_nonneg _
  set K := P0 ^ 2 * Δ with hKdef
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) hΔ
  have hcd : ∀ y, |c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y)| ≤ K := fun y =>
    coeff_delta_bound hP0 (hAB (r,y)) (hδB _)
  rcases eq_or_lt_of_le hK with hK0 | hKpos
  ·
    have hz : ∀ y, c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y) = 0 := by
      intro y
      by_cases hc0 : c.a i (r,y) = 0
      · rw [hc0, zero_mul]
      · have hδ0 : c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y) = 0 := by
          have := hcd y
          rw [← hK0] at this
          exact abs_nonpos_iff.mp this
        have hδ0' : delta d a b (c.e i) (c.slot x.D i r y) = 0 := by
          rcases mul_eq_zero.mp hδ0 with h1 | h1
          · exact absurd h1 hc0
          · exact h1
        simp only [change, hδ0', mul_zero]
    simp only [hz, integral_zero, abs_zero]
    rw [← hK0]; simp
  · have hKne : K ≠ 0 := hKpos.ne'
    have hδy : Measurable (fun y : Level => delta d a b (c.e i) (c.slot x.D i r y)) :=
      meas_slice f.hc hδok (c.P i) r
    have hay : Measurable (fun y : Level => c.a i (r,y)) :=
      hA.comp measurable_prodMk_left
    let W : Level → ℝ := fun y =>
      c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y) / K
    have hWm : Measurable W := (hay.mul hδy).div_const K
    have hW1 : ∀ y, |W y| ≤ 1 := by
      intro y
      change |c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y) / K| ≤ 1
      rw [abs_div, abs_of_pos hKpos, div_le_one hKpos]
      exact hcd y
    have hpair := weighted_centered_pair_bound x.D (x.r^(7/5:ℝ)) d.size hb hsize
      hpin g hg hg2 W hWm hW1
    let Pair : Level → ℝ := fun y => ∫ ω, g ω * centeredSelf x.D y ω ∂physicalLaw x.D
    let Hf : Level → ℝ := fun y => c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y)
    let Qf : Level → ℝ := fun y => K * (W y * Pair y)
    let Rf : Level → ℝ := fun y => Hf y - Qf y
    have hQint : Integrable Qf (freeMeasure x.D) := hpair.1.const_mul K
    have hHint : Integrable Hf (freeMeasure x.D) := by
      obtain ⟨B1, hB1⟩ := hchok.2
      have hm : Measurable Hf :=
        hay.mul (meas_slice f.hc hchok (c.P i) r)
      refine Integrable.of_bound hm.aestronglyMeasurable (P0 * max B1 0)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      change |c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hAB _) ((hB1 _).trans (le_max_left _ _)) (abs_nonneg _) hP0
    have hRint : Integrable Rf (freeMeasure x.D) := hHint.sub hQint
    have hRae : ∀ᵐ y ∂freeMeasure x.D,
        |Rf y| ≤ K * d.size * Real.sqrt (physicalThermalSquare x.D y) := by
      filter_upwards [hcovR, hgood] with y hcv hgy
      by_cases hc0 : c.a i (r,y) = 0
      · have h1 : Rf y = 0 := by
          change c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y) -
            K * (c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y) / K * Pair y) = 0
          rw [hc0]; ring
        rw [h1, abs_zero]
        exact mul_nonneg (mul_nonneg hK hsize) (Real.sqrt_nonneg _)
      · obtain ⟨hreg, hlevel, hnot⟩ := hcv hc0
        have htr := hgc _ (hgy hc0)
        rw [hlevel] at htr
        have hproj : project d (level (c.U d i r y)) = 0 := by
          rw [hlevel]; simp only [project, hnot, ↓reduceIte]
        have hrepr := hchEq (c.slot x.D i r y) hreg
        have hR : Rf y = (c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y)) *
            (charge d (c.U d i r y) - Pair y) := by
          change c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y) -
            K * (c.a i (r,y) * delta d a b (c.e i) (c.slot x.D i r y) / K * Pair y) = _
          rw [hrepr]
          change c.a i (r,y) * ((charge d (c.U d i r y) - project d (level (c.U d i r y))) *
            delta d a b (c.e i) (c.slot x.D i r y)) - _ = _
          rw [hproj]
          field_simp
          ring
        rw [hR, abs_mul]
        calc _ ≤ K * (d.size * Real.sqrt (physicalThermalSquare x.D y)) :=
              mul_le_mul (hcd y) htr (abs_nonneg _) hK
          _ = _ := by ring
    have hRbound : |∫ y, Rf y ∂freeMeasure x.D| ≤ K * d.size * x.r^(7/5:ℝ) := by
      calc _ ≤ ∫ y, |Rf y| ∂freeMeasure x.D := abs_integral_le_integral_abs
        _ ≤ ∫ y, (K * d.size) * Real.sqrt (physicalThermalSquare x.D y) ∂freeMeasure x.D :=
            integral_mono_ae hRint.abs (hpin.1.const_mul (K * d.size)) hRae
        _ = (K * d.size) * ∫ y, Real.sqrt (physicalThermalSquare x.D y) ∂freeMeasure x.D := by
            rw [integral_const_mul]
        _ ≤ K * d.size * x.r^(7/5:ℝ) :=
            mul_le_mul_of_nonneg_left hpin.2.1 (mul_nonneg hK hsize)
    have hQbound : |∫ y, Qf y ∂freeMeasure x.D| ≤ K * d.size * x.r^(7/5:ℝ) := by
      change |∫ y, K * (W y * Pair y) ∂freeMeasure x.D| ≤ _
      rw [integral_const_mul, abs_mul, abs_of_nonneg hK]
      calc K * |∫ y, W y * Pair y ∂freeMeasure x.D| ≤ K * (d.size * x.r^(7/5:ℝ)) :=
            mul_le_mul_of_nonneg_left hpair.2 hK
        _ = K * d.size * x.r^(7/5:ℝ) := by ring
    have hJ : (∫ y, Hf y ∂freeMeasure x.D) =
        (∫ y, Rf y ∂freeMeasure x.D) + ∫ y, Qf y ∂freeMeasure x.D := by
      rw [← integral_add hRint hQint]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change Hf y = Hf y - Qf y + Qf y
      ring
    change |∫ y, Hf y ∂freeMeasure x.D| ≤ _
    rw [hJ]
    calc _ ≤ |∫ y, Rf y ∂freeMeasure x.D| + |∫ y, Qf y ∂freeMeasure x.D| := abs_add_le _ _
      _ ≤ K * d.size * x.r^(7/5:ℝ) + K * d.size * x.r^(7/5:ℝ) := add_le_add hRbound hQbound
      _ = _ := by ring

private theorem covers_mono (d : MovingProbe f h) (c : Grid h) {j k : ℕ}
    (hjk : Sides.price h j ≤ Sides.price h k) (hc : Grid.Covers d c j) : Grid.Covers d c k :=
  ⟨hc.1.trans hjk, fun i => ⟨(hc.2.1 i).1, fun z => ((hc.2.1 i).2 z).trans hjk⟩,
    hc.2.2.1, hc.2.2.2⟩

private theorem pay_cell (d : MovingProbe f h) {j k : ℕ} (hk : 2 * j + 1 ≤ k) (hs : d.strict)
    (htransfer : transfer d j) (hfixed : fixed d j) (hpin : MovingPin x.D (x.r^(7/5:ℝ)))
    (hnamed : namedPrice d j) (c : Grid h) (hcov : Grid.Covers d c j)
    (hanchor : Grid.Anchored d c) (a : Level) (ha : a ∈ Ioo d.t (1:Level))
    (b : Level) (hb : b ∈ Ico a (1:Level)) (i : Fin c.m) :
    Integrable (fun r => ∫ y, c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y)
        ∂rho x.D (c.fresh i)) (marks x.D) ∧
      ∀ᵐ r ∂marks x.D, |∫ y, c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y)
        ∂rho x.D (c.fresh i)| ≤
        d.price k * ((varianceMap x.D b:ℝ) - varianceMap x.D a) * d.arm := by
  obtain ⟨hδok, hδB, hchok, hchEq⟩ := hnamed hs a ha b hb
  set P0 := Sides.price h j with hP0def
  set Δ : ℝ := (varianceMap x.D b:ℝ) - varianceMap x.D a with hΔdef
  have hP0pos : 0 < P0 := Sides.price_pos h j
  have hP0 : 0 ≤ P0 := hP0pos.le
  have hΔ : 0 ≤ Δ := by
    have h1 : 0 ≤ P0 * Δ := (abs_nonneg _).trans (hδB none .hole)
    by_contra hneg
    push Not at hneg
    linarith [mul_neg_of_pos_of_neg hP0pos hneg]
  have hsize : 0 ≤ d.size := Real.sqrt_nonneg _
  have hbn : 0 ≤ x.r^(7/5:ℝ) :=
    (integral_nonneg fun q => Real.sqrt_nonneg _).trans hpin.2.1
  have hsum : 0 ≤ ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l)) :=
    Finset.sum_nonneg fun l _ => Real.sqrt_nonneg _
  have harm1 : x.r^(7/5:ℝ) ≤ d.arm := by
    unfold MovingProbe.arm; linarith
  have harm2 : ∑ l, Real.sqrt (physicalThermalSquare x.D (d.v l)) ≤ d.arm := by
    unfold MovingProbe.arm; linarith
  have hA := (hcov.2.1 i).1
  have hAB := (hcov.2.1 i).2
  refine ⟨J_integrable f.hc c i (hchok (c.e i)) hA hAB, ?_⟩
  have hfinal : 2 * (P0 ^ 2 * Δ) * d.size * d.arm ≤ d.price k * Δ * d.arm := by
    have h2 := price_two_sq h j k hk
    have harm : 0 ≤ d.arm := hbn.trans harm1
    unfold MovingProbe.price
    have e : 2 * (P0 ^ 2 * Δ) * d.size * d.arm = (2 * P0 ^ 2) * d.size * (Δ * d.arm) := by ring
    have e2 : Sides.price h k * (1 + d.size) * Δ * d.arm =
        Sides.price h k * (1 + d.size) * (Δ * d.arm) := by ring
    rw [e, e2]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hΔ harm)
    nlinarith [Sides.price_pos h k]
  have hK : 0 ≤ P0 ^ 2 * Δ := mul_nonneg (sq_nonneg _) hΔ
  by_cases hfresh : c.fresh i = true
  · have hρ : rho x.D (c.fresh i) = freeMeasure x.D := by simp [rho, hfresh]
    filter_upwards [hcov.2.2.2 i, hanchor i hfresh] with r hcovR hanchR
    obtain ⟨o, V, hgood⟩ := hanchR
    obtain ⟨g, hg, hg2, hgc⟩ := htransfer hs o V
    rw [hρ] at hcovR ⊢
    have hcovR' : ∀ᵐ y ∂freeMeasure x.D, c.a i (r,y) ≠ 0 →
        Regular d (c.U d i r y) ∧ (level (c.U d i r y) = y ∧ y ∉ range d.v) := by
      filter_upwards [hcovR] with y hy hne
      obtain ⟨h1, h2⟩ := hy hne
      simp only [hfresh, ↓reduceIte] at h2
      exact ⟨h1, h2⟩
    refine (fresh_bound d c i a b hP0 hΔ hA hAB (hδok (c.e i)) (hδB (c.e i)) (hchok (c.e i))
      (hchEq (c.e i)) hpin hbn g hg hg2 hgc r hcovR' hgood).trans ?_
    refine le_trans ?_ hfinal
    exact mul_le_mul_of_nonneg_left harm1 (mul_nonneg (mul_nonneg (by norm_num) hK) hsize)
  · have hfalse : c.fresh i = false := by simpa using hfresh
    have hρ : rho x.D (c.fresh i) = marks x.D := by simp [rho, hfalse]
    filter_upwards [hcov.2.2.2 i] with r hcovR
    rw [hρ] at hcovR ⊢
    have hcovR' : ∀ᵐ y ∂marks x.D, c.a i (r,y) ≠ 0 →
        Regular d (c.U d i r y) ∧ level (c.U d i r y) ∈ range d.v := by
      filter_upwards [hcovR] with y hy hne
      obtain ⟨h1, h2⟩ := hy hne
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at h2
      exact ⟨h1, h2⟩
    refine (old_bound d c i a b hs hfixed hP0 hΔ hAB (hδB (c.e i)) (hchEq (c.e i)) r
      hcovR').trans ?_
    refine le_trans ?_ hfinal
    exact mul_le_mul_of_nonneg_left harm2 (mul_nonneg (mul_nonneg (by norm_num) hK) hsize)

public theorem MovingNamedSlices : SKSharp.MovingPlacement.MovingNamedSlicesStatement := by
  intro s j
  filter_upwards [eventually_ge_atTop (2 * j + 1)] with k hk
  refine Eventually.of_forall (fun n => ?_)
  intro x f h d hF
  obtain ⟨⟨htransfer, hfixed⟩, hpin, hanchored, hnamed⟩ := hF
  intro hs
  obtain ⟨c, hcov, hanchor⟩ := hanchored hs
  have hjk : Sides.price h j ≤ Sides.price h k := by
    unfold Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨c, covers_mono d c hjk hcov, ?_⟩
  intro a ha b hb i
  exact pay_cell d hk hs htransfer hfixed hpin hnamed c hcov hanchor a ha b hb i

end

end SKSharp.Short.Proofs
