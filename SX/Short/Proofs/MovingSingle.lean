module
public import SX.Short.Statements.MovingPlacement

open MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp.Short.Proofs
noncomputable section

open SKSharp.Heat SKSharp.MovingPlacement SKSharp.Scalar

private def H (D : Trial) (r z : Level) (q : Level) : Level :=
  if q = 0 then varianceMap D r else if q = 1 then z else q

private theorem liftTwo_eq (D : Trial) (r y : Level) :
    liftTwo D r y = H D r (varianceMap D y) := rfl

private theorem one_ne_zero' : (1:Level) ≠ 0 := by
  intro h1
  have := congrArg Subtype.val h1
  norm_num at this

private theorem H_one (D : Trial) (r z : Level) : H D r z 1 = z := by
  simp [H]

private theorem H_ne (D : Trial) (r z z' q : Level) (hq : q ≠ 1) : H D r z q = H D r z' q := by
  simp [H, hq]

private theorem H_meas_z (D : Trial) (r q : Level) : Measurable fun z => H D r z q := by
  by_cases h0 : q = 0
  · simp only [H, h0, ite_true]; exact measurable_const
  · by_cases h1 : q = 1
    · subst h1; simp only [H, one_ne_zero', ite_true, ite_false]; exact measurable_id
    · simp only [H, h0, h1, ite_false]; exact measurable_const

private theorem vm_cont {D : Trial} (hD : WeakClock D) : Continuous (varianceMap D) := by
  obtain ⟨e, he⟩ := hD.2.2.2.1
  have : varianceMap D = e := funext fun q => (he q).symm
  rw [this]; exact e.continuous

private theorem vm_meas {D : Trial} (hD : WeakClock D) : Measurable (varianceMap D) :=
  (vm_cont hD).measurable

private theorem H_meas_r {D : Trial} (hD : WeakClock D) (z q : Level) :
    Measurable fun r => H D r z q := by
  by_cases h0 : q = 0
  · simp only [H, h0, ite_true]; exact vm_meas hD
  · simp only [H, h0, ite_false]; exact measurable_const

variable {h : ℕ}

mutual
  private theorem tree_cm (k : Level → Level → Level) (hk : ∀ q, Measurable fun z => k z q)
      (T : Tree h) : CompactTree.ClockMeasurable (fun z : Level => T.retimeClocks (k z)) := by
    cases T with
    | leaf A => exact CompactTree.ClockMeasurable.const (.leaf A)
    | fork q cs => exact CompactTree.ClockMeasurable.fork (hk q) (forest_cm k hk cs)
  termination_by structural T

  private theorem forest_cm (k : Level → Level → Level) (hk : ∀ q, Measurable fun z => k z q)
      (cs : CompactForest (N h)) :
      CompactForest.ClockMeasurable (fun z : Level => cs.retimeClocks (k z)) := by
    cases cs with
    | nil => exact CompactForest.ClockMeasurable.const .nil
    | cons T ts => exact CompactForest.ClockMeasurable.cons (tree_cm k hk T) (forest_cm k hk ts)
  termination_by structural cs
end

private theorem spine_cm (k : Level → Level → Level) (hk : ∀ q, Measurable fun z => k z q)
    (P : Spine (N h)) : ∃ (S : SpineShape (N h)) (c : Level → SpineShape.clocks S),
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

private theorem meas_F {F : Spine (N h) → ℝ} (hF : ok F) (k : Level → Level → Level)
    (hk : ∀ q, Measurable fun z => k z q) (P : Spine (N h)) :
    Measurable fun z => F (ren (k z) P) := by
  obtain ⟨S, c, hc, he⟩ := spine_cm k hk P
  have : (fun z => F (ren (k z) P)) = fun z => F (S.realize (c z)) := funext fun z => by rw [he]
  rw [this]
  exact (hF.1 S).comp ((measurable_const (a := ())).prodMk hc)

private def Rep (D : Trial) (Φ : Level → (Spine (N h) → ℝ) → ℝ) (k : ℕ) (B : ℝ) (sz : ℕ) : Prop :=
  ∃ m : ℕ, m ≤ k ∧ ∃ (P : Fin m → Spine (N h)) (a : Fin m → Level × Level → ℝ),
    (∀ i, Measurable (a i) ∧ (∀ z, |a i z| ≤ B) ∧ (P i).size ≤ sz) ∧
    ∀ r F, ok F → Φ r F = ∑ i, ∫ y, a i (r,y) * F (ren (liftTwo D r y) (P i)) ∂marks D

private theorem Rep.zero (D : Trial) (B : ℝ) (sz : ℕ) :
    Rep (h := h) D (fun _ _ => 0) 0 B sz :=
  ⟨0, le_rfl, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun _ _ _ => by simp⟩

private theorem Rep.add {D : Trial} {Φ Ψ : Level → (Spine (N h) → ℝ) → ℝ} {k₁ k₂ : ℕ} {B : ℝ}
    {sz : ℕ} (h1 : Rep D Φ k₁ B sz) (h2 : Rep D Ψ k₂ B sz) :
    Rep D (fun r F => Φ r F + Ψ r F) (k₁+k₂) B sz := by
  obtain ⟨m₁, hm₁, P₁, a₁, hb₁, he₁⟩ := h1
  obtain ⟨m₂, hm₂, P₂, a₂, hb₂, he₂⟩ := h2
  refine ⟨m₁+m₂, by omega, Fin.append P₁ P₂, Fin.append a₁ a₂, fun i => ?_, fun r F hF => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left] using hb₁ i
    · simpa only [Fin.append_right] using hb₂ i
  · show Φ r F + Ψ r F = _
    rw [Fin.sum_univ_add, he₁ r F hF, he₂ r F hF]
    simp only [Fin.append_left, Fin.append_right]

private theorem Rep.mono {D : Trial} {Φ : Level → (Spine (N h) → ℝ) → ℝ} {k k' : ℕ} {B B' : ℝ}
    {sz sz' : ℕ} (hR : Rep D Φ k B sz) (hk : k ≤ k') (hB : B ≤ B') (hs : sz ≤ sz') :
    Rep D Φ k' B' sz' := by
  obtain ⟨m, hm, P, a, hb, he⟩ := hR
  exact ⟨m, hm.trans hk, P, a, fun i =>
    ⟨(hb i).1, fun z => ((hb i).2.1 z).trans hB, (hb i).2.2.trans hs⟩, he⟩

private theorem Rep.congr {D : Trial} {Φ Ψ : Level → (Spine (N h) → ℝ) → ℝ} {k : ℕ} {B : ℝ}
    {sz : ℕ} (hR : Rep D Φ k B sz) (he : ∀ r F, ok F → Ψ r F = Φ r F) : Rep D Ψ k B sz := by
  obtain ⟨m, hm, P, a, hb, he'⟩ := hR
  exact ⟨m, hm, P, a, hb, fun r F hF => (he r F hF).trans (he' r F hF)⟩

private instance freeFinite (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  ⟨by rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

private instance marksFinite (D : Trial) : IsFiniteMeasure (marks D) := by
  unfold marks; infer_instance

private theorem marks_zero (D : Trial) : 1 ≤ (marks D).real {0} := by
  have h1 : (marks D) {0} = freeMeasure D {0} + 1 := by simp [marks]
  rw [measureReal_def, h1, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.one_ne_top]
  simp

private theorem rep_atom (D : Trial) (P : Spine (N h)) (V : Level → Spine (N h))
    (hV : ∀ r y, ren (liftTwo D r y) P = V r) (c : Level → ℝ) (hc : Measurable c) {B : ℝ}
    (hcB : ∀ r, |c r| ≤ B) {sz : ℕ} (hP : P.size ≤ sz) :
    Rep D (fun r F => c r * F (V r)) 1 B sz := by
  set m := (marks D).real {0} with hmdef
  have hm : 1 ≤ m := marks_zero D
  have hm0 : m ≠ 0 := by linarith
  refine ⟨1, le_rfl, fun _ => P, fun _ p => c p.1 * ({0} : Set Level).indicator (fun _ => m⁻¹) p.2,
    fun _ => ⟨?_, fun p => ?_, hP⟩, fun r F _ => ?_⟩
  · exact (hc.comp measurable_fst).mul
      ((measurable_const.indicator (measurableSet_singleton 0)).comp measurable_snd)
  · have hB : 0 ≤ B := (abs_nonneg _).trans (hcB p.1)
    have hi : |({0} : Set Level).indicator (fun _ => m⁻¹) p.2| ≤ 1 := by
      by_cases hp : p.2 ∈ ({0} : Set Level)
      · rw [indicator_of_mem hp, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hm
      · rw [indicator_of_notMem hp, abs_zero]; exact zero_le_one
    rw [abs_mul]
    calc |c p.1| * _ ≤ B * 1 := mul_le_mul (hcB p.1) hi (abs_nonneg _) hB
      _ = B := mul_one B
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hV]
    have : (fun y => c r * ({0} : Set Level).indicator (fun _ => m⁻¹) y * F (V r)) =
        ({0} : Set Level).indicator (fun _ => c r * m⁻¹ * F (V r)) := by
      funext y
      by_cases hy : y ∈ ({0} : Set Level)
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, zero_mul]
    rw [this, integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul, ← hmdef]
    field_simp

private theorem free_map {D : Trial} (hD : WeakClock D) :
    QuantitativeFollowup.parisiFreeMeasure (imageProfile D) D.s =
      (freeMeasure D).map (varianceMap D) := by
  have hs : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hμ := D.profile.property
  have hv0 : varianceMap D 0 = 0 := hD.2.2.2.2.2.1
  have hvm := vm_meas hD
  have hfloor : imageProfile D ∈ QuantitativePaper.scalarFloor D.s := by
    change ENNReal.ofReal D.s ≤ ((D.profile.val.map (varianceMap D) : Paper.ParisiMeasure) :
      Measure Level) {QuantitativePaper.zeroOverlap}
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hvm (measurableSet_singleton _)]
    exact hμ.trans (measure_mono (by rintro _ rfl; exact hv0))
  let ξ : Measure Level := ENNReal.ofReal D.s • Measure.dirac (0 : Level)
  have hξmap : ξ.map (varianceMap D) = ξ := by
    dsimp [ξ]
    rw [Measure.map_smul, Measure.map_dirac' hvm, hv0]
    exact hvm.aemeasurable
  have : IsFiniteMeasure ξ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hν := QuantitativeFollowup.root_add_parisiFreeMeasure (imageProfile D) D.s hs hfloor
  change ξ + _ = ((D.profile.val.map (varianceMap D) : Paper.ParisiMeasure) : Measure Level) at hν
  rw [ProbabilityMeasure.toMeasure_map,
    ← QuantitativeFollowup.root_add_parisiFreeMeasure D.profile.val D.s hs hμ,
    Measure.map_add _ _ hvm] at hν
  change ξ + _ = ξ.map (varianceMap D) + _ at hν
  rw [hξmap] at hν
  exact (Measure.add_right_inj _ _ _).mp hν

private theorem rep_birth {D : Trial} (hD : WeakClock D) (P : Spine (N h))
    (W : Level → Level → Spine (N h)) (hW : ∀ r z, ren (H D r z) P = W r z)
    (I : Level → Set Level) (hI : MeasurableSet {p : Level × Level | p.2 ∈ I p.1})
    (h0 : ∀ r, (0:Level) ∉ I r) {sz : ℕ} (hP : P.size ≤ sz) :
    Rep D (fun r F => -∫ z in I r, F (W r z) ∂(nativeScalarWeights (imageProfile D) D.s).free)
      1 1 sz := by
  set S := {p : Level × Level | p.2 ∈ I p.1} with hS
  have hvm := vm_meas hD
  have hv0 : varianceMap D 0 = 0 := hD.2.2.2.2.2.1
  refine ⟨1, le_rfl, fun _ => P, fun _ p => -S.indicator (fun _ => (1:ℝ)) (p.1, varianceMap D p.2),
    fun _ => ⟨?_, fun p => ?_, hP⟩, fun r F hF => ?_⟩
  · exact ((measurable_const.indicator hI).comp (measurable_fst.prodMk (hvm.comp measurable_snd))).neg
  · rw [abs_neg]
    by_cases hp : (p.1, varianceMap D p.2) ∈ S
    · rw [indicator_of_mem hp, abs_one]
    · rw [indicator_of_notMem hp, abs_zero]; exact zero_le_one
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    obtain ⟨Bf, hBf⟩ := hF.2
    have hIr : MeasurableSet (I r) := measurable_prodMk_left hI
    have hG : Measurable fun z => F (W r z) := by
      have := meas_F hF (H D r) (H_meas_z D r) P
      simpa only [hW] using this
    have hfun : (fun y => -S.indicator (fun _ => (1:ℝ)) (r, varianceMap D y) *
        F (ren (liftTwo D r y) P)) =
        fun y => -(I r).indicator (fun z => F (W r z)) (varianceMap D y) := by
      funext y
      rw [liftTwo_eq, hW]
      by_cases hy : varianceMap D y ∈ I r
      · rw [indicator_of_mem (show (r, varianceMap D y) ∈ S from hy), indicator_of_mem hy]; ring
      · rw [indicator_of_notMem (show (r, varianceMap D y) ∉ S from hy), indicator_of_notMem hy]
        ring
    rw [hfun]
    have hmeas : Measurable fun y => -(I r).indicator (fun z => F (W r z)) (varianceMap D y) :=
      ((hG.indicator hIr).comp hvm).neg
    have hint : ∀ μ : Measure Level, IsFiniteMeasure μ →
        Integrable (fun y => -(I r).indicator (fun z => F (W r z)) (varianceMap D y)) μ := by
      intro μ _
      refine Integrable.of_bound hmeas.aestronglyMeasurable Bf (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_neg]
      by_cases hy : varianceMap D y ∈ I r
      · rw [indicator_of_mem hy]; exact hBf _
      · rw [indicator_of_notMem hy, abs_zero]; exact (abs_nonneg _).trans (hBf .hole)
    unfold marks
    rw [integral_add_measure (hint _ inferInstance) (hint _ inferInstance), integral_dirac, hv0,
      indicator_of_notMem (h0 r), neg_zero, add_zero, integral_neg]
    change -∫ z in I r, F (W r z) ∂QuantitativeFollowup.parisiFreeMeasure (imageProfile D) D.s = _
    rw [free_map hD, ← integral_indicator hIr,
      integral_map hvm.aemeasurable (hG.indicator hIr).aestronglyMeasurable]

private abbrev Wt (D : Trial) := nativeScalarWeights (imageProfile D) D.s

private theorem left_meas (D : Trial) : Measurable (Wt D).left := by
  apply Monotone.measurable
  intro a b hab
  exact measureReal_mono (Iio_subset_Iio hab)

private theorem right_meas (D : Trial) : Measurable (Wt D).right :=
  (Paper.parisiCDF_measurable _).comp measurable_subtype_coe

private theorem coef_bound (D : Trial) (q : Level) (n K : ℕ) (hn : n ≤ K) :
    |(Wt D).left q - (n:ℝ) * (Wt D).right q| ≤ 1 + K := by
  have hl0 : 0 ≤ (Wt D).left q := measureReal_nonneg
  have hl1 : (Wt D).left q ≤ 1 := by
    change ((imageProfile D : Measure Level)).real (Iio q) ≤ 1
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hr0 : 0 ≤ (Wt D).right q := Paper.parisiCDF_nonneg _ _
  have hr1 : (Wt D).right q ≤ 1 := Paper.parisiCDF_le_one _ _
  have hK : (n:ℝ) ≤ K := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]; constructor <;> nlinarith

private theorem coef_meas {D : Trial} (hD : WeakClock D) (q : Level) (n : ℕ) :
    Measurable fun r => (Wt D).left (H D r 1 q) - (n:ℝ) * (Wt D).right (H D r 1 q) :=
  ((left_meas D).comp (H_meas_r hD 1 q)).sub (((right_meas D).comp (H_meas_r hD 1 q)).const_mul _)

private theorem meas_Ioo {lo hi : Level → Level} (hlo : Measurable lo) (hhi : Measurable hi) :
    MeasurableSet {p : Level × Level | p.2 ∈ Ioo (lo p.1) (hi p.1)} := by
  have h1 : MeasurableSet {p : Level × Level | lo p.1 < p.2} :=
    measurableSet_lt (α := Level) (hlo.comp measurable_fst) measurable_snd
  have h2 : MeasurableSet {p : Level × Level | p.2 < hi p.1} :=
    measurableSet_lt (α := Level) measurable_snd (hhi.comp measurable_fst)
  exact h1.inter h2

private theorem meas_Ioc {lo : Level → Level} (hlo : Measurable lo) :
    MeasurableSet {p : Level × Level | p.2 ∈ Ioc (lo p.1) 1} := by
  have h1 : MeasurableSet {p : Level × Level | lo p.1 < p.2} :=
    measurableSet_lt (α := Level) (hlo.comp measurable_fst) measurable_snd
  have h2 : MeasurableSet {p : Level × Level | p.2 ≤ 1} :=
    measurableSet_le (α := Level) measurable_snd measurable_const
  exact h1.inter h2

private theorem zero_Ioo (a b : Level) : (0:Level) ∉ Ioo a b :=
  fun hz => not_lt.mpr (show (0:Level) ≤ a from a.2.1) hz.1

private theorem zero_Ioc (a b : Level) : (0:Level) ∉ Ioc a b :=
  fun hz => not_lt.mpr (show (0:Level) ≤ a from a.2.1) hz.1

private theorem tree_fix (D : Trial) (r z : Level) (T : Tree h)
    (hT : (1:Level) ∉ T.forkNodes) :
    T.retimeClocks (H D r z) = T.retimeClocks (H D r 1) :=
  CompactTree.retime_congr_forkNodes _ _ T (fun p hp => H_ne D r z 1 p (fun e => hT (e ▸ hp)))

private theorem forest_fix (D : Trial) (r z : Level) (cs : CompactForest (N h))
    (hT : (1:Level) ∉ CompactTree.forestForkNodes cs) :
    cs.retimeClocks (H D r z) = cs.retimeClocks (H D r 1) :=
  CompactForest.retime_congr_forkNodes _ _ cs (fun p hp => H_ne D r z 1 p (fun e => hT (e ▸ hp)))

private theorem length_le_size (cs : CompactForest (N h)) : cs.length ≤ cs.size := by
  induction cs using CompactForest.rec (motive_1 := fun T => 1 ≤ T.size) with
  | leaf => simp [CompactTree.size]
  | fork q cs _ => simp [CompactTree.size]
  | nil => simp [CompactForest.length, CompactForest.size]
  | cons t ts ht ih => simp only [CompactForest.length, CompactForest.size]; omega

mutual
  private theorem rep_tree {D : Trial} (hD : WeakClock D) (x : N h) (K : ℕ) (T : Tree h)
      (hT : (1:Level) ∉ T.forkNodes) (hK : T.size ≤ K)
      (lo : Level → Level) (hlo : Measurable lo)
      (C : Tree h → Spine (N h)) (Cr : Level → Tree h → Spine (N h))
      (hC : ∀ r z U, ren (H D r z) (C U) = Cr r (U.retimeClocks (H D r z)))
      (c : ℕ) (hc : ∀ U, (C U).size = c + U.size) :
      Rep D (fun r F => CompactTree.choose (Wt D) x (lo r) (T.retimeClocks (H D r 1))
        (fun U => F (Cr r U))) (2 * T.size) (1 + K) (c + T.size + 2) := by
    cases T with
    | leaf A =>
      have h1 := rep_atom D (C (.leaf (x ::ₘ A))) (fun r => Cr r (.leaf (x ::ₘ A)))
        (fun r y => by rw [liftTwo_eq, hC]; rfl) (fun _ => 1) measurable_const
        (B := 1 + K) (fun _ => by rw [abs_one]; linarith) (sz := c + CompactTree.size (.leaf A) + 2)
        (by rw [hc]; simp [CompactTree.size])
      have h2 := rep_birth hD (C (CompactTree.branchAt 1 x (.leaf A)))
        (fun r z => Cr r (CompactTree.branchAt z x (.leaf A)))
        (fun r z => by rw [hC, CompactTree.retimeBranch, H_one]; rfl)
        (fun r => Ioc (lo r) 1) (meas_Ioc hlo) (fun r => zero_Ioc _ _)
        (sz := c + CompactTree.size (.leaf A) + 2)
        (by rw [hc]; simp [CompactTree.size, CompactTree.branchAt, CompactTree.twig, CompactForest.size])
      refine ((h1.add (h2.mono le_rfl (by linarith) le_rfl)).mono (by simp [CompactTree.size])
        le_rfl le_rfl).congr ?_
      intro r F _
      simp only [CompactTree.retimeClocks, CompactTree.choose]
      ring
    | fork q cs =>
      simp only [CompactTree.forkNodes, Finset.mem_insert, not_or] at hT
      obtain ⟨hq, hcs⟩ := hT
      have hq' : q ≠ 1 := fun e => hq e.symm
      have hKc : cs.size ≤ K := by simp only [CompactTree.size] at hK; omega
      have h1 := rep_forest hD x K cs hcs hKc (fun r => H D r 1 q) (H_meas_r hD 1 q)
        (fun ds => C (.fork q ds)) (fun r ds => Cr r (.fork (H D r 1 q) ds))
        (fun r z U => by rw [hC]; simp only [CompactTree.retimeClocks, H_ne D r z 1 q hq'])
        (c + 1) (fun U => by rw [hc]; simp only [CompactTree.size]; omega)
      have h2 := rep_atom D (C (.fork q (.cons (.twig x) cs)))
        (fun r => Cr r (.fork (H D r 1 q) (.cons (.twig x) (cs.retimeClocks (H D r 1)))))
        (fun r y => by
          rw [liftTwo_eq, hC]
          simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, CompactTree.retimeTwig,
            H_ne D r _ 1 q hq', forest_fix D r _ cs hcs])
        _ (coef_meas hD q cs.length) (fun r => coef_bound D _ _ K ((length_le_size cs).trans hKc))
        (sz := c + CompactTree.size (.fork q cs) + 2)
        (by rw [hc]; simp only [CompactTree.size, CompactForest.size, CompactTree.twig]; omega)
      have h3 := rep_birth hD (C (CompactTree.branchAt 1 x (.fork q cs)))
        (fun r z => Cr r (CompactTree.branchAt z x (.fork (H D r 1 q) (cs.retimeClocks (H D r 1)))))
        (fun r z => by
          rw [hC, CompactTree.retimeBranch, H_one]
          simp only [CompactTree.retimeClocks, H_ne D r z 1 q hq', forest_fix D r z cs hcs])
        (fun r => Ioo (lo r) (H D r 1 q)) (meas_Ioo hlo (H_meas_r hD 1 q)) (fun r => zero_Ioo _ _)
        (sz := c + CompactTree.size (.fork q cs) + 2)
        (by rw [hc]; simp only [CompactTree.size, CompactTree.branchAt, CompactTree.twig,
          CompactForest.size]; omega)
      refine (((h1.mono le_rfl le_rfl (by simp only [CompactTree.size]; omega)).add h2).add
        (h3.mono le_rfl (by linarith) le_rfl)).mono
        (by simp only [CompactTree.size]; omega) le_rfl le_rfl |>.congr ?_
      intro r F _
      simp only [CompactTree.retimeClocks, CompactTree.choose, CompactForest.retimeLength]
      ring
  termination_by structural T

  private theorem rep_forest {D : Trial} (hD : WeakClock D) (x : N h) (K : ℕ)
      (cs : CompactForest (N h))
      (hT : (1:Level) ∉ CompactTree.forestForkNodes cs) (hK : cs.size ≤ K)
      (lo : Level → Level) (hlo : Measurable lo)
      (C : CompactForest (N h) → Spine (N h)) (Cr : Level → CompactForest (N h) → Spine (N h))
      (hC : ∀ r z U, ren (H D r z) (C U) = Cr r (U.retimeClocks (H D r z)))
      (c : ℕ) (hc : ∀ U, (C U).size = c + U.size) :
      Rep D (fun r F => CompactTree.chooseChildren (Wt D) x (lo r) (cs.retimeClocks (H D r 1))
        (fun U => F (Cr r U))) (2 * cs.size) (1 + K) (c + cs.size + 2) := by
    cases cs with
    | nil =>
      refine (Rep.zero D (1 + K) _).congr ?_
      intro r F _
      simp only [CompactForest.retimeClocks, CompactTree.chooseChildren]
    | cons t ts =>
      simp only [CompactTree.forestForkNodes, Finset.mem_union, not_or] at hT
      obtain ⟨ht, hts⟩ := hT
      have hKt : t.size ≤ K := by simp only [CompactForest.size] at hK; omega
      have hKs : ts.size ≤ K := by simp only [CompactForest.size] at hK; omega
      have h1 := rep_tree hD x K t ht hKt lo hlo
        (fun u => C (.cons u ts)) (fun r u => Cr r (.cons u (ts.retimeClocks (H D r 1))))
        (fun r z U => by rw [hC]; simp only [CompactForest.retimeClocks, forest_fix D r z ts hts])
        (c + ts.size) (fun U => by rw [hc]; simp only [CompactForest.size]; omega)
      have h2 := rep_forest hD x K ts hts hKs lo hlo
        (fun us => C (.cons t us)) (fun r us => Cr r (.cons (t.retimeClocks (H D r 1)) us))
        (fun r z U => by rw [hC]; simp only [CompactForest.retimeClocks, tree_fix D r z t ht])
        (c + t.size) (fun U => by rw [hc]; simp only [CompactForest.size]; omega)
      refine ((h1.mono le_rfl le_rfl (by simp only [CompactForest.size]; omega)).add
        (h2.mono le_rfl le_rfl (by simp only [CompactForest.size]; omega))).mono
        (by simp only [CompactForest.size]; omega) le_rfl le_rfl |>.congr ?_
      intro r F _
      simp only [CompactForest.retimeClocks, CompactTree.chooseChildren]
  termination_by structural cs
end

private def SNo : Spine (N h) → Prop
  | .hole => True
  | .fork q L S R => q ≠ 1 ∧ (1:Level) ∉ CompactTree.forestForkNodes L ∧ SNo S ∧
      (1:Level) ∉ CompactTree.forestForkNodes R

private theorem ffn_append (L R : CompactForest (N h)) :
    CompactTree.forestForkNodes (L.append R) =
      CompactTree.forestForkNodes L ∪ CompactTree.forestForkNodes R := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp [CompactForest.append, CompactTree.forestForkNodes]
  | cons t ts _ ih =>
    simp [CompactForest.append, CompactTree.forestForkNodes, ih, Finset.union_assoc]

private theorem sno_of (S : Spine (N h)) (T : Tree h) (hS : (1:Level) ∉ (S.plug T).forkNodes) :
    SNo S := by
  induction S with
  | hole => trivial
  | fork q L S R ih =>
    simp only [Spine.plug, CompactTree.forkNodes, ffn_append, CompactTree.forestForkNodes,
      Finset.mem_insert, Finset.mem_union, not_or] at hS
    exact ⟨fun e => hS.1 e.symm, hS.2.1, ih hS.2.2.1, hS.2.2.2⟩

private theorem spine_fix (D : Trial) (r z : Level) (S : Spine (N h)) (hS : SNo S) :
    ren (H D r z) S = ren (H D r 1) S := by
  induction S with
  | hole => rfl
  | fork q L S R ih =>
    obtain ⟨hq, hL, hS', hR⟩ := hS
    simp only [ren, H_ne D r z 1 q hq, forest_fix D r z L hL, forest_fix D r z R hR, ih hS']

private theorem rep_spine {D : Trial} (hD : WeakClock D) (x : N h) (K : ℕ) (S : Spine (N h))
    (hS : SNo S) (hK : S.size ≤ K) (lo : Level → Level) (hlo : Measurable lo)
    (C : Spine (N h) → Spine (N h)) (Cr : Level → Spine (N h) → Spine (N h))
    (hC : ∀ r z U, ren (H D r z) (C U) = Cr r (ren (H D r z) U))
    (c : ℕ) (hc : ∀ U, (C U).size = c + U.size) :
    Rep D (fun r F => (ren (H D r 1) S).outside (Wt D) x (lo r) (fun U => F (Cr r U)))
      (2 * S.size) (1 + K) (c + S.size + 2) := by
  induction S generalizing lo C Cr c with
  | hole =>
    refine (Rep.zero D (1 + K) _).congr ?_
    intro r F _
    simp only [ren, Spine.outside]
  | fork q L S R ih =>
    obtain ⟨hq, hL, hS', hR⟩ := hS
    have hsz : (Spine.fork q L S R).size = 1 + L.size + S.size + R.size := rfl
    rw [hsz] at hK ⊢
    have h1 := ih hS' (by omega) (fun r => H D r 1 q) (H_meas_r hD 1 q)
      (fun u => C (.fork q L u R))
      (fun r u => Cr r (.fork (H D r 1 q) (L.retimeClocks (H D r 1)) u (R.retimeClocks (H D r 1))))
      (fun r z U => by
        rw [hC]; simp only [ren, H_ne D r z 1 q hq, forest_fix D r z L hL, forest_fix D r z R hR])
      (c + 1 + L.size + R.size) (fun U => by rw [hc]; simp only [Spine.size]; omega)
    have h2 := rep_forest hD x K L hL (by omega) (fun r => H D r 1 q) (H_meas_r hD 1 q)
      (fun U => C (.fork q U S R))
      (fun r U => Cr r (.fork (H D r 1 q) U (ren (H D r 1) S) (R.retimeClocks (H D r 1))))
      (fun r z U => by
        rw [hC]; simp only [ren, H_ne D r z 1 q hq, spine_fix D r z S hS', forest_fix D r z R hR])
      (c + 1 + S.size + R.size) (fun U => by rw [hc]; simp only [Spine.size]; omega)
    have h3 := rep_forest hD x K R hR (by omega) (fun r => H D r 1 q) (H_meas_r hD 1 q)
      (fun U => C (.fork q L S U))
      (fun r U => Cr r (.fork (H D r 1 q) (L.retimeClocks (H D r 1)) (ren (H D r 1) S) U))
      (fun r z U => by
        rw [hC]; simp only [ren, H_ne D r z 1 q hq, spine_fix D r z S hS', forest_fix D r z L hL])
      (c + 1 + L.size + S.size) (fun U => by rw [hc]; simp only [Spine.size]; omega)
    have hlen : L.length + (1 + R.length) ≤ K := by
      have := length_le_size L; have := length_le_size R; omega
    have h4 := rep_atom D (C (.fork q (.cons (.twig x) L) S R))
      (fun r => Cr r (.fork (H D r 1 q) (.cons (.twig x) (L.retimeClocks (H D r 1)))
        (ren (H D r 1) S) (R.retimeClocks (H D r 1))))
      (fun r y => by
        rw [liftTwo_eq, hC]
        simp only [ren, CompactForest.retimeClocks, CompactTree.retimeTwig,
          H_ne D r _ 1 q hq, forest_fix D r _ L hL, forest_fix D r _ R hR, spine_fix D r _ S hS'])
      _ (coef_meas hD q (L.length + (1 + R.length))) (fun r => coef_bound D _ _ K hlen)
      (sz := c + (1 + L.size + S.size + R.size) + 2)
      (by rw [hc]; simp only [Spine.size, CompactForest.size, CompactTree.size, CompactTree.twig]
          omega)
    have h5 := rep_birth hD (C ((Spine.fork q L S R).lb x 1))
      (fun r z => Cr r ((Spine.fork (H D r 1 q) (L.retimeClocks (H D r 1)) (ren (H D r 1) S)
        (R.retimeClocks (H D r 1))).lb x z))
      (fun r z => by
        rw [hC]
        simp only [Spine.lb, ren, CompactForest.retimeClocks, CompactTree.retimeTwig, H_one,
          H_ne D r z 1 q hq, forest_fix D r z L hL, forest_fix D r z R hR, spine_fix D r z S hS'])
      (fun r => Ioo (lo r) (H D r 1 q)) (meas_Ioo hlo (H_meas_r hD 1 q)) (fun r => zero_Ioo _ _)
      (sz := c + (1 + L.size + S.size + R.size) + 2)
      (by rw [hc]; simp only [Spine.lb, Spine.size, CompactForest.size, CompactTree.size,
          CompactTree.twig]; omega)
    refine ((((((h1.mono le_rfl le_rfl (by omega)).add (h2.mono le_rfl le_rfl (by omega))).add
      (h3.mono le_rfl le_rfl (by omega))).add h4).add
      (h5.mono le_rfl (by linarith) le_rfl)).mono (by omega) le_rfl le_rfl).congr ?_
    intro r F _
    simp only [ren, Spine.outside, CompactForest.retimeLength]
    ring

public theorem MovingSingle : SKSharp.MovingPlacement.MovingSingleStatement := by
  intro s n x f h a S hS
  have hD : WeakClock x.D := f.hc
  have hno := sno_of S _ hS
  obtain ⟨m, hm, P, A, hb, he⟩ := rep_spine hD a S.size S hno le_rfl (fun _ => 0) measurable_const
    id (fun _ => id) (fun _ _ _ => rfl) 0 (fun U => by simp)
  refine ⟨m, by omega, P, A, fun i => ⟨(hb i).1, fun z => ((hb i).2.1 z).trans ?_, ?_⟩,
    fun r F hF => ?_⟩
  · unfold cellMass
    have h0 : (0:ℝ) ≤ S.size := Nat.cast_nonneg _
    nlinarith
  · have := (hb i).2.2; omega
  · rw [← he r F hF, liftTwo_eq, spine_fix x.D r _ S hno]
    rfl

end
end SKSharp.Short.Proofs
