module
public import SX.Short.Statements.ShiftArms

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical

private lemma sbp_price_mono (d : ℕ) {a k : ℕ} (h : a ≤ k) :
    SKSharp.Sides.price d a ≤ SKSharp.Sides.price d k := by
  unfold SKSharp.Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma sbp_env_bound {L : StieltjesFunction Level} {ν : Measure Level}
    [IsFiniteMeasure ν] [IsFiniteMeasure L.measure]
    (hL : L.measure.real univ ≤ 1) {f : Level → ℝ} (hfm : Measurable f) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ q, |f q| ≤ C) (l r : Level) :
    |SKSharp.Moving.envelope L ν f l r| ≤ 4 * C * ν.real univ := by
  have hcut : ∀ s : Set Level, |∫ q in s, f q ∂ν| ≤ C * ν.real univ := by
    intro s
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := ν.restrict s) (C := C)
      (ae_of_all _ fun q => ?_)).trans ?_
    · rw [Real.norm_eq_abs]; exact hC q
    · rw [measureReal_restrict_apply_univ]
      exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ s)) hC0
  have hfi : Integrable f ν :=
    Integrable.of_bound hfm.aestronglyMeasurable C (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact hC q)
  have hvar : ∫ q, |SKSharp.Moving.leftValue ν f q| ∂L.measure ≤ C * ν.real univ := by
    have hlv : ∀ q, |SKSharp.Moving.leftValue ν f q| ≤ C * ν.real univ :=
      fun q => hcut (Iio q)
    have hmono := integral_mono (SKSharp.Moving.leftValue_int hfi L.measure).abs
      (integrable_const (C * ν.real univ)) hlv
    rw [integral_const, smul_eq_mul] at hmono
    refine hmono.trans ?_
    exact mul_le_of_le_one_left (mul_nonneg hC0 measureReal_nonneg) hL
  have hv0 : 0 ≤ ∫ q, |SKSharp.Moving.leftValue ν f q| ∂L.measure :=
    integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg (SKSharp.Moving.envelope_nonneg L ν f l r)]
  unfold SKSharp.Moving.envelope SKSharp.Moving.variationIntegral
  have h1 := hcut (Iic l)
  have h2 := hcut (Iic r)
  linarith

private lemma sbp_mul_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {H g : Ω → ℝ} (hHm : AEStronglyMeasurable H P) {K Cg : ℝ}
    (hHK : ∀ᵐ ω ∂P, |H ω| ≤ K) (hg : Measurable g) (hgC : ∀ ω, |g ω| ≤ Cg) :
    Integrable (fun ω => H ω * g ω) P := by
  refine Integrable.of_bound (hHm.mul hg.aestronglyMeasurable) (|K| * |Cg|) ?_
  filter_upwards [hHK] with ω hω
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hω.trans (le_abs_self K)) ((hgC ω).trans (le_abs_self Cg))
    (abs_nonneg _) (abs_nonneg _)

private lemma sbp_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H E Ga Gb : Ω → ℝ} (hH0 : ∀ ω, 0 ≤ H ω) (hsel : ∀ ω, E ω = Ga ω ∨ E ω = Gb ω)
    (hint : Integrable (fun ω => H ω * (Ga ω ^ 2 + Gb ω ^ 2)) P) :
    ∫ ω, H ω * (E ω) ^ 2 ∂P ≤ ∫ ω, H ω * (Ga ω ^ 2 + Gb ω ^ 2) ∂P := by
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (hH0 ω) (sq_nonneg _))
    hint (ae_of_all _ fun ω => ?_)
  have hsq : E ω ^ 2 ≤ Ga ω ^ 2 + Gb ω ^ 2 := by
    rcases hsel ω with h | h <;> rw [h] <;> nlinarith [sq_nonneg (Ga ω), sq_nonneg (Gb ω)]
  exact mul_le_mul_of_nonneg_left hsq (hH0 ω)

private lemma sbp_key {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {L : StieltjesFunction Level} [IsFiniteMeasure L.measure]
    (hL : L.measure.real univ ≤ 1)
    {ν : Measure Level} [IsFiniteMeasure ν] {F : Level → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) (hFb : ∀ x ω, |F x ω| ≤ 8)
    {A : Level → Level → ℝ} {W H : Ω → ℝ} {B M : ℝ}
    (hA : SKSharp.Moving.Rectangle L L B A) (hLc : Continuous L)
    (hW : Measurable W) (hWM : ∀ ω, |W ω| ≤ M)
    (hWH : ∀ᵐ ω ∂P, |W ω| ≤ H ω) (hH0 : ∀ ω, 0 ≤ H ω)
    (hHm : AEStronglyMeasurable H P) {K : ℝ} (hHK : ∀ᵐ ω ∂P, |H ω| ≤ K)
    {l r c d : Level} (hlr : l ≤ r) (hcd : c ≤ d) (hB : 0 ≤ B) :
    |SKSharp.Moving.mixedIntegral P (ν.restrict (Ioc l r)) (ν.restrict (Ioc c d)) A W F F|
      ≤ B * ((1/2) * ((∫ ω, H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) l r) ^ 2 ∂P)
        + (∫ ω, H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) c d) ^ 2 ∂P))) := by
  have hK1 : (0:ℝ) ≤ 4 * 8 * ν.real univ := mul_nonneg (by norm_num) measureReal_nonneg
  have hm1 : Measurable (fun ω => SKSharp.Moving.envelope L ν (fun x => F x ω) l r) :=
    SKSharp.Moving.envelope_meas hF l r
  have hm2 : Measurable (fun ω => SKSharp.Moving.envelope L ν (fun x => F x ω) c d) :=
    SKSharp.Moving.envelope_meas hF c d
  have hb1 : ∀ ω, |SKSharp.Moving.envelope L ν (fun x => F x ω) l r| ≤ 4 * 8 * ν.real univ :=
    fun ω => sbp_env_bound hL (hF.comp (measurable_prodMk_right (y := ω))) (by norm_num)
      (fun q => hFb q ω) l r
  have hb2 : ∀ ω, |SKSharp.Moving.envelope L ν (fun x => F x ω) c d| ≤ 4 * 8 * ν.real univ :=
    fun ω => sbp_env_bound hL (hF.comp (measurable_prodMk_right (y := ω))) (by norm_num)
      (fun q => hFb q ω) c d
  set K1 : ℝ := 4 * 8 * ν.real univ with hK1def

  have hmeasAbs1 : Measurable (fun ω => |SKSharp.Moving.envelope L ν (fun x => F x ω) l r|) :=
    continuous_abs.measurable.comp hm1
  have hmeasAbs2 : Measurable (fun ω => |SKSharp.Moving.envelope L ν (fun x => F x ω) c d|) :=
    continuous_abs.measurable.comp hm2
  have hi_main : Integrable (fun ω => H ω *
      (|SKSharp.Moving.envelope L ν (fun x => F x ω) l r| *
        |SKSharp.Moving.envelope L ν (fun x => F x ω) c d|)) P := by
    refine sbp_mul_integrable hHm hHK ((hmeasAbs1.mul hmeasAbs2)) (Cg := K1 * K1) ?_
    intro ω
    rw [abs_mul, abs_abs, abs_abs]
    exact mul_le_mul (hb1 ω) (hb2 ω) (abs_nonneg _) hK1
  have hi1 : Integrable (fun ω => H ω *
      (SKSharp.Moving.envelope L ν (fun x => F x ω) l r) ^ 2) P := by
    refine sbp_mul_integrable hHm hHK (hm1.pow_const 2) (Cg := K1 * K1) ?_
    intro ω
    rw [abs_pow, sq]
    exact mul_le_mul (hb1 ω) (hb1 ω) (abs_nonneg _) hK1
  have hi2 : Integrable (fun ω => H ω *
      (SKSharp.Moving.envelope L ν (fun x => F x ω) c d) ^ 2) P := by
    refine sbp_mul_integrable hHm hHK (hm2.pow_const 2) (Cg := K1 * K1) ?_
    intro ω
    rw [abs_pow, sq]
    exact mul_le_mul (hb2 ω) (hb2 ω) (abs_nonneg _) hK1

  have h1 := SKSharp.Moving.mixedIntegral_price hA hLc hF hF hFb hFb hW hWM hWH hlr hcd hi_main

  have hpt : ∀ ω, H ω * (|SKSharp.Moving.envelope L ν (fun x => F x ω) l r| *
      |SKSharp.Moving.envelope L ν (fun x => F x ω) c d|) ≤
      (1/2) * (H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) l r) ^ 2 +
        H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) c d) ^ 2) := by
    intro ω
    have hsq : |SKSharp.Moving.envelope L ν (fun x => F x ω) l r| *
        |SKSharp.Moving.envelope L ν (fun x => F x ω) c d| ≤
        (SKSharp.Moving.envelope L ν (fun x => F x ω) l r ^ 2 +
          SKSharp.Moving.envelope L ν (fun x => F x ω) c d ^ 2) / 2 := by
      nlinarith [sq_abs (SKSharp.Moving.envelope L ν (fun x => F x ω) l r),
        sq_abs (SKSharp.Moving.envelope L ν (fun x => F x ω) c d),
        sq_nonneg (|SKSharp.Moving.envelope L ν (fun x => F x ω) l r| -
          |SKSharp.Moving.envelope L ν (fun x => F x ω) c d|)]
    have := mul_le_mul_of_nonneg_left hsq (hH0 ω)
    linarith [this]
  have hint : ∫ ω, H ω * (|SKSharp.Moving.envelope L ν (fun x => F x ω) l r| *
      |SKSharp.Moving.envelope L ν (fun x => F x ω) c d|) ∂P ≤
      (1/2) * ((∫ ω, H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) l r) ^ 2 ∂P)
        + (∫ ω, H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) c d) ^ 2 ∂P)) := by
    calc _ ≤ ∫ ω, (1/2) * (H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) l r) ^ 2 +
          H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) c d) ^ 2) ∂P :=
          integral_mono hi_main ((hi1.add hi2).const_mul (1/2)) hpt
      _ = _ := by rw [integral_const_mul, integral_add hi1 hi2]
  calc _ ≤ B * ∫ ω, H ω * (|SKSharp.Moving.envelope L ν (fun x => F x ω) l r| *
      |SKSharp.Moving.envelope L ν (fun x => F x ω) c d|) ∂P := h1
    _ ≤ B * ((1/2) * ((∫ ω, H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) l r) ^ 2 ∂P)
        + (∫ ω, H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) c d) ^ 2 ∂P))) :=
        mul_le_mul_of_nonneg_left hint hB

private lemma sbp_late_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {L : StieltjesFunction Level} [IsFiniteMeasure L.measure] (hL : L.measure.real univ ≤ 1)
    {ν : Measure Level} [IsFiniteMeasure ν] {F : Level → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) (hFb : ∀ x ω, |F x ω| ≤ 8)
    {H : Ω → ℝ} {K : ℝ} (hHm : AEStronglyMeasurable H P) (hHK : ∀ᵐ ω ∂P, |H ω| ≤ K)
    (a b c d : Level) :
    Integrable (fun ω => H ω * (SKSharp.Moving.envelope L ν (fun x => F x ω) a b ^ 2 +
      SKSharp.Moving.envelope L ν (fun x => F x ω) c d ^ 2)) P := by
  have hK1 : (0:ℝ) ≤ 4 * 8 * ν.real univ := mul_nonneg (by norm_num) measureReal_nonneg
  have hbd : ∀ p q ω, |SKSharp.Moving.envelope L ν (fun x => F x ω) p q| ≤ 4 * 8 * ν.real univ :=
    fun p q ω => sbp_env_bound hL (hF.comp (measurable_prodMk_right (y := ω))) (by norm_num)
      (fun q' => hFb q' ω) p q
  have hm : ∀ p q, Measurable (fun ω => SKSharp.Moving.envelope L ν (fun x => F x ω) p q) :=
    fun p q => SKSharp.Moving.envelope_meas hF p q
  refine sbp_mul_integrable hHm hHK (((hm a b).pow_const 2).add ((hm c d).pow_const 2))
    (Cg := 2 * ((4 * 8 * ν.real univ) * (4 * 8 * ν.real univ))) ?_
  intro ω
  have e1 : |SKSharp.Moving.envelope L ν (fun x => F x ω) a b ^ 2| ≤
      (4 * 8 * ν.real univ) * (4 * 8 * ν.real univ) := by
    rw [abs_pow, sq]; exact mul_le_mul (hbd a b ω) (hbd a b ω) (abs_nonneg _) hK1
  have e2 : |SKSharp.Moving.envelope L ν (fun x => F x ω) c d ^ 2| ≤
      (4 * 8 * ν.real univ) * (4 * 8 * ν.real univ) := by
    rw [abs_pow, sq]; exact mul_le_mul (hbd c d ω) (hbd c d ω) (abs_nonneg _) hK1
  exact (abs_add_le _ _).trans (by linarith)

private lemma sbp_side_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (z : Z)
    (ω : SKSharp.Path.Point x.D) : 0 ≤ u.side f w z ω := by
  unfold ShortRun.side ShortRun.avg SKSharp.jointSideAverage
  exact integral_nonneg fun _ => abs_nonneg _

private lemma sbp_early_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (y : Level) (z : Z) :
    0 ≤ u.early f w y z := by
  unfold ShortRun.early
  split_ifs
  · refine integral_nonneg fun ω => mul_nonneg (sbp_side_nonneg u f w z ω) ?_
    unfold SKSharp.Path.read
    exact integral_nonneg fun σ => sq_nonneg _
  · exact le_rfl

private lemma sbp_late_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (l r : Level) (z : Z) :
    0 ≤ u.late f w l r z := by
  unfold ShortRun.late
  dsimp only
  exact integral_nonneg fun ω =>
    mul_nonneg (sbp_side_nonneg u f w z ω) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma sbp_joins_nonneg {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
    (R : ShortRoute (u.len w)) (L : List Level) (σ : Heat.Placement.Times) (U : Z → ℝ)
    (z : Z) (hU : 0 ≤ U z) : 0 ≤ u.joins f w R L σ U z := by
  unfold ShortRun.joins
  refine add_nonneg hU (List.sum_nonneg ?_)
  intro y hy
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hy
  exact sbp_early_nonneg u f w _ z

private lemma sbp_perz {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
    (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))
    {a0 k : ℕ} (hak : a0 ≤ k) (U : Z → ℝ) (z : Z) (hU : 0 ≤ U z)
    (σ : Heat.Placement.Times) (t v a' b' c' l' : Level)
    (hB : u.BoxChart f w d R a0 z σ t v a' b' c' l') :
    |u.piece f w d R z [t, v] σ| ≤ SKSharp.Sides.price w.length k *
      (u.joins f w R [t, v] σ U z + u.late f w a' b' z + u.late f w c' l' z) := by
  have hjoin := sbp_joins_nonneg u f w R [t, v] σ U z hU
  have hL1 := sbp_late_nonneg u f w a' b' z
  have hL2 := sbp_late_nonneg u f w c' l' z
  have hpk : 0 ≤ SKSharp.Sides.price w.length k := (SKSharp.Sides.price_pos _ _).le
  have hBa : 0 ≤ SKSharp.Sides.price w.length a0 := (SKSharp.Sides.price_pos _ _).le
  have hmono := sbp_price_mono w.length hak
  have hRHS : 0 ≤ SKSharp.Sides.price w.length k *
      (u.joins f w R [t, v] σ U z + u.late f w a' b' z + u.late f w c' l' z) :=
    mul_nonneg hpk (by linarith)
  unfold ShortRun.BoxChart at hB
  dsimp only at hB
  rcases hB with hX0 | ⟨S, i, j, g, hPre, hi_c, hi_lo, hi_hi, hj_c, hj_lo, hj_hi, hRect, hXeq⟩
  · rw [hX0, abs_zero]; exact hRHS
  · have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
    have hfin : IsFiniteMeasure (freeMeasure x.D) := by unfold freeMeasure; infer_instance
    have : IsFiniteMeasure x.future := by unfold ShortCase.future; infer_instance
    have hLmass : (ShortRun.upperClock f).measure.real univ ≤ 1 :=
      SKSharp.Heat.Sites.placementClock_mass x.D f.hc x.geometry.2.2.1
    have hLc : Continuous (ShortRun.upperClock f) :=
      SKSharp.Heat.Sites.placementClock_continuous x.D f.hc x.geometry.2.2.1
    have hF : Measurable (Function.uncurry (u.forecast f w z)) :=
      SKSharp.Moving.forecastDiff_meas hN f.ht.1 (u.lo w z) (u.hi w z)
    have hFb : ∀ q ω, |u.forecast f w z q ω| ≤ 8 :=
      fun q ω => SKSharp.Moving.forecastDiff_bound hN f.ht.1 (u.lo w z) (u.hi w z) q ω

    obtain ⟨M, hM⟩ : ∃ M, ∀ g', |u.centered f w z g'| ≤ M := by
      obtain ⟨g0, hg0⟩ := Finite.exists_max (fun g' => |u.centered f w z g'|)
      exact ⟨_, fun g' => hg0 g'⟩
    have hW : Measurable (fun ω : SKSharp.Path.Point x.D =>
        SKSharp.Heat.Sites.rawPrefixRead x.D S (u.centered f w z) ω) :=
      (SKSharp.Heat.Sites.rawPrefixRead_measurable x.D S (u.centered f w z)).nullMeasurable.measurable'
    have hWM : ∀ ω, |SKSharp.Heat.Sites.rawPrefixRead x.D S (u.centered f w z) ω| ≤ M :=
      fun ω => by
        have := SKSharp.Heat.Sites.rawPrefixRead_bound x.D S (u.centered f w z)
          (C := M) (fun g' => by rw [Real.norm_eq_abs]; exact hM g') ω
        rwa [Real.norm_eq_abs] at this
    have hle : ∀ ω, |SKSharp.Heat.Sites.rawPrefixRead x.D S (u.centered f w z) ω| ≤
        SKSharp.Heat.Sites.rawPrefixRead x.D S (fun g' => |u.centered f w z g'|) ω := by
      intro ω
      unfold SKSharp.Heat.Sites.rawPrefixRead
      exact abs_integral_le_integral_abs
    have hWH : ∀ᵐ ω ∂SKSharp.Path.law x.D,
        |SKSharp.Heat.Sites.rawPrefixRead x.D S (u.centered f w z) ω| ≤ u.side f w z ω := by
      filter_upwards [hPre] with ω hω
      exact (hle ω).trans hω.le
    have hHK : ∀ᵐ ω ∂SKSharp.Path.law x.D, |u.side f w z ω| ≤ M := by
      filter_upwards [hPre] with ω hω
      rw [← hω]
      have := SKSharp.Heat.Sites.rawPrefixRead_bound x.D S (fun g' => |u.centered f w z g'|)
        (C := M) (fun g' => by rw [Real.norm_eq_abs, abs_abs]; exact hM g') ω
      rwa [Real.norm_eq_abs] at this
    have hrawPt : Measurable (fun ω : SKSharp.Path.Point x.D =>
        SKSharp.Heat.Sites.rawPrefixRead x.D S (fun g' => |u.centered f w z g'|) ω) :=
      (SKSharp.Heat.Sites.rawPrefixRead_measurable x.D S
        (fun g' => |u.centered f w z g'|)).nullMeasurable.measurable'
    have hHm : AEStronglyMeasurable (u.side f w z) (SKSharp.Path.law x.D) :=
      hrawPt.aestronglyMeasurable.congr hPre
    have hH0 : ∀ ω, 0 ≤ u.side f w z ω := fun ω => sbp_side_nonneg u f w z ω
    have hkey := sbp_key (ν := x.future) hLmass hF hFb hRect hLc hW hWM hWH hH0 hHm hHK
      hi_hi hj_hi hBa
    have hI1 : ∫ ω, u.side f w z ω * (SKSharp.Moving.envelope (ShortRun.upperClock f) x.future
        (fun q => u.forecast f w z q ω) i b') ^ 2 ∂SKSharp.Path.law x.D ≤ u.late f w a' b' z := by
      have hint := sbp_late_int (ν := x.future) (K := M) hLmass hF hFb hHm hHK a' b' (u.hi w z) b'
      unfold ShortRun.late
      dsimp only
      rcases hi_c with rfl | rfl
      · exact sbp_sq_le hH0 (fun ω => Or.inl rfl) hint
      · exact sbp_sq_le hH0 (fun ω => Or.inr rfl) hint
    have hI2 : ∫ ω, u.side f w z ω * (SKSharp.Moving.envelope (ShortRun.upperClock f) x.future
        (fun q => u.forecast f w z q ω) j l') ^ 2 ∂SKSharp.Path.law x.D ≤ u.late f w c' l' z := by
      have hint := sbp_late_int (ν := x.future) (K := M) hLmass hF hFb hHm hHK c' l' (u.hi w z) l'
      unfold ShortRun.late
      dsimp only
      rcases hj_c with rfl | rfl
      · exact sbp_sq_le hH0 (fun ω => Or.inl rfl) hint
      · exact sbp_sq_le hH0 (fun ω => Or.inr rfl) hint
    rw [hXeq]
    unfold Moving.bothLater
    refine le_trans hkey ?_
    calc _ ≤ SKSharp.Sides.price w.length a0 *
          ((1/2) * (u.late f w a' b' z + u.late f w c' l' z)) := by gcongr
      _ ≤ SKSharp.Sides.price w.length a0 * (u.late f w a' b' z + u.late f w c' l' z) :=
          mul_le_mul_of_nonneg_left (by linarith) hBa
      _ ≤ SKSharp.Sides.price w.length k * (u.late f w a' b' z + u.late f w c' l' z) :=
          mul_le_mul_of_nonneg_right hmono (by linarith)
      _ ≤ SKSharp.Sides.price w.length k *
          (u.joins f w R [t, v] σ U z + u.late f w a' b' z + u.late f w c' l' z) :=
          mul_le_mul_of_nonneg_left (by linarith) hpk

private lemma sbp_slices {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word) (a0 k : ℕ) (hak : a0 ≤ k)
    (hbox : u.BoxCharts f w a0) :
    u.SlicesFor f w k (fun e => e.both) := by
  unfold ShortRun.SlicesFor
  intro U hU d R hreg e he
  obtain ⟨t, ht, v, hv, htv, hS⟩ := hbox d R hreg e he
  have hU0 : ∀ᵐ z ∂u.χ, 0 ≤ U z := by
    have h := hU
    unfold ShortRun.OldCover at h
    exact h.mono fun z hz => hz.1
  refine ⟨[t, v], ?_⟩
  unfold ShortRun.Slice
  refine ⟨?_, ?_, ?_⟩
  · simp [htv]
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ht
    · exact hv
  · refine Heat.Placement.SlotsAE.mono _ id hS ?_
    intro τ hτ
    obtain ⟨a', b', c', l', hall⟩ := hτ
    exact ⟨a', b', c', l', (hall.and hU0).mono fun z hz =>
      sbp_perz u f w d R hak U z hz.2 τ t v a' b' c' l' hz.1⟩

public theorem ShortShiftBoxPay : SKSharp.ShortShiftBoxPayStatement := by
  unfold SKSharp.ShortShiftBoxPayStatement SKSharp.ShortThen
  intro Z _ s a
  refine Filter.eventually_atTop.2 ⟨a, fun k hk => Filter.Eventually.of_forall
    fun n x _ u _ f w _ hP => ?_⟩
  exact sbp_slices u f w a k hk hP.2

end SKSharp.Short.Proofs
