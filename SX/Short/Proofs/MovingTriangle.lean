module
public import SX.Short.Statements.MovingPrices
public import SKUpper.MarkedAdapters.VerifiedTrialClocksV4
public import UShortTriangleReceiver
public import UShortFullRank
public import UShortCenteredSquares
public import UShortSlopeMeasurable
public import UShortTriangleCovariance
public import UShortLinearPin
public import UShortRecurrence
public import UShortDerivativeReceipt
public import UWindowScale
public import SidesGrowth

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper
open SKSharp.UpperFlank
open scoped Classical ENNReal

private theorem tri_atomless {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  have mono := clock.2.2.2.2.1
  have h := mass.2.2.2.2.2.1 (varianceMap D q)
  change ((freeMeasure D).map (varianceMap D)) {varianceMap D q} = 0 at h
  rw [Measure.map_apply mono.monotone.measurable (measurableSet_singleton _)] at h
  have hp : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext r
    simp only [mem_preimage, mem_singleton_iff, mono.injective.eq_iff]
  rwa [hp] at h

private theorem tri_rho_pos {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    0 < x.D.ρ := by
  have hO : x.D.ρ = x.ρ := x.time.2.2.1
  have hρ0 : 0 ≤ x.D.ρ := by
    rw [hO]
    exact le_trans (sq_nonneg _) x.hρ
  rcases hρ0.lt_or_eq with h | h
  · exact h
  · have hA : (16:ℝ) ≤ x.D.ρ / hardStart x.D.N := x.geometry.1
    rw [← h, zero_div] at hA
    norm_num at hA

private theorem tri_moment {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n) :
    MomentTrial x.D := by
  have hN : 2 ≤ x.D.N := by
    show 2 ≤ x.O.N
    rw [x.time.1]
    exact x.size
  have hβ : 1 < x.D.β := by
    show 1 < x.O.β
    rw [x.time.2.1]
    exact s.beta
  exact ⟨hN, hβ, tri_rho_pos x, (SKUpper.Marked.trialPenalizedSlopeV4.1 x.D _ x.penalty).2⟩

private theorem tri_weighted_col {D : Trial} [IsProbabilityMeasure (physicalLaw D)]
    {η : Measure Level} [IsFiniteMeasure η] {w : Level → ℝ} (hw : Measurable w)
    (hB : ∀ q, |w q| ≤ 1) {R : ℝ}
    (hR : (∫ y, ∫ p, (rawPlanted D y p)^2 ∂physicalLaw D ∂η) ≤ R) :
    (∫ q, ∫ ω, (w q * rawPlanted D q ω)^2 ∂physicalLaw D ∂η) ≤ R := by
  have hgm : Measurable (fun q : Level => ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D) := by
    have hf : Measurable (fun p : Level × Sample D => (rawPlanted D p.1 p.2)^2) :=
      (rawPlanted_joint D).pow_const 2
    exact hf.stronglyMeasurable.integral_prod_right'.measurable
  have hg0 : ∀ q : Level, 0 ≤ ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D :=
    fun q => integral_nonneg fun ω => sq_nonneg _
  have hgB : ∀ q : Level, ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D ≤ 16 := by
    intro q
    calc ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D
        ≤ ∫ _ω, (16:ℝ) ∂physicalLaw D := by
          refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
            (integrable_const _) (.of_forall fun ω => ?_)
          have h := rawPlanted_bound D q ω
          nlinarith [abs_nonneg (rawPlanted D q ω), sq_abs (rawPlanted D q ω)]
      _ = 16 := by simp
  have hint : Integrable (fun q : Level => ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D) η :=
    Integrable.of_bound hgm.aestronglyMeasurable 16 (.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 q)]
      exact hgB q)
  have hw2 : ∀ q, w q ^ 2 ≤ 1 := by
    intro q
    have h := hB q
    nlinarith [abs_nonneg (w q), sq_abs (w q)]
  have hlhs : (fun q : Level => ∫ ω, (w q * rawPlanted D q ω)^2 ∂physicalLaw D) =
      fun q => w q ^ 2 * ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D := by
    funext q
    simp only [mul_pow]
    exact integral_const_mul _ _
  have hLI : Integrable (fun q : Level => w q ^ 2 * ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D) η := by
    refine Integrable.of_bound ((hw.pow_const 2).mul hgm).aestronglyMeasurable 16 (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg0 q))]
    exact (mul_le_of_le_one_left (hg0 q) (hw2 q)).trans (hgB q)
  rw [hlhs]
  calc ∫ q, w q ^ 2 * ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D ∂η
      ≤ ∫ q, ∫ ω, (rawPlanted D q ω)^2 ∂physicalLaw D ∂η :=
        integral_mono_of_nonneg (.of_forall fun q => mul_nonneg (sq_nonneg _) (hg0 q)) hint
          (.of_forall fun q => mul_le_of_le_one_left (hg0 q) (hw2 q))
    _ ≤ R := hR

private theorem tri_inner_bound {Z : Type} [MeasurableSpace Z] {D : Trial}
    [IsProbabilityMeasure (physicalLaw D)] (η : Measure Level) [IsFiniteMeasure η]
    {F₀ : Z → Sample D → ℝ} {U : ℝ} (hU : 0 ≤ U) (hF : ∀ z p, |F₀ z p| ≤ U)
    {w : Level → ℝ} (hw : ∀ q, |w q| ≤ 1) (a b : Level) (z : Z) :
    |∫ y in Ioo a b, cutCovKernel (physicalLaw D) F₀
        (fun q p => w q * rawPlanted D q p) (z,y) ∂η|
      ≤ (U*4*(physicalLaw D).real univ) * η.real univ := by
  have hLB : ∀ (q : Level) (p : Sample D), |w q * rawPlanted D q p| ≤ 4 := fun q p => by
    rw [abs_mul]
    exact (mul_le_mul (hw q) (rawPlanted_bound D _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hC : 0 ≤ U*4*(physicalLaw D).real univ :=
    mul_nonneg (mul_nonneg hU (by norm_num)) measureReal_nonneg
  have hpt : ∀ y : Level, |cutCovKernel (physicalLaw D) F₀
      (fun q p => w q * rawPlanted D q p) (z,y)| ≤ U*4*(physicalLaw D).real univ :=
    fun y => cutCovKernel_bound (physicalLaw D) hU hF (fun q p => hLB q p) (z,y)
  have hint : |∫ y in Ioo a b, cutCovKernel (physicalLaw D) F₀
      (fun q p => w q * rawPlanted D q p) (z,y) ∂η|
      ≤ (U*4*(physicalLaw D).real univ) * (η.restrict (Ioo a b)).real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact hpt y)
  have hr : (η.restrict (Ioo a b)).real univ ≤ η.real univ := by
    rw [measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ _)
  exact hint.trans (mul_le_mul_of_nonneg_left hr hC)

private theorem tri_price_mono (d : ℕ) {j k : ℕ} (h : j ≤ k) :
    Sides.price d j ≤ Sides.price d k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem tri_D₀_mono {s : SKSharp.ShortScope} {n : ℕ} (x : SKSharp.ShortCase s n)
    {j k : ℕ} (h : j ≤ k) (hW : 0 ≤ x.W) :
    SKSharp.Motion.D₀ x j ≤ SKSharp.Motion.D₀ x k := by
  unfold SKSharp.Motion.D₀
  have hj : (j:ℝ) ≤ k := by exact_mod_cast h
  have h1 : (j:ℝ)*x.W ≤ k*x.W := mul_le_mul_of_nonneg_right hj hW
  have h2 : 0 ≤ (j:ℝ)*x.W := mul_nonneg (by positivity) hW
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 2) (by norm_num)

private theorem tri_scale_rate {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (w : SKSharp.History.Word) :
    (if w.length = 0 then (if u.seed = 2 then x.H*x.W else if u.clip then x.H else x.W) else 1)
        = SKSharp.Motion.scale u w ∧
    (if w.length = 0 then (if u.seed = 2 then x.W*x.A^(1/400:ℝ) else 1) else x.A^4/x.W)
        = SKSharp.Motion.rate u w := by
  unfold SKSharp.Motion.scale SKSharp.Motion.rate
  cases hm : u.mixed <;> cases hc : u.clip <;>
    simp [SKSharp.ShortRun.seed, SKSharp.ShortRun.S, hm, hc]

private noncomputable def triInner {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (f : SKSharp.ShortFrame x)
    (w : SKSharp.History.Word) (θ : ℝ) (z : Z) : ℝ :=
  ∫ y in Ioo (u.base w z) (SKSharp.Motion.cut u w θ z),
    cutCovKernel (physicalLaw x.D) (centeredListTest (physicalLaw x.D) (SKSharp.Motion.F u f w))
      (fun q p => SKSharp.Motion.weight x q * rawPlanted x.D q p) (z, y) ∂SKSharp.Motion.band x

private theorem tri_core {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (hu : u.Valid)
    (f : SKSharp.ShortFrame x) (w : SKSharp.History.Word) {j k : ℕ} (hjk : j ≤ k)
    (hM : u.Marks w) (hG : SKSharp.Motion.Geometry u w j)
    (hB : SKSharp.Motion.Bounded u f w j) (θ : ℝ) :
    u.Cost (SKSharp.Motion.approx u f w θ)
      (SKSharp.Motion.budget u w k / SKSharp.Motion.scale u w) := by
  have := hu.listFinite
  have : IsProbabilityMeasure (physicalLaw x.D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  have : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have : IsFiniteMeasure (SKSharp.Motion.band x) := by
    unfold SKSharp.Motion.band; infer_instance
  have hD : MomentTrial x.D := tri_moment x
  have hclock : VarianceClockGeometry x.D := x.geometry.2.1
  have hmass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hzero : cdf x.D 0 = x.D.s := freeCDF_zero x.D (tri_atomless hclock hmass 0)
  have hcont : ContinuousOn (cdf x.D) (Icc (0:ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr hmass.2.2.2.1
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hA : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := by linarith
  have hv : 0 < x.v := Geometry.bandValue_pos x.D x.i
  have hH0 : 0 < x.H := by
    show 0 < SKSharp.rankWidth x.r x.A
    unfold SKSharp.rankWidth
    exact mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hW0 : 0 < x.W := by
    show 0 < SKSharp.UpperFlank.width x.r x.A
    unfold SKSharp.UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hscale : 0 < SKSharp.Motion.scale u w := by
    unfold SKSharp.Motion.scale
    split_ifs
    · unfold SKSharp.ShortRun.S
      split_ifs
      · exact mul_pos hH0 hW0
      · exact hH0
      · exact hW0
    · norm_num
  have hscale_nn : 0 ≤ SKSharp.Motion.scale u w := hscale.le
  have hrate : 0 ≤ SKSharp.Motion.rate u w := by
    unfold SKSharp.Motion.rate
    split_ifs
    · exact (mul_pos hW0 (Real.rpow_pos_of_pos hA0 _)).le
    · norm_num
    · exact div_nonneg (pow_nonneg hA0.le 4) hW0.le
  have hC₀ : 0 ≤ SKSharp.Motion.C₀ u w j := by
    unfold SKSharp.Motion.C₀
    exact mul_nonneg (Sides.price_pos _ _).le hscale_nn
  have hC₀k : 0 ≤ SKSharp.Motion.C₀ u w k := by
    unfold SKSharp.Motion.C₀
    exact mul_nonneg (Sides.price_pos _ _).le hscale_nn
  have hc : 0 ≤ Sides.price w.length j := (Sides.price_pos _ _).le
  have hF := hB.meas
  obtain ⟨U, hU0, hU⟩ := hB.bound
  have hwm : Measurable (SKSharp.Motion.weight x) := hG.weights.1
  have hW : ∀ q, |SKSharp.Motion.weight x q| ≤ 1 := hG.weights.2
  have hbase : Measurable (u.base w) := hM.2.2.2.1
  have hcut : Measurable (SKSharp.Motion.cut u w θ) := hG.measurable θ
  have hχ : u.χ.map (u.base w) ≤ ENNReal.ofReal 1 • freeMeasure x.D := by
    rw [ENNReal.ofReal_one, one_smul]
    exact hG.base
  have hSpan : ∀ᵐ z ∂u.χ, u.base w z ≤ SKSharp.Motion.cut u w θ z ∧
      cdf x.D (SKSharp.Motion.cut u w θ z) - cdf x.D (u.base w z) ≤
        SKSharp.UpperFlank.upperTotalSpan x.r x.A u.j w.length := by
    filter_upwards [hG.interval] with z hz
    obtain ⟨h1, -, -, h4, -⟩ := hz θ
    exact ⟨h1, h4⟩
  have hRow := hB.price
  have hCol : (∫ q, ∫ ω, (SKSharp.Motion.weight x q * rawPlanted x.D q ω)^2 ∂physicalLaw x.D
      ∂SKSharp.Motion.band x) ≤ SKSharp.Motion.D₀ x j :=
    tri_weighted_col hwm hW hG.square
  have hList : ∀ {I : Type} [Fintype I] (ν : I → Measure Z), (∀ i, IsFiniteMeasure (ν i)) →
      (∑ i, ν i) ≤ u.χ → ∀ a : I → Z → ℝ, (∀ i, Measurable (a i)) → (∀ i z, |a i z| ≤ 1) →
      (∑ i, variance (fun p => ∫ z, a i z * SKSharp.Motion.F u f w z p ∂(ν i))
          (physicalLaw x.D)) ≤
        Sides.price w.length j * (SKSharp.Motion.rate u w)^2 / clockMass x.D.N x.D.β x.D.ρ := by
    intro I _ ν hν hsum a ha haB
    have hp := hB.partition
    unfold SKSharp.ShortGrowthPartitionAt at hp
    obtain ⟨-, hp⟩ := hp
    obtain ⟨-, -, hsq⟩ := hp I ν hν hsum a ha haB
    obtain ⟨hsc, hrt⟩ := tri_scale_rate u w
    rw [hsc, hrt] at hsq
    exact hsq
  have hηle : SKSharp.Motion.band x ≤ freeMeasure x.D := Measure.restrict_le_self
  have hCar : ∀ᵐ q ∂SKSharp.Motion.band x, q ∈ pinCarrier x.D x.v := hG.carrier
  have hMass : (SKSharp.Motion.band x).real univ ≤ 2*x.v := hG.bandMass
  have hrec := SKSharp.UpperFlank.physical_triangle_scheduled (T := Z) x.D hD hzero hcont u.χ
    (SKSharp.Motion.band x) hηle hv hCar hMass (F := SKSharp.Motion.F u f w) hF hU0 hU
    (w := SKSharp.Motion.weight x) hwm (B := 1) zero_le_one hW hr hA zero_le_one u.j w.length
    hbase hcut hχ hSpan hc hrate hC₀ hRow hCol hList
  dsimp only at hrec
  have hF₀ : Measurable (Function.uncurry
      (centeredListTest (physicalLaw x.D) (SKSharp.Motion.F u f w))) :=
    centeredListTest_joint _ hF
  have hLm : Measurable (Function.uncurry
      (fun (q : Level) (p : Sample x.D) => SKSharp.Motion.weight x q * rawPlanted x.D q p)) :=
    (hwm.comp measurable_fst).mul (rawPlanted_joint x.D)
  have hGm := cutCovKernel_measurable (physicalLaw x.D) hF₀ hLm
  have hIm : Measurable (triInner u f w θ) :=
    moving_triangle_integral_measurable (SKSharp.Motion.band x) hbase hcut hGm
  have hIb : Integrable (triInner u f w θ) u.χ := by
    refine Integrable.of_bound hIm.aestronglyMeasurable
      ((2*U*4*(physicalLaw x.D).real univ) * (SKSharp.Motion.band x).real univ)
      (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact tri_inner_bound (D := x.D) (SKSharp.Motion.band x)
      (F₀ := centeredListTest (physicalLaw x.D) (SKSharp.Motion.F u f w)) (U := 2*U)
      (by linarith) (fun z p => centeredListTest_bound (physicalLaw x.D) hU z p) hW
      (u.base w z) (SKSharp.Motion.cut u w θ z) z
  have happrox : ∀ z, SKSharp.Motion.approx u f w θ z =
      (SKSharp.Motion.C s / SKSharp.Motion.scale u w) * triInner u f w θ z := by
    intro z
    unfold SKSharp.Motion.approx triInner
    ring
  have hCnn : 0 ≤ SKSharp.Motion.C s / SKSharp.Motion.scale u w :=
    div_nonneg (by unfold SKSharp.Motion.C; positivity) hscale_nn
  have hMeq : clockMass x.D.N x.D.β x.D.ρ = s.β^2 * x.A / x.r^3 := by
    have hβD : x.D.β = s.β := x.time.2.1
    rw [physical_clockMass x.D.positiveSize rfl, hβD]
  have hMnn : 0 ≤ clockMass x.D.N x.D.β x.D.ρ := by
    rw [hMeq]
    exact div_nonneg (mul_nonneg (sq_nonneg _) hA0.le) (pow_nonneg hr.le 3)
  unfold SKSharp.ShortRun.Cost
  refine ⟨?_, ?_⟩
  · have hfun : SKSharp.Motion.approx u f w θ =
        fun z => (SKSharp.Motion.C s / SKSharp.Motion.scale u w) * triInner u f w θ z :=
      funext happrox
    rw [hfun]
    exact hIb.const_mul _
  · have habs : SKSharp.UpperFlank.listAbs u.χ (SKSharp.Motion.approx u f w θ) =
        (SKSharp.Motion.C s / SKSharp.Motion.scale u w) *
          ∫ z, |triInner u f w θ z| ∂u.χ := by
      unfold SKSharp.UpperFlank.listAbs
      simp only [happrox]
      rw [← integral_const_mul]
      congr 1
      funext z
      rw [abs_mul, abs_of_nonneg hCnn]
    have hbud : SKSharp.Motion.budget u w k / SKSharp.Motion.scale u w =
        (SKSharp.Motion.C s / SKSharp.Motion.scale u w) *
          (16 * ((SKSharp.UpperFlank.cutDepth (SKSharp.UpperFlank.upperTotalSpan x.r x.A u.j w.length)
              (SKSharp.UpperFlank.upperTriangleWidth x.r x.A u.j w.length) : ℕ) : ℝ) *
            Real.sqrt (Sides.price w.length k) * SKSharp.Motion.rate u w /
              clockMass x.D.N x.D.β x.D.ρ +
          2 * SKSharp.Motion.C₀ u w k *
            SKSharp.UpperFlank.upperTriangleTerminal x.r x.A u.j w.length *
            Real.sqrt (2 * 1 * u.χ.real univ * SKSharp.Motion.D₀ x k)) := by
      unfold SKSharp.Motion.budget SKSharp.UpperFlank.shortDerivativePrice
      dsimp only
      rw [hMeq]
      simp only [SKSharp.Motion.span, zero_mul, pow_two, mul_zero, Real.sqrt_zero, zero_add]
      ring
    have hRQ : 16 * ((SKSharp.UpperFlank.cutDepth (SKSharp.UpperFlank.upperTotalSpan x.r x.A u.j w.length)
              (SKSharp.UpperFlank.upperTriangleWidth x.r x.A u.j w.length) : ℕ) : ℝ) * 1 *
            Real.sqrt (Sides.price w.length j) * SKSharp.Motion.rate u w /
              clockMass x.D.N x.D.β x.D.ρ +
          2 * SKSharp.Motion.C₀ u w j *
            SKSharp.UpperFlank.upperTriangleTerminal x.r x.A u.j w.length *
            Real.sqrt (2 * 1 * u.χ.real univ * SKSharp.Motion.D₀ x j) ≤
        16 * ((SKSharp.UpperFlank.cutDepth (SKSharp.UpperFlank.upperTotalSpan x.r x.A u.j w.length)
              (SKSharp.UpperFlank.upperTriangleWidth x.r x.A u.j w.length) : ℕ) : ℝ) *
            Real.sqrt (Sides.price w.length k) * SKSharp.Motion.rate u w /
              clockMass x.D.N x.D.β x.D.ρ +
          2 * SKSharp.Motion.C₀ u w k *
            SKSharp.UpperFlank.upperTriangleTerminal x.r x.A u.j w.length *
            Real.sqrt (2 * 1 * u.χ.real univ * SKSharp.Motion.D₀ x k) := by
      have h1 : Real.sqrt (Sides.price w.length j) ≤ Real.sqrt (Sides.price w.length k) :=
        Real.sqrt_le_sqrt (tri_price_mono _ hjk)
      have hX : 0 ≤ u.χ.real univ := measureReal_nonneg
      have h2 : Real.sqrt (2 * 1 * u.χ.real univ * SKSharp.Motion.D₀ x j) ≤
          Real.sqrt (2 * 1 * u.χ.real univ * SKSharp.Motion.D₀ x k) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (tri_D₀_mono x hjk hW0.le)
          (by positivity))
      have h3 : SKSharp.Motion.C₀ u w j ≤ SKSharp.Motion.C₀ u w k := by
        unfold SKSharp.Motion.C₀
        exact mul_le_mul_of_nonneg_right (tri_price_mono _ hjk) hscale_nn
      have hτ : 0 ≤ SKSharp.UpperFlank.upperTriangleTerminal x.r x.A u.j w.length := by
        unfold SKSharp.UpperFlank.upperTriangleTerminal
        positivity
      have e1 : 16 * ((SKSharp.UpperFlank.cutDepth (SKSharp.UpperFlank.upperTotalSpan x.r x.A u.j w.length)
              (SKSharp.UpperFlank.upperTriangleWidth x.r x.A u.j w.length) : ℕ) : ℝ) * 1 *
            Real.sqrt (Sides.price w.length j) * SKSharp.Motion.rate u w /
              clockMass x.D.N x.D.β x.D.ρ ≤
          16 * ((SKSharp.UpperFlank.cutDepth (SKSharp.UpperFlank.upperTotalSpan x.r x.A u.j w.length)
              (SKSharp.UpperFlank.upperTriangleWidth x.r x.A u.j w.length) : ℕ) : ℝ) *
            Real.sqrt (Sides.price w.length k) * SKSharp.Motion.rate u w /
              clockMass x.D.N x.D.β x.D.ρ := by
        rw [mul_one]
        apply div_le_div_of_nonneg_right _ hMnn
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by positivity)) hrate
      have e2 : 2 * SKSharp.Motion.C₀ u w j *
            SKSharp.UpperFlank.upperTriangleTerminal x.r x.A u.j w.length *
            Real.sqrt (2 * 1 * u.χ.real univ * SKSharp.Motion.D₀ x j) ≤
          2 * SKSharp.Motion.C₀ u w k *
            SKSharp.UpperFlank.upperTriangleTerminal x.r x.A u.j w.length *
            Real.sqrt (2 * 1 * u.χ.real univ * SKSharp.Motion.D₀ x k) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hτ)
          h2 (Real.sqrt_nonneg _)
        exact mul_nonneg (mul_nonneg (by norm_num) hC₀k) hτ
      exact add_le_add e1 e2
    rw [habs, hbud]
    exact mul_le_mul_of_nonneg_left (hrec.trans hRQ) hCnn

public theorem MovingTriangle : SKSharp.MovingTriangleStatement := by
  unfold SKSharp.MovingTriangleStatement SKSharp.MotionStep
  intro Z _ s j
  filter_upwards [eventually_ge_atTop j] with k hk
  refine Eventually.of_forall fun n => ?_
  intro x _ u hu f w _ hF
  obtain ⟨⟨⟨hmark, -⟩, hgeo⟩, hbd⟩ := hF
  unfold SKSharp.Motion.triangle
  intro θ
  exact tri_core u hu f w hk hmark hgeo hbd θ

end SKSharp.Short.Proofs
