module
public import SX.Short.Statements.TwigShift

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKUpper SKSharp SKSharp.UpperFlank

private noncomputable def setupOf (f : Twig.Fixed) (Z : Type) [MeasurableSpace Z] :
    GrowthSetup :=
  { T := Z, meas := inferInstance, β := f.β, hβ := f.β₁, K := f.K, B := f.B, e := 0, P := 0,
    top := f.top, C := f.C, Cw := f.Cw, Q := f.Q, Cv := f.Cv, htop := f.htop, hC := f.hC,
    hCw := f.hCw, hQ := f.hQ, hCv := f.hCv }

private lemma radius_bounds (f : Twig.Fixed) (b : Twig.Band f) : 0 < b.r ∧ b.r ≤ 1 := by
  have h1 : 1 ≤ b.D.N := by
    rw [show b.D.N = b.row + 1 from b.hN]
    omega
  have h1' : (1:ℝ) ≤ (b.D.N : ℝ) := by exact_mod_cast h1
  show 0 < SKSharp.radius b.D.N ∧ SKSharp.radius b.D.N ≤ 1
  unfold SKSharp.radius
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos h1' (by norm_num)⟩

private lemma geom16 (f : Twig.Fixed) (b : Twig.Band f) : 16 ≤ b.A := by
  obtain ⟨h16, -, -, -, -, -, -, -⟩ := b.geometry
  exact h16

private lemma span_sqrt (f : Twig.Fixed) {Z : Type} [MeasurableSpace Z] {a : ℕ}
    {b : Twig.Band f} (s : Twig.Shift b Z a) : s.spanMax ≤ Real.sqrt b.r := by
  obtain ⟨-, -, -, -, -, -, -, hj⟩ := b.geometry
  have h2 := ((hj s.j s.hj).2 s.m s.hm).1
  have hr := radius_bounds f b
  have hs : b.r ^ (199/200:ℝ) ≤ Real.sqrt b.r := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by norm_num)
  exact h2.trans hs

private lemma ae_sched {f : Twig.Fixed} {Z : Type} [MeasurableSpace Z] {a : ℕ}
    {b : Twig.Band f} (s : Twig.Shift b Z a) :
    ∀ᵐ z ∂s.χ, s.x z ∈ scheduledRanks s.ζ b.r b.A b.d s.j := by
  have := s.finiteζ
  exact ae_of_ae_map s.mx.aemeasurable
    ((ae_restrict_mem (scheduledRanks_measurable (ζ := s.ζ) b.r b.A b.d s.j)).filter_mono
      (ae_mono s.xdom))

private lemma ae_good {f : Twig.Fixed} {Z : Type} [MeasurableSpace Z] {a : ℕ}
    {b : Twig.Band f} (s : Twig.Shift b Z a) :
    ∀ᵐ z ∂s.χ, ∀ u ∈ Icc (0:ℝ) (2*upperRankShift b.r b.A b.d),
      s.x z + u ∈ Ioo 0 (s.ζ.real univ) := by
  have := s.finiteζ
  filter_upwards [ae_sched s] with z hz
  exact (goodRanks_shift hz).1

private lemma ae_good0 {f : Twig.Fixed} {Z : Type} [MeasurableSpace Z] {a : ℕ}
    {b : Twig.Band f} (s : Twig.Shift b Z a) (hL : 0 ≤ 2*upperRankShift b.r b.A b.d) :
    ∀ᵐ z ∂s.χ, s.x z ∈ Ioo 0 (s.ζ.real univ) := by
  filter_upwards [ae_good s] with z hz
  simpa using hz 0 ⟨le_rfl, hL⟩

private lemma F_pos (f : Twig.Fixed) (b : Twig.Band f) (hA : 0 < b.A) : 0 < b.F := by
  have h1 : 0 < b.A ^ (-(501/500:ℝ)) := Real.rpow_pos_of_pos hA _
  have h2 : 0 < b.v := lt_of_lt_of_le h1 b.floor
  show 0 < fineDensity b.A b.v
  unfold fineDensity
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hA _)) (Real.sqrt_pos.mpr h2)

private lemma list_ok (f : Twig.Fixed) {Z : Type} [MeasurableSpace Z] {a : ℕ}
    (b : Twig.Band f) (s : Twig.Shift b Z a) :
    ShortGrowthList s.ζ s.χ s.x s.q (UpperFlank.width b.r b.A) := by
  have := s.finiteζ
  have hA0 : 0 < b.A := by linarith [geom16 f b]
  have hr := (radius_bounds f b).1
  have hL : 0 ≤ 2*upperRankShift b.r b.A b.d := by
    have := upperRankShift_pos hr hA0 b.d
    linarith
  exact
    { rankMeas := s.mx
      markMeas := s.mq
      rankDom := s.xdom.trans Measure.restrict_le_self
      markDom := s.qdom
      good := ae_good0 s hL
      linked := s.link.mono fun _ hz => hz.2 }

private noncomputable def rowOf (f : Twig.Fixed) (Z : Type) [MeasurableSpace Z] {a : ℕ}
    (b : Twig.Band f) (s : Twig.Shift b Z a) : GrowthRow (setupOf f Z) b.n where
  ρ := b.ρ
  hρ := b.hρ
  half := b.half
  O := b.O
  node := b.node
  ordinary := b.ordinary
  μ := b.μ
  pen := b.pen
  cdf := b.cdfCtrl
  small := b.widthCtrl
  floor := geom16 f b
  early := b.upper
  short := b.poly
  i := b.h
  high := b.floor
  low := b.cap
  U := b.U
  geom := b.geometry
  ζ := s.ζ
  ζfin := s.finiteζ
  sub := s.dom
  χ := s.χ
  χfin := s.finiteχ
  x := s.x
  q := s.q
  list := list_ok f b s
  m := s.m
  depth := Nat.le_succ_of_le s.hm

private lemma ae_bounds (f : Twig.Fixed) {Z : Type} [MeasurableSpace Z] {a : ℕ}
    {b : Twig.Band f} (s : Twig.Shift b Z a) (hA : 0 < b.A) (hr : 0 < b.r) (hF : 0 < b.F) :
    ∀ᵐ z ∂s.χ, ((s.p z : Level) : ℝ) ≤ ((s.p' z : Level) : ℝ) ∧
      ∀ i : Fin s.l, ((s.τ z i : Level) : ℝ) ≤ ((s.p z : Level) : ℝ) ∧
        ((s.p' z : Level) : ℝ) - s.spanMax ≤ ((s.τ z i : Level) : ℝ) := by
  have := s.finiteζ
  have hlpos : 0 < upperRankShift b.r b.A s.m := upperRankShift_pos hr hA s.m
  have hmono : upperRankShift b.r b.A s.m ≤ upperRankShift b.r b.A b.d :=
    upperRankShift_mono hr.le hA.le s.hm
  have hdb : 0 < upperRankShift b.r b.A b.d := upperRankShift_pos hr hA b.d
  have hsp : ∀ᵐ z ∂s.χ, Monotone (s.τ z) ∧ ∀ i : Fin s.l,
      s.h ≤ b.F * (((s.p z : Level) : ℝ) - ((s.τ z i : Level) : ℝ)) ∧
      ((s.p' z : Level) : ℝ) - ((s.τ z i : Level) : ℝ) ≤ s.spanMax := s.span
  filter_upwards [ae_good s, hsp] with z hz hz'
  have hPP : ((s.p z : Level) : ℝ) ≤ ((s.p' z : Level) : ℝ) := by
    have h2 := hz (2*upperRankShift b.r b.A s.m) ⟨by linarith, by linarith⟩
    have hm1 : s.x z + upperRankShift b.r b.A s.m ∈ Iic (s.ζ.real univ) := by
      show s.x z + upperRankShift b.r b.A s.m ≤ s.ζ.real univ
      linarith [h2.2]
    have hm2 : s.x z + 2*upperRankShift b.r b.A s.m ∈ Iic (s.ζ.real univ) := by
      show s.x z + 2*upperRankShift b.r b.A s.m ≤ s.ζ.real univ
      exact h2.2.le
    have hle : s.x z + upperRankShift b.r b.A s.m ≤ s.x z + 2*upperRankShift b.r b.A s.m := by
      linarith
    exact Subtype.coe_le_coe.mpr (quantile_monoOn hm1 hm2 hle)
  refine ⟨hPP, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := hz'.2 i
  have hpos : 0 < b.F * (((s.p z : Level) : ℝ) - ((s.τ z i : Level) : ℝ)) :=
    lt_of_lt_of_le (upperShift_pos hr hA s.m) h1
  have hPτ : 0 < ((s.p z : Level) : ℝ) - ((s.τ z i : Level) : ℝ) := by nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma pp_main (f : Twig.Fixed) {Z : Type} [MeasurableSpace Z] {a : ℕ} (b : Twig.Band f)
    (s : Twig.Shift b Z a) (c : ℕ)
    (hG : ∀ R : GrowthRow (setupOf f Z) b.n, growthPair R c) : Twig.PairPrices s c := by
  have := s.finiteζ
  have hA16 := geom16 f b
  have hA : 0 < b.A := by linarith
  have hr0 : 0 < b.r := (radius_bounds f b).1
  have hF := F_pos f b hA
  have hdb : 0 < upperRankShift b.r b.A b.d := upperRankShift_pos hr0 hA b.d
  have hlpos : 0 < upperRankShift b.r b.A s.m := upperRankShift_pos hr0 hA s.m
  have hmono : upperRankShift b.r b.A s.m ≤ upperRankShift b.r b.A b.d :=
    upperRankShift_mono hr0.le hA.le s.hm
  have hbd := ae_bounds f s hA hr0 hF
  have hsq := span_sqrt f s
  have hsq0 := Real.sqrt_nonneg b.r
  have hactP : ∀ᵐ z ∂s.χ, s.x z + upperRankShift b.r b.A s.m ∈ Ioo 0 (s.ζ.real univ) :=
    (ae_good s).mono fun z hz => hz (upperRankShift b.r b.A s.m) ⟨hlpos.le, by linarith⟩
  have hactU : ∀ i : Fin s.l, rankHistoryActive s.ζ s.x s.χ (s.u i) := by
    intro i
    cases hui : s.u i with
    | none => exact True.intro
    | some v =>
      have hv := s.hu i v hui
      exact (ae_good s).mono fun z hz => hz v ⟨hv.1, by linarith [hv.2]⟩
  have hdUU : ∀ i j : Fin s.l, ∀ᵐ z ∂s.χ,
      |((s.τ z i : Level) : ℝ) - ((s.τ z j : Level) : ℝ)| ≤ Real.sqrt b.r := by
    intro i j
    filter_upwards [hbd] with z hz
    obtain ⟨hPP, hτ⟩ := hz
    obtain ⟨hi1, hi2⟩ := hτ i
    obtain ⟨hj1, hj2⟩ := hτ j
    rw [abs_le]
    constructor <;> linarith
  have hdPU : ∀ i : Fin s.l, ∀ᵐ z ∂s.χ,
      |((s.τ z i : Level) : ℝ) - ((s.p z : Level) : ℝ)| ≤ Real.sqrt b.r := by
    intro i
    filter_upwards [hbd] with z hz
    obtain ⟨hPP, hτ⟩ := hz
    obtain ⟨hi1, hi2⟩ := hτ i
    rw [abs_le]
    constructor <;> linarith
  have hR := hG (rowOf f Z b s)
  unfold Twig.PairPrices
  intro p hp i
  rcases hp with rfl | rfl | rfl
  · exact hR (s.u s.e.slot) (s.u i) (hactU s.e.slot) (hactU i) (hdUU i s.e.slot)
  · exact hR (s.u s.last) (s.u i) (hactU s.last) (hactU i) (hdUU i s.last)
  · exact hR (some (upperRankShift b.r b.A s.m)) (s.u i) hactP (hactU i) (hdPU i)

public theorem TwigPairPrices : SKSharp.Twig.PairPricesStatement := by
  unfold Twig.PairPricesStatement
  intro hG Z _ f
  obtain ⟨c, hc⟩ := (hG (setupOf f Z)).exists
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hc
  refine ⟨c, ?_⟩
  unfold Twig.Often
  filter_upwards [Filter.eventually_ge_atTop N0] with n hn
  intro b hb
  subst hb
  intro a s _
  exact pp_main f b s c (fun R => hN0 _ hn R)

end SKSharp.Short.Proofs
