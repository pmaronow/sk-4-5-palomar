module
public import SX.Short.Statements.OrderedDelay
public import UShortActualMean
public import UWindowInnovation
public import UWindowCutoff
public import UWindowListDensity
public import URankRetained
public import UEarlyLongRows
public import UTrimmedCells
public import UActualClock
public import UCoarseBand
public import UWindowScale
public import EnergyGlobal
public import EnergyTailClock
public import LowerBudgetScale
public import LowerBudgetCount
public import ExactOrder
public import Center

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp SKSharp.UpperFlank SKSharp.BudgetScale SKSharp.Path
open scoped Classical Topology

private theorem rpow_le_sq {A L : ℝ} {B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ L ^ B) {x : ℝ}
    (hx : x ≤ 2) : A ^ x ≤ L ^ (2 * B) := by
  have hA0 : (0:ℝ) ≤ A := zero_le_one.trans hA
  have h1 : A ^ x ≤ A ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hA hx
  have h3 : A ^ 2 ≤ (L ^ B) ^ 2 := pow_le_pow_left₀ hA0 hAB 2
  rw [Real.rpow_two] at h1
  rw [← pow_mul, mul_comm] at h3
  exact h1.trans h3

private theorem one_le_mul_rpow {A v x : ℝ} (hA : 0 < A) (_hv : 0 < v)
    (h : A ^ (-x) ≤ v) : 1 ≤ v * A ^ x := by
  rw [Real.rpow_neg hA.le] at h
  have hx : 0 < A ^ x := Real.rpow_pos_of_pos hA x
  have h2 := mul_le_mul_of_nonneg_right h hx.le
  rwa [inv_mul_cancel₀ hx.ne'] at h2

private theorem cutoff_inv_le {C A v k L : ℝ} {B : ℕ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hAB : A ≤ L ^ B) (hL : 1 ≤ L) (hv0 : 0 < v) (hv : A ^ (-(501/500:ℝ)) ≤ v)
    (hk0 : 0 ≤ k) (hk : k ≤ 6 * L ^ 2) :
    (SKSharp.UpperFlank.cutoff C A v k)⁻¹ ≤ 3600 * C * L ^ (4 + 2 * B) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hvx := one_le_mul_rpow hA0 hv0 hv
  have hP : 0 < A ^ (13/25:ℝ) := Real.rpow_pos_of_pos hA0 _
  have hPx : A ^ (13/25:ℝ) * A ^ (501/500:ℝ) ≤ L ^ (2 * B) := by
    rw [← Real.rpow_add hA0]
    exact rpow_le_sq hA hAB (by norm_num)
  have hk2 : k ^ 2 ≤ 36 * L ^ 4 := by
    calc k ^ 2 ≤ (6 * L ^ 2) ^ 2 := pow_le_pow_left₀ hk0 hk 2
      _ = 36 * L ^ 4 := by ring
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hL4 : 0 ≤ L ^ 4 := pow_nonneg (zero_le_one.trans hL) 4
  unfold SKSharp.UpperFlank.cutoff
  rw [inv_div, div_le_iff₀ hv0]
  calc 100 * C * k ^ 2 * A ^ (13/25:ℝ)
      ≤ 100 * C * (36 * L ^ 4) * A ^ (13/25:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (by linarith)) hP.le
    _ = 3600 * C * (L ^ 4 * A ^ (13/25:ℝ)) := by ring
    _ ≤ 3600 * C * (L ^ 4 * A ^ (13/25:ℝ) * (v * A ^ (501/500:ℝ))) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (mul_nonneg hL4 hP.le) hvx)
          (by linarith)
    _ = 3600 * C * (L ^ 4 * (A ^ (13/25:ℝ) * A ^ (501/500:ℝ)) * v) := by ring
    _ ≤ 3600 * C * (L ^ 4 * L ^ (2 * B) * v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPx hL4) hv0.le) (by linarith)
    _ = 3600 * C * L ^ (4 + 2 * B) * v := by rw [pow_add]; ring

private theorem rankWidth_le_of {r A v L : ℝ} {B : ℕ} (hr : 0 ≤ r) (hA : 1 ≤ A)
    (hAB : A ≤ L ^ B) (_hL : 1 ≤ L) (hv0 : 0 < v) (hv : A ^ (-(501/500:ℝ)) ≤ v)
    (hsmall : r * L ^ (2 * B) ≤ 1) : SKSharp.rankWidth r A ≤ v := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hvx := one_le_mul_rpow hA0 hv0 hv
  have hPx : A ^ (1/250:ℝ) * A ^ (501/500:ℝ) ≤ L ^ (2 * B) := by
    rw [← Real.rpow_add hA0]
    exact rpow_le_sq hA hAB (by norm_num)
  have hA250 : 0 ≤ A ^ (1/250:ℝ) := Real.rpow_nonneg hA0.le _
  unfold SKSharp.rankWidth
  calc r * A ^ (1/250:ℝ) ≤ r * A ^ (1/250:ℝ) * (v * A ^ (501/500:ℝ)) :=
        le_mul_of_one_le_right (mul_nonneg hr hA250) hvx
    _ = r * (A ^ (1/250:ℝ) * A ^ (501/500:ℝ)) * v := by ring
    _ ≤ r * L ^ (2 * B) * v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPx hr) hv0.le
    _ ≤ 1 * v := mul_le_mul_of_nonneg_right hsmall hv0.le
    _ = v := one_mul v

private theorem le_cutoff_of {Δ Q M c : ℝ} (hΔ : Δ ≤ Q) (hQ : 0 ≤ Q) (hc : 0 < c)
    (hinv : c⁻¹ ≤ M) (hM : Q * M ≤ 1) : Δ ≤ c := by
  have h1 : 1 ≤ M * c := by
    have h := mul_le_mul_of_nonneg_right hinv hc.le
    rwa [inv_mul_cancel₀ hc.ne'] at h
  have h2 : Q * 1 ≤ Q * (M * c) := mul_le_mul_of_nonneg_left h1 hQ
  have h3 : Q * (M * c) ≤ 1 * c := by
    calc Q * (M * c) = (Q * M) * c := by ring
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right hM hc.le
  linarith

private theorem radius_le_one {n : ℕ} (hn : 0 < n) : SKSharp.radius n ≤ 1 := by
  unfold SKSharp.radius
  exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn) (by norm_num)

private theorem root_le_one {n : ℕ} (hn : 0 < n) : SKSharp.BudgetScale.root n ≤ 1 := by
  unfold SKSharp.BudgetScale.root
  exact Real.rpow_le_one (SKSharp.radius_pos hn).le (radius_le_one hn) (by norm_num)

private theorem radius_le_root {n : ℕ} (hn : 0 < n) :
    SKSharp.radius n ≤ SKSharp.BudgetScale.root n := by
  unfold SKSharp.BudgetScale.root
  calc SKSharp.radius n = SKSharp.radius n ^ (1:ℝ) := (Real.rpow_one _).symm
    _ ≤ SKSharp.radius n ^ (1/100:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (SKSharp.radius_pos hn) (radius_le_one hn) (by norm_num)

private theorem root_mul_small (c : ℝ) (hc : 1 ≤ c) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, c * (SKSharp.BudgetScale.ell n) ^ b * SKSharp.BudgetScale.root n ≤ 1 := by
  filter_upwards [SKSharp.BudgetScale.polylog_to_root hc b, eventually_gt_atTop 0] with n hn hpos
  have hr := SKSharp.BudgetScale.root_pos hpos
  have h2 := mul_le_mul_of_nonneg_right hn hr.le
  rwa [inv_mul_cancel₀ hr.ne'] at h2

private theorem scope_eventually (s : ShortScope) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      SKSharp.radius n * (SKSharp.BudgetScale.ell n) ^ (2 * s.B) ≤ 1 ∧
      s.Q * (SKSharp.BudgetScale.root n) ^ 40 *
        (3600 * s.C * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B)) ≤ 1 := by
  have hQ : 1 ≤ 3600 * s.C * s.Q :=
    one_le_mul_of_one_le_of_one_le (by linarith [s.c]) s.q
  filter_upwards [eventually_ge_atTop 2, root_mul_small 1 le_rfl (2 * s.B),
    root_mul_small (3600 * s.C * s.Q) hQ (4 + 2 * s.B)] with n h2 h3 h4
  have hn0 : 0 < n := by omega
  have hL1 := SKSharp.BudgetScale.ell_ge_one hn0
  have hr0 : 0 ≤ SKSharp.BudgetScale.root n := (SKSharp.BudgetScale.root_pos hn0).le
  have hroot1 := root_le_one hn0
  refine ⟨h2, ?_, ?_⟩
  · have hLp : 0 ≤ (SKSharp.BudgetScale.ell n) ^ (2 * s.B) :=
      pow_nonneg (zero_le_one.trans hL1) _
    have h5 := mul_le_mul_of_nonneg_right (radius_le_root hn0) hLp
    nlinarith [h5, h3]
  · have hr40 : SKSharp.BudgetScale.root n ^ 40 ≤ SKSharp.BudgetScale.root n :=
      pow_le_of_le_one hr0 hroot1 (by norm_num)
    have hQ0 : 0 ≤ s.Q := zero_le_one.trans s.q
    have hM0 : 0 ≤ 3600 * s.C * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) :=
      mul_nonneg (by linarith [s.c]) (pow_nonneg (zero_le_one.trans hL1) _)
    have h7 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr40 hQ0) hM0
    calc s.Q * (SKSharp.BudgetScale.root n) ^ 40 *
          (3600 * s.C * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B))
        ≤ s.Q * SKSharp.BudgetScale.root n *
          (3600 * s.C * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B)) := h7
      _ = 3600 * s.C * s.Q * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) *
          SKSharp.BudgetScale.root n := by ring
      _ ≤ 1 := h4

private theorem eta_le_base (s : ShortScope) {n : ℕ} (x : ShortCase s n) :
    x.η ≤ baseBand x.O x.D s.top x.A x.i := by
  exact Measure.restrict_le_self.trans (Measure.restrict_le_self.trans
    (Measure.restrict_le_self.trans Measure.restrict_le_self))

private theorem cdf_continuous_of {O D : Trial} {n : ℕ} {ρ : ℝ} (hON : O.N = n)
    (hOρ : O.ρ = ρ) (hn : 2 ≤ n) (hρ : hardStart n ≤ ρ) (ht : ρ ≤ 1/2) (hDN : D.N = O.N)
    (hDρ : D.ρ = ρ) (hp : Penalized D (trialCenter O)) :
    Continuous (fun q : Level => cdf D q) := by
  have h1 : hardStart O.N ≤ O.ρ := by rw [hON, hOρ]; exact hρ
  have h2 : 2 ≤ D.N := by rw [hDN, hON]; exact hn
  have h3 : D.ρ ≤ 1/2 := by rw [hDρ]; exact ht
  obtain ⟨clock, mass⟩ := trialCenterClock O D h1 h2 h3 hp
  have heq : (fun q : Level => cdf D q) = scalarFullCDF D ∘ varianceMap D :=
    funext fun q => (mass.1 q).1.symm
  rw [heq]
  exact mass.2.2.2.2.1.comp (varianceMap_continuous clock)

private theorem innovation_at (s : ShortScope) {n k : ℕ} (x : ShortCase s n)
    (χ : Measure (Level × Level)) [IsFiniteMeasure χ]
    (hdom : ∀ b : Bool, χ.map (shortOrderedEnd b) ≤ x.η)
    (hn : 2 ≤ n ∧ SKSharp.radius n * (SKSharp.BudgetScale.ell n) ^ (2 * s.B) ≤ 1 ∧
      s.Q * (SKSharp.BudgetScale.root n) ^ 40 *
        (3600 * s.C * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B)) ≤ 1)
    (hk : 4 * 17324 * (3600 * s.C + 6) ^ 9 ≤ (k : ℝ)) (b : Bool) :
    ∃ E : ℝ, E ∈ Icc (0:ℝ) ((k:ℝ) * (SKSharp.BudgetScale.ell n) ^ (100 * (s.B + 1)) * x.r ^ 3) ∧
      MomentBound (law x.D) (2 * SKSharp.BudgetScale.order n + 2)
        (collect χ (shortOrderedEnd b) (innovation x.D)) E := by
  obtain ⟨hn2, hsm1, hsm2⟩ := hn
  have hn0 : 0 < n := by omega
  have hL1 : 1 ≤ SKSharp.BudgetScale.ell n := SKSharp.BudgetScale.ell_ge_one hn0
  have hL0 : 0 < SKSharp.BudgetScale.ell n := zero_lt_one.trans_le hL1
  have hr0 : 0 ≤ SKSharp.radius n := (SKSharp.radius_pos hn0).le
  have hroot0 : 0 ≤ SKSharp.BudgetScale.root n := (SKSharp.BudgetScale.root_pos hn0).le

  have hN : x.D.N = n := x.time.1
  have hρD : x.D.ρ = x.ρ := x.time.2.2.1
  have hr : x.r = SKSharp.radius n := by
    show SKSharp.radius x.D.N = _
    rw [hN]
  have hAeq : x.A = x.ρ / hardStart n := by
    show x.D.ρ / hardStart x.D.N = x.ρ / hardStart n
    rw [hN, hρD]
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 < x.A := zero_lt_one.trans_le hA1
  have hAB : x.A ≤ (SKSharp.BudgetScale.ell n) ^ s.B := x.poly
  have hvA : x.A ^ (-(501/500:ℝ)) ≤ x.v := x.high
  have hHS : 0 < hardStart n := by
    unfold hardStart endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos (by exact_mod_cast hn0) _) 2
  have hρpos : 0 < x.D.ρ := by
    rw [hρD]
    exact lt_of_lt_of_le hHS x.hρ
  have hv0 : 0 < x.v := SKUpper.Geometry.bandValue_pos x.D x.i
  have hv1 : x.v ≤ 1 := x.band
  have hN2 : 2 ≤ x.D.N := by rw [hN]; exact hn2
  have hEarly : x.ρ / hardStart n ≤ SKSharp.radius n ^ (-(7/20:ℝ)) := by
    rw [← hAeq]; exact x.cap
  have hV : SKSharp.rankCut (x.ρ / hardStart n) ≤ x.v := by
    rw [← hAeq]; exact hvA
  have hW : SKSharp.rankWidth (SKSharp.radius n) (x.ρ / hardStart n) ≤ x.v := by
    rw [← hAeq]; exact rankWidth_le_of hr0 hA1 hAB hL1 hv0 hvA hsm1
  have hFine := SKSharp.UpperFlank.fineMeasure_density (β := s.β) (ρ := x.ρ) (v := x.v)
    hn2 x.time x.hρ hEarly hV hW x.penalty
  have hηfine : x.η ≤ fineMeasure x.O x.D x.v :=
    (eta_le_base s x).trans (SKSharp.UpperFlank.baseBand_le x.O x.D s.top x.A x.i).1
  have hdens : x.η ≤ ENNReal.ofReal (fineDensity x.A x.v) • levelLength := by
    rw [hAeq]; exact hηfine.trans hFine

  have hK0 : 0 ≤ fineDensity x.A x.v := by
    unfold fineDensity
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA0.le _)) (Real.sqrt_nonneg _)
  have hKle : fineDensity x.A x.v ≤ 4 * (SKSharp.BudgetScale.ell n) ^ (2 * s.B) := by
    unfold fineDensity
    have hs : Real.sqrt x.v ≤ 1 := by
      calc Real.sqrt x.v ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hv1
        _ = 1 := Real.sqrt_one
    have hpow : x.A ^ (51/50:ℝ) ≤ (SKSharp.BudgetScale.ell n) ^ (2 * s.B) :=
      rpow_le_sq hA1 hAB (by norm_num)
    have hp0 : 0 ≤ 4 * x.A ^ (51/50:ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hA0.le _)
    calc 4 * x.A ^ (51/50:ℝ) * Real.sqrt x.v ≤ 4 * x.A ^ (51/50:ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hs hp0
      _ ≤ 4 * (SKSharp.BudgetScale.ell n) ^ (2 * s.B) := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3600 * s.C + 6 := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by rw [hc]; linarith [s.c]
  have hc6 : 6 ≤ c := by rw [hc]; linarith [s.c]
  have hq1 : 1 ≤ (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) := one_le_pow₀ hL1

  have hord := SKSharp.BudgetScale.order_bounds hn0
  have hL2 : 1 ≤ (SKSharp.BudgetScale.ell n) ^ 2 := one_le_pow₀ hL1
  have hk0 : (0:ℝ) ≤ ((2 * SKSharp.BudgetScale.order n : ℕ) : ℝ) + 2 := by positivity
  have hkpos : (0:ℝ) < ((2 * SKSharp.BudgetScale.order n : ℕ) : ℝ) + 2 := by positivity
  have hkL : ((2 * SKSharp.BudgetScale.order n : ℕ) : ℝ) + 2 ≤
      6 * (SKSharp.BudgetScale.ell n) ^ 2 := by
    push_cast
    linarith [hord.2]
  have hinv := cutoff_inv_le s.c hA1 hAB hL1 hv0 hvA hk0 hkL
  have hcpos : 0 < SKSharp.UpperFlank.cutoff s.C x.A x.v
      (((2 * SKSharp.BudgetScale.order n : ℕ) : ℝ) + 2) :=
    SKSharp.UpperFlank.cutoff_pos (zero_lt_one.trans_le s.c) hA0 hv0 hkpos
  have hΔ := le_cutoff_of x.delta
    (mul_nonneg (zero_le_one.trans s.q) (pow_nonneg hroot0 _)) hcpos hinv hsm2
  have hcont : Continuous (fun q : Level => cdf x.D q) :=
    cdf_continuous_of x.time.1 x.time.2.2.1 hn2 x.hρ x.ht rfl x.time.2.2.1 x.penalty
  have hcl : IsClosed (closedBand x.D s.top x.A x.v) := closedBand_closed hcont
  have hbase : ∀ᵐ q ∂(baseBand x.O x.D s.top x.A x.i),
      q ∈ closedBand x.D s.top x.A x.v :=
    baseBand_ae x.O x.D s.top x.A x.i hcont
  have hf : Measurable (shortOrderedEnd b) := by
    cases b
    · exact measurable_snd
    · exact measurable_fst
  have hdomb : χ.map (shortOrderedEnd b) ≤ baseBand x.O x.D s.top x.A x.i :=
    (hdom b).trans (eta_le_base s x)
  have hsupp : ∀ᵐ z ∂χ, shortOrderedEnd b z ∈ closedBand x.D s.top x.A x.v := by
    have h1 := (Measure.absolutelyContinuous_of_le hdomb).ae_le hbase
    exact (ae_map_iff (p := fun q => q ∈ closedBand x.D s.top x.A x.v)
      hf.aemeasurable hcl.measurableSet).mp h1

  have hβ1 : 1 ≤ x.D.β := by
    have e : x.D.β = s.β := x.time.2.1
    rw [e]
    exact s.beta.le
  have hA' : 1 ≤ x.D.ρ / hardStart n := by
    rw [hρD, ← hAeq]
    exact hA1
  have hMinv0 : 0 ≤ (clockMass x.D.N x.D.β x.D.ρ)⁻¹ :=
    inv_nonneg.mpr (SKSharp.Energy.clockMass_pos x.D hρpos).le
  have hMinv : (clockMass x.D.N x.D.β x.D.ρ)⁻¹ ≤ SKSharp.radius n ^ 3 := by
    rw [SKSharp.UpperFlank.physical_clockMass hn0 hN, inv_div]
    exact div_le_self (pow_nonneg hr0 3)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ1) hA')
  have hr3 : 0 ≤ x.r ^ 3 := by
    rw [hr]
    exact pow_nonneg hr0 3
  by_cases hne : (closedBand x.D s.top x.A x.v).Nonempty
  · have hcomp : IsCompact (closedBand x.D s.top x.A x.v) := hcl.isCompact
    have hcontR : ContinuousOn (fun q : Level => (q:ℝ)) (closedBand x.D s.top x.A x.v) :=
      continuous_subtype_val.continuousOn
    obtain ⟨lo, hlo, hlomin⟩ := hcomp.exists_isMinOn hne hcontR
    obtain ⟨hi, hhi, hhimax⟩ := hcomp.exists_isMaxOn hne hcontR
    have hlo' : ∀ q ∈ closedBand x.D s.top x.A x.v, (lo:ℝ) ≤ q :=
      fun q hq => isMinOn_iff.mp hlomin q hq
    have hhi' : ∀ q ∈ closedBand x.D s.top x.A x.v, (q:ℝ) ≤ hi :=
      fun q hq => isMaxOn_iff.mp hhimax q hq
    have hlohi : lo ≤ hi := by
      have h := hlo' hi hhi
      exact_mod_cast h
    have hB : BandCell x.D s.top x.A x.v lo hi := ⟨hlo.1.1, hhi.1.2, hhi.2⟩
    have hsupp2 : ∀ᵐ z ∂χ, shortOrderedEnd b z ∈ Icc lo hi := by
      filter_upwards [hsupp] with z hz
      exact ⟨by exact_mod_cast hlo' _ hz, by exact_mod_cast hhi' _ hz⟩
    have hdomI := length_dom_Ioc (L := fineDensity x.A x.v) hf ((hdom b).trans hdens) hsupp2
    have hmb := band_collect_innovation hN2 hρpos x.controls hB hA1 hv0 hv1 hlohi
      (2 * SKSharp.BudgetScale.order n) hΔ hf hK0 hdomI
    set K := fineDensity x.A x.v with hKdef
    set M := (clockMass x.D.N x.D.β x.D.ρ)⁻¹ with hMdef
    set G := SKSharp.Energy.globalEnergyPrice
      (SKSharp.UpperFlank.cutoff s.C x.A x.v (((2 * SKSharp.BudgetScale.order n : ℕ) : ℝ) + 2))
      x.v (2 * SKSharp.BudgetScale.order n) with hGdef
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3600 * s.C + 6 := ⟨_, rfl⟩
    have hc1 : 1 ≤ c := by rw [hc]; linarith [s.c]
    have hc6 : 6 ≤ c := by rw [hc]; linarith [s.c]
    have hq1 : 1 ≤ (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) := one_le_pow₀ hL1
    have hZ1 : 1 ≤ c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) :=
      one_le_mul_of_one_le_of_one_le hc1 hq1
    have hηinv : (SKSharp.UpperFlank.cutoff s.C x.A x.v
        (((2 * SKSharp.BudgetScale.order n : ℕ) : ℝ) + 2))⁻¹ ≤
        c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) :=
      hinv.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL0.le _))
    have hvinv : x.v⁻¹ ≤ c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) := by
      have h1 : (x.A ^ (501/500:ℝ))⁻¹ ≤ x.v := by
        rw [← Real.rpow_neg hA0.le]
        exact hvA
      have h2 := inv_anti₀ (inv_pos.mpr (Real.rpow_pos_of_pos hA0 _)) h1
      rw [inv_inv] at h2
      have h3 : (SKSharp.BudgetScale.ell n) ^ (2 * s.B) ≤
          (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) := pow_le_pow_right₀ hL1 (by omega)
      have h4 : (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) ≤
          c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) :=
        le_mul_of_one_le_left (pow_nonneg hL0.le _) hc1
      exact h2.trans ((rpow_le_sq (x := 501/500) hA1 hAB (by norm_num)).trans (h3.trans h4))
    have hk'Z : ((2 * SKSharp.BudgetScale.order n : ℕ) : ℝ) + 2 ≤
        c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) := by
      have h5 : (SKSharp.BudgetScale.ell n) ^ 2 ≤ (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) :=
        pow_le_pow_right₀ hL1 (by omega)
      have h6 : 6 * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) ≤
          c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B) :=
        mul_le_mul_of_nonneg_right hc6 (pow_nonneg hL0.le _)
      linarith [hkL, h5, h6]
    have hGp := SKSharp.UpperFlank.globalPrice_le hcpos hv0 hZ1 hηinv hvinv
      (2 * SKSharp.BudgetScale.order n) hk'Z
    have key : 4 * (SKSharp.BudgetScale.ell n) ^ (2 * s.B) * SKSharp.radius n ^ 3 *
        (17324 * (c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B)) ^ 9) ≤
        (k:ℝ) * (SKSharp.BudgetScale.ell n) ^ (100 * (s.B + 1)) * SKSharp.radius n ^ 3 := by
      have hpow : (c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B)) ^ 9 =
          c ^ 9 * (SKSharp.BudgetScale.ell n) ^ ((4 + 2 * s.B) * 9) := by
        rw [mul_pow, ← pow_mul]
      have hexp : (SKSharp.BudgetScale.ell n) ^ (2 * s.B) *
          (SKSharp.BudgetScale.ell n) ^ ((4 + 2 * s.B) * 9) ≤
          (SKSharp.BudgetScale.ell n) ^ (100 * (s.B + 1)) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hL1 (by omega)
      have hc9 : 4 * 17324 * c ^ 9 ≤ (k:ℝ) := by
        rw [hc]
        exact hk
      rw [hpow]
      calc 4 * (SKSharp.BudgetScale.ell n) ^ (2 * s.B) * SKSharp.radius n ^ 3 *
            (17324 * (c ^ 9 * (SKSharp.BudgetScale.ell n) ^ ((4 + 2 * s.B) * 9)))
          = (4 * 17324 * c ^ 9) * SKSharp.radius n ^ 3 *
            ((SKSharp.BudgetScale.ell n) ^ (2 * s.B) *
              (SKSharp.BudgetScale.ell n) ^ ((4 + 2 * s.B) * 9)) := by ring
        _ ≤ (k:ℝ) * SKSharp.radius n ^ 3 * (SKSharp.BudgetScale.ell n) ^ (100 * (s.B + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc9 (pow_nonneg hr0 3)) hexp
              (mul_nonneg (pow_nonneg hL0.le _) (pow_nonneg hL0.le _))
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 3))
        _ = (k:ℝ) * (SKSharp.BudgetScale.ell n) ^ (100 * (s.B + 1)) * SKSharp.radius n ^ 3 := by
            ring
    refine ⟨_, ⟨hmb.nonneg, ?_⟩, hmb⟩
    rw [hr]
    rcases le_total 0 G with hG0 | hG0
    · calc K * M * G
          ≤ (4 * (SKSharp.BudgetScale.ell n) ^ (2 * s.B)) * SKSharp.radius n ^ 3 *
              (17324 * (c * (SKSharp.BudgetScale.ell n) ^ (4 + 2 * s.B)) ^ 9) :=
            mul_le_mul (mul_le_mul hKle hMinv hMinv0
                (mul_nonneg (by norm_num) (pow_nonneg hL0.le _))) hGp hG0
              (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL0.le _)) (pow_nonneg hr0 3))
        _ ≤ _ := key
    · have hneg : K * M * G ≤ 0 :=
        mul_nonpos_iff.mpr (Or.inl ⟨mul_nonneg hK0 hMinv0, hG0⟩)
      have hpos : 0 ≤ (k:ℝ) * (SKSharp.BudgetScale.ell n) ^ (100 * (s.B + 1)) *
          SKSharp.radius n ^ 3 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL0.le _)) (pow_nonneg hr0 3)
      linarith
  · have hempty : closedBand x.D s.top x.A x.v = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hfalse : ∀ᵐ z ∂χ, False := by
      filter_upwards [hsupp] with z hz
      rw [hempty] at hz
      exact hz
    have hχ0 : χ = 0 := ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hfalse)
    subst hχ0
    have hcol : collect (0 : Measure (Level × Level)) (shortOrderedEnd b) (innovation x.D) =
        fun _ => 0 := by
      funext ω
      simp [collect]
    refine ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
    · rw [hr]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL0.le _))
        (pow_nonneg hr0 3)
    · rw [hcol]
      exact ⟨memLp_top_const 0, le_rfl, by simp⟩

public theorem ShortOrderedInnovation : SKSharp.ShortOrderedInnovationStatement := by
  unfold SKSharp.ShortOrderedInnovationStatement SKSharp.ShortOrderedAlong
  intro s
  filter_upwards [eventually_ge_atTop (⌈4 * 17324 * (3600 * s.C + 6) ^ 9⌉₊)] with k hk
  filter_upwards [scope_eventually s] with n hn
  intro d _hkA hG b
  have hk' : 4 * 17324 * (3600 * s.C + 6) ^ 9 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have := hG.geom.finite
  exact innovation_at s d.x d.χ (fun b => hG.geom.dom b) hn hk' b

end SKSharp.Short.Proofs
