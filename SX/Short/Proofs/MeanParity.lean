module
public import SX.Short.Statements.Mean

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

public theorem MeanParity : SKSharp.Mean.ParityStatement := by
  unfold SKSharp.Mean.ParityStatement
  intro hDraw hSeed s
  obtain ⟨C, hC⟩ := hSeed s.β s.beta
  refine ⟨⌈(2:ℝ)^C * (2 + |s.K.far|)⌉₊, ?_⟩
  intro n x f hcore
  obtain ⟨hBase, hpt, -, -, -⟩ := hcore
  obtain ⟨-, -, hae⟩ := hBase
  have hβ : x.D.β = s.β := x.time.2.1
  have hmass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hv : 0 ≤ x.v := le_trans (Real.rpow_nonneg (zero_le_one.trans x.one) _) x.high
  have ha : (2:ℝ)^C * (2 + |s.K.far|) ≤ ((⌈(2:ℝ)^C * (2 + |s.K.far|)⌉₊ : ℕ) : ℝ) :=
    Nat.le_ceil _
  unfold SKSharp.Mean.parity
  filter_upwards [hae] with p hp
  obtain ⟨hpc, hgain⟩ := hp
  obtain ⟨hPt, -⟩ := hpt p hpc
  obtain ⟨hdom, -, -, -, hside⟩ := hPt
  have hK := hC x.D f.m f.hm f.size hβ f.ht f.hc hmass 0 (by norm_num)
    SKSharp.shortTiePool (by simp [SKSharp.shortTiePool]) (SKSharp.Mean.chart p) hdom
    (fun _ => 1) (by intro z z' _; rfl)
  dsimp only at hK
  simp only [hside, abs_one, one_mul, zero_add, one_pow, mul_one] at hK
  rw [(hDraw x p).1, (hDraw x p).2] at hK
  have hU : f.meanU p = -(combTwoCurrent x.D f.ht.1 (CompactRow.ofTrial x.D f.hm f.ht f.hc)
      (none, false) (none, true) (fun _ => 1) (jointTree (SKSharp.Mean.chart p)) p
      SKSharp.shortTiePool) := rfl
  have hI : 0 ≤ varianceIntegrand x.D p := integral_nonneg fun _ => sq_nonneg _
  have hT : 0 ≤ physicalThermalSquare x.D p := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hb0, hb1⟩ := SKSharp.blendRange x.D f.ht.1
  have hb2 : (SKSharp.blend x.D)^2/2 ≤ 1 := by nlinarith
  have hZ : |(SKSharp.blend x.D)^2/2 * rightCurvature x.D (varianceMap x.D p) *
      varianceIntegrand x.D p| ≤ |rightCurvature x.D (varianceMap x.D p)| * varianceIntegrand x.D p := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (SKSharp.blend x.D)^2/2),
      abs_of_nonneg hI]
    have hrI : 0 ≤ |rightCurvature x.D (varianceMap x.D p)| := abs_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hb2) (mul_nonneg hrI hI)]
  have hY := abs_le.mp hK
  have hZa := abs_le.mp hZ
  have h1 : (2:ℝ)^C * (cdf x.D p + (varianceMap x.D p:ℝ)) ≤
      (2:ℝ)^C * ((2 + |s.K.far|) * x.v) :=
    mul_le_mul_of_nonneg_left hgain (by positivity)
  have h2 : (2:ℝ)^C * (cdf x.D p + (varianceMap x.D p:ℝ)) * physicalThermalSquare x.D p ≤
      (2:ℝ)^C * ((2 + |s.K.far|) * x.v) * physicalThermalSquare x.D p :=
    mul_le_mul_of_nonneg_right h1 hT
  have h3 : (2:ℝ)^C * ((2 + |s.K.far|) * x.v) * physicalThermalSquare x.D p ≤
      ((⌈(2:ℝ)^C * (2 + |s.K.far|)⌉₊ : ℕ) : ℝ) * x.v * physicalThermalSquare x.D p := by
    nlinarith [mul_le_mul_of_nonneg_right ha (mul_nonneg hv hT)]
  rw [hU, abs_neg, abs_le]
  constructor <;> linarith [hY.1, hY.2, hZa.1, hZa.2, h2, h3]

end SKSharp.Short.Proofs
