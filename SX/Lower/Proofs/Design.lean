module
public import SX.Lower.Statements.Start

namespace SKSharp.Lower.Proofs

open Filter Topology MeasureTheory Set

private lemma lowA02_radius_tendsto :
    Tendsto (fun n : ℕ => SKSharp.radius n) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp tendsto_natCast_atTop_atTop

private lemma lowA02_eventually {g : ℝ → ℝ} (hg : ContinuousAt g 0) {c : ℝ} (hc : g 0 < c) :
    ∀ᶠ n : ℕ in atTop, g (SKSharp.radius n) < c :=
  (hg.tendsto.comp lowA02_radius_tendsto).eventually (gt_mem_nhds hc)

private lemma lowA02_small {M k : ℝ} (hk : 0 < k) :
    ∀ᶠ b : ℝ in atTop, 10*M*(1/b^11) < k := by
  have h1 : Tendsto (fun b : ℝ => b^11) atTop atTop := tendsto_pow_atTop (by norm_num)
  have h2 : Tendsto (fun b : ℝ => 10*M*(b^11)⁻¹) atTop (𝓝 (10*M*0)) :=
    (tendsto_inv_atTop_zero.comp h1).const_mul (10*M)
  have h3 := h2.eventually (gt_mem_nhds (show 10*M*0 < k by rw [mul_zero]; exact hk))
  filter_upwards [h3] with b hb
  rw [one_div]
  exact hb

private lemma lowA02_alg (H M E K : ℝ) (hH : 0 ≤ H) (hM : 0 ≤ M) (hE : 0 < E) (hK : 0 < K) :
    ∃ B : ℝ, 2*H+M ≤ B ∧ 2 ≤ B*E ∧ 1 ≤ B*K := by
  refine ⟨2*H+M+2/E+1/K, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ 2/E := div_nonneg two_pos.le hE.le
    have h2 : 0 ≤ 1/K := (one_div_pos.mpr hK).le
    linarith
  · have e1 : 2/E*E = 2 := by field_simp
    have e2 : 0 ≤ (2*H+M)*E := mul_nonneg (by linarith) hE.le
    have e3 : 0 ≤ 1/K*E := mul_nonneg (one_div_pos.mpr hK).le hE.le
    have e4 : (2*H+M+2/E+1/K)*E = (2*H+M)*E + 2/E*E + 1/K*E := by ring
    linarith
  · have e1 : 1/K*K = 1 := by field_simp
    have e2 : 0 ≤ (2*H+M)*K := mul_nonneg (by linarith) hK.le
    have e3 : 0 ≤ 2/E*K := mul_nonneg (div_nonneg two_pos.le hE.le) hK.le
    have e4 : (2*H+M+2/E+1/K)*K = (2*H+M)*K + 2/E*K + 1/K*K := by ring
    linarith

public theorem Design : SKSharp.Low.DesignStatement := by
  unfold SKSharp.Low.DesignStatement
  intro P
  unfold SKSharp.Low.Along
  obtain ⟨M, hM⟩ := SKSharp.shapeBound
  have hη : 0 < P.η := by
    show 0 < (P.J.c - P.J.a)/8192
    exact div_pos (sub_pos.mpr P.J.width) (by norm_num)
  have hK : 0 < (P.J.c-P.J.a)/6*(P.J.k/2) :=
    mul_pos (div_pos (sub_pos.mpr P.J.width) (by norm_num)) (half_pos P.J.positive)
  obtain ⟨B, hBH, hBE, hBK⟩ := lowA02_alg P.J.H M (SKSharp.equilibrium P.β P.J.a)
    ((P.J.c-P.J.a)/6*(P.J.k/2)) P.J.bound.le hM.pos.le P.J.mass hK
  have hb : ∀ᶠ b : ℝ in atTop, 10*M*(1/b^11) < P.J.k := lowA02_small P.J.positive
  have hfit := SKSharp.Sides.fits_eventually hη
  filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with b hbk hb1
  have hb0 : 0 < b := by linarith
  have h1 : ∀ᶠ n : ℕ in atTop, 6*(SKSharp.radius n * b^4) < P.J.c - P.J.a :=
    lowA02_eventually (g := fun r => 6*(r*b^4)) (by fun_prop)
      (by simpa using P.J.width)
  have h2 : ∀ᶠ n : ℕ in atTop, SKSharp.radius n * b^4 < 1/b^11 :=
    lowA02_eventually (g := fun r => r*b^4) (by fun_prop)
      (by simp only [zero_mul]; exact one_div_pos.mpr (pow_pos hb0 11))
  have h3 : ∀ᶠ n : ℕ in atTop,
      (SKSharp.radius n ^ 4 / b^10) / P.β < SKSharp.equilibrium P.β P.J.a :=
    lowA02_eventually (g := fun r => (r^4/b^10)/P.β) (by fun_prop)
      (by simpa using P.J.mass)
  have h4 : ∀ᶠ n : ℕ in atTop, SKSharp.radius n / b^3 < P.J.q - P.J.c :=
    lowA02_eventually (g := fun r => r/b^3) (by fun_prop)
      (by simpa using sub_pos.mpr P.J.interior)
  have h5 : ∀ᶠ n : ℕ in atTop, Real.sqrt (3*SKSharp.radius n) < P.η :=
    lowA02_eventually (g := fun r => Real.sqrt (3*r))
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt
      (by simpa using hη)
  filter_upwards [h1, h2, h3, h4, h5, hfit, eventually_ge_atTop 2] with n e1 e2 e3 e4 e5 e6 hn2
  intro X hXb hXn
  have hr : X.r = SKSharp.radius n := by
    show SKSharp.radius X.n = _
    rw [hXn]
  have hL : X.L = SKSharp.radius n * b^4 := by
    show X.r * X.b^4 = _
    rw [hr, hXb]
  have hRe : X.r / X.b^3 = SKSharp.radius n / b^3 := by
    rw [hr, hXb]
  have hs : X.D.s = (SKSharp.radius n ^ 4 / b^10) / P.β := by
    rw [X.hs, hXn, hXb]
  have hrpos : 0 < SKSharp.radius n := SKSharp.radius_pos (by omega)
  have hLpos : 0 < X.L := by
    rw [hL]
    exact mul_pos hrpos (pow_pos hb0 4)
  have htile : SKSharp.Tiling P.J X.t X.L :=
    SKSharp.tiles P.J hLpos (by rw [hL]; exact e1.le)
  have hfin : IsFiniteMeasure X.χ := by
    show IsFiniteMeasure (volume.restrict X.region)
    exact SKSharp.LowerFork.retainedMeasure_finite hη.le (subset_refl _)
  have hmass : X.χ.real Set.univ ≤ 1 := by
    show (volume.restrict X.region).real Set.univ ≤ 1
    exact SKSharp.LowerFork.retainedMeasure_mass hη.le Measure.restrict_le_self
      (ae_restrict_mem (SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η))
  have hleast : ∀ i < X.d, SKSharp.radius n ^ 10 < 1/(2:ℝ)^(i^3) := fun i hi => by
    have h := X.least i hi
    rw [hXn] at h
    exact h
  have hfits : SKSharp.Sides.Fits X.r X.d P.η := by
    rw [hr]
    exact e6 X.d hleast
  have hsq : Real.sqrt (3*X.r) ≤ P.η := by
    rw [hr]
    exact e5.le
  have hdes : SKSharp.Design X.D P.J X.t B M X.L (1/X.b^11) (X.r/X.b^3) := by
    refine
      { beta := X.hβ
        tiling := htile
        shape := hM
        floor := by
          rw [hs]
          exact e3.le
        spread := by
          rw [hRe]
          exact div_pos hrpos (pow_pos hb0 3)
        top := by
          rw [hRe]
          linarith
        height := by
          rw [hL, hXb]
          exact e2.le
        small := by
          rw [hXb]
          exact hbk.le
        lipschitz := hBH
        mass := hBE
        density := by
          rw [show (P.J.c-P.J.a)/6*B*(P.J.k/2) = B*((P.J.c-P.J.a)/6*(P.J.k/2)) by ring]
          linarith [hBK] }
  exact ⟨htile, hfin, hmass, hfits, hsq, B, M, hdes⟩

end SKSharp.Lower.Proofs
