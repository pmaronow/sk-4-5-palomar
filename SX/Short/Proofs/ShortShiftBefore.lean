module
public import SX.Short.Statements.ShiftPaths

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Topology SKUpper

private lemma exp_threshold (a : ℕ) (b : ℝ) :
    ∃ K : ℕ, a ≤ K ∧ ∀ k : ℕ, K ≤ k → (2:ℝ)^a * (2*(k:ℝ) + b) ≤ 2^k := by
  have h1 : Tendsto (fun k : ℕ => (k:ℝ)^(1:ℕ) / (2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_two
  have h0 : Tendsto (fun k : ℕ => (k:ℝ)^(0:ℕ) / (2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 0 one_lt_two
  have hT := (h1.const_mul (2*(2:ℝ)^a)).add (h0.const_mul (b*(2:ℝ)^a))
  simp only [mul_zero, zero_add] at hT
  have hev := hT.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 hev
  refine ⟨max K₁ a, le_max_right _ _, fun k hk => ?_⟩
  have hk1 : 2*(2:ℝ)^a*((k:ℝ)^(1:ℕ)/(2:ℝ)^k) + b*(2:ℝ)^a*((k:ℝ)^(0:ℕ)/(2:ℝ)^k) < 1 :=
    hK₁ k ((le_max_left _ _).trans hk)
  have hpos : (0:ℝ) < 2^k := by positivity
  have eq : 2*(2:ℝ)^a*((k:ℝ)^(1:ℕ)/(2:ℝ)^k) + b*(2:ℝ)^a*((k:ℝ)^(0:ℕ)/(2:ℝ)^k)
      = (2:ℝ)^a*(2*(k:ℝ)+b)/2^k := by
    simp only [pow_one, pow_zero]; ring
  rw [eq, div_lt_one hpos] at hk1
  exact hk1.le

private lemma radius_absorb {N : ℕ} (hN : 1 ≤ N) :
    (SKSharp.radius N)^12 * (N:ℝ) ≤ 1 := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hne : (N:ℝ) ≠ 0 := by linarith
  unfold SKSharp.radius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N), ← Real.rpow_add_one hne]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN' (by norm_num)

private lemma arith_core (d a k j N : ℕ) (β ρ A : ℝ) (hβ : 1 ≤ β) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1)
    (hN : 1 ≤ N) (hA : 1 ≤ A) (hak : a ≤ k)
    (hK : (2:ℝ)^a * (2*(k:ℝ) + 16*β^2) ≤ 2^k) :
    ((2:ℝ)^(a*(d+1)^2) + 1) * ((k:ℝ) * A^10 / ((N:ℝ)*(β^2*ρ)))
      + (2:ℝ)^(a*(d+1)^2) * (SKSharp.radius N)^12 * 16
    ≤ (2:ℝ)^(k*(d+1)^2) * (((j:ℝ)+1)^200) * A^150 / ((N:ℝ)*(β^2*ρ)) := by
  have hT1 : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hβr : (0:ℝ) < β := by linarith
  have hM : 0 < (N:ℝ)*(β^2*ρ) := by positivity
  have hC1 : (1:ℝ) ≤ (2:ℝ)^(a*(d+1)^2) := one_le_pow₀ (by norm_num)
  have hC0 : (0:ℝ) ≤ (2:ℝ)^(a*(d+1)^2) := by positivity
  have hkey1 : (2:ℝ)^(a*(d+1)^2) * (2:ℝ)^(k-a) ≤ (2:ℝ)^(k*(d+1)^2) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hak
    rw [Nat.add_sub_cancel_left]
    nlinarith
  have h2k : 2*(k:ℝ) + 16*β^2 ≤ (2:ℝ)^(k-a) := by
    have hsplit : (2:ℝ)^k = (2:ℝ)^a * (2:ℝ)^(k-a) := by
      rw [← pow_add, Nat.add_sub_of_le hak]
    rw [hsplit] at hK
    exact le_of_mul_le_mul_left hK (by positivity)
  have hCK : (2:ℝ)^(a*(d+1)^2) * (2*(k:ℝ) + 16*β^2) ≤ (2:ℝ)^(k*(d+1)^2) :=
    (mul_le_mul_of_nonneg_left h2k hC0).trans hkey1
  have hr12 : (SKSharp.radius N)^12 * (N:ℝ) ≤ 1 := radius_absorb hN
  have hr0 : 0 ≤ SKSharp.radius N := by
    unfold SKSharp.radius; positivity
  have hA150 : (1:ℝ) ≤ A^150 := one_le_pow₀ hA
  have hA10 : A^10 ≤ A^150 := pow_le_pow_right₀ hA (by norm_num)
  have hP1 : (1:ℝ) ≤ ((j:ℝ)+1)^200 := by
    apply one_le_pow₀
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  set C : ℝ := (2:ℝ)^(a*(d+1)^2) with hCdef
  set P : ℝ := ((j:ℝ)+1)^200 with hPdef
  set Pk : ℝ := (2:ℝ)^(k*(d+1)^2) with hPkdef
  set M : ℝ := (N:ℝ)*(β^2*ρ) with hMdef
  set r : ℝ := SKSharp.radius N with hrdef
  have hPk0 : 0 ≤ Pk := by rw [hPkdef]; positivity
  have hA0 : 0 ≤ A^150 := by positivity
  have hrM : r^12 * M ≤ β^2 := by
    have e : r^12 * M = (r^12 * (N:ℝ)) * (β^2*ρ) := by rw [hMdef]; ring
    rw [e]
    calc (r^12 * (N:ℝ)) * (β^2*ρ) ≤ 1 * (β^2*ρ) :=
          mul_le_mul_of_nonneg_right hr12 (mul_nonneg (sq_nonneg β) hρ0.le)
    _ ≤ β^2 := by rw [one_mul]; exact mul_le_of_le_one_right (sq_nonneg β) hρ
  have hk1 : 0 ≤ (C+1)*(k:ℝ) := mul_nonneg (by linarith) hk0
  have s1 : (C+1)*((k:ℝ)*A^10) ≤ (C+1)*k*A^150 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hA10 hk1
  have s2 : C*r^12*16*M ≤ 16*C*β^2 := by
    have e : C*r^12*16*M = 16*C*(r^12*M) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hrM (by linarith)
  have s2' : 16*C*β^2 ≤ 16*C*β^2*A^150 :=
    le_mul_of_one_le_right (by positivity) hA150
  have s3 : (C+1)*(k:ℝ) + 16*C*β^2 ≤ Pk := by
    have h1 : (C+1)*(k:ℝ) ≤ 2*C*k :=
      mul_le_mul_of_nonneg_right (by linarith) hk0
    have e : C*(2*(k:ℝ) + 16*β^2) = 2*C*k + 16*C*β^2 := by ring
    linarith [hCK, e, h1]
  have s4 : (C+1)*((k:ℝ)*A^10) + C*r^12*16*M ≤ ((C+1)*k + 16*C*β^2) * A^150 := by
    have e4 : ((C+1)*k + 16*C*β^2) * A^150 = (C+1)*k*A^150 + 16*C*β^2*A^150 := by ring
    linarith [s1, s2, s2', e4]
  have s5 : ((C+1)*k + 16*C*β^2) * A^150 ≤ Pk * A^150 :=
    mul_le_mul_of_nonneg_right s3 hA0
  have s6 : Pk * A^150 ≤ Pk * P * A^150 := by
    calc Pk * A^150 ≤ Pk * A^150 * P := le_mul_of_one_le_right (mul_nonneg hPk0 hA0) hP1
    _ = Pk * P * A^150 := by ring
  have key : (C+1)*((k:ℝ)*A^10) + C*r^12*16*M ≤ Pk * P * A^150 := by
    linarith [s4, s5, s6]
  have eqL : (C+1) * ((k:ℝ) * A^10 / M) + C * r^12 * 16
      = ((C+1)*((k:ℝ)*A^10) + C*r^12*16*M)/M := by
    field_simp
  rw [eqL]
  exact div_le_div_of_nonneg_right key hM.le

private lemma free_real_le_one (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [measureReal_def, freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private lemma eta_le_free {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    x.η₀ ≤ freeMeasure x.D := by
  have hc := SKSharp.UpperFlank.coarseRetainedBand_le (O := x.O) (D := x.D) (top := s.top)
    (A := x.A) (W := SKSharp.UpperFlank.width (SKSharp.radius x.D.N) x.A) (i := x.i) (s := x.U)
  have h1 : x.η₀ ≤ SKSharp.UpperFlank.baseBand x.O x.D s.top x.A x.i :=
    (Measure.restrict_le_self.trans hc).trans Measure.restrict_le_self
  exact (h1.trans (SKSharp.UpperFlank.baseBand_le x.O x.D s.top x.A x.i).2).trans
    Measure.restrict_le_self

private lemma chi_real_le_one {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid) (hA : 1 ≤ x.A) (hr : 0 < x.r) :
    u.χ.real univ ≤ 1 := by
  obtain ⟨b, hb⟩ := hu.caps
  have hζfree : u.ζ ≤ freeMeasure x.D := hb.sub.trans (eta_le_free x)
  have hζ : u.ζ.real univ ≤ 1 := by
    have h1 : u.ζ univ ≤ freeMeasure x.D univ := Measure.le_iff'.1 hζfree univ
    have h2 : u.ζ.real univ ≤ (freeMeasure x.D).real univ := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (freeMeasure_univ_lt_top x.D).ne h1
    linarith [free_real_le_one x.D]
  have hmeas : Measurable u.o := hu.growth.rankMeas
  have hL : 0 ≤ 2 * SKSharp.UpperFlank.upperRankShift x.r x.A x.d := by
    have := SKSharp.UpperFlank.upperRankShift_pos hr (by linarith : (0:ℝ) < x.A) x.d
    linarith
  have hle : u.χ univ ≤ ENNReal.ofReal (u.ζ.real univ) := by
    calc u.χ univ = u.χ.map u.o univ := by
          rw [Measure.map_apply hmeas MeasurableSet.univ]; rfl
    _ ≤ SKSharp.UpperFlank.scheduledRankLaw u.ζ x.r x.A x.d u.j univ :=
          Measure.le_iff'.1 hu.scheduled univ
    _ = volume (SKSharp.UpperFlank.scheduledRanks u.ζ x.r x.A x.d u.j) := by
          rw [SKSharp.UpperFlank.scheduledRankLaw, Measure.restrict_apply MeasurableSet.univ,
            univ_inter]
    _ ≤ volume (Ioo 0 (u.ζ.real univ - 2 * SKSharp.UpperFlank.upperRankShift x.r x.A x.d)) := by
          apply measure_mono
          intro q hq
          exact (show q ∈ Ioo 0 (u.ζ.real univ - 2 * SKSharp.UpperFlank.upperRankShift x.r x.A x.d)
            \ _ from hq).1
    _ = ENNReal.ofReal (u.ζ.real univ - 2 * SKSharp.UpperFlank.upperRankShift x.r x.A x.d) := by
          rw [Real.volume_Ioo, sub_zero]
    _ ≤ ENNReal.ofReal (u.ζ.real univ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hχ : u.χ.real univ ≤ u.ζ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal measureReal_nonneg hle
  linarith

private lemma majorant_anchor {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {χ : Measure T} [IsFiniteMeasure χ]
    {H : T → Ω → ℝ} {Z : Ω → ℝ} {M C E B : ℝ} {F : T → ℝ}
    (hb : ∀ᵐ z ∂χ, MemLp (H z) ⊤ P)
    (hfix : Moving.Majorant χ (fun z => ∫ ω, H z ω ^ 2 * Z ω ∂P) (C * (∫ ω, Z ω ∂P) + E * M))
    (hZ : Delay.Mark P Z M) (hF : ∀ᵐ z ∂χ, 0 ≤ F z ∧ F z ≤ ∫ ω, H z ω * Z ω ∂P)
    (hχ : χ.real univ ≤ 1) (hc : ∫ ω, Z ω ∂P ≤ B) (hC : 0 ≤ C) :
    Moving.Majorant χ F ((C + 1) * B + E * M) := by
  obtain ⟨g, hgi, hgm, hgp⟩ := hfix
  have hc0 : 0 ≤ ∫ ω, Z ω ∂P := hZ.nonneg
  refine ⟨fun z => g z + ∫ ω, Z ω ∂P, hgi.add (integrable_const _), ?_, ?_⟩
  · show ∫ z, (g z + ∫ ω, Z ω ∂P) ∂χ ≤ _
    rw [integral_add hgi (integrable_const _), integral_const, smul_eq_mul]
    have h1 : χ.real univ * (∫ ω, Z ω ∂P) ≤ ∫ ω, Z ω ∂P := mul_le_of_le_one_left hc0 hχ
    have h2 : C * (∫ ω, Z ω ∂P) ≤ C * B := mul_le_mul_of_nonneg_left hc hC
    nlinarith
  · filter_upwards [hb, hF, hgp] with z hbz hFz hgz
    have hi1 : Integrable (fun ω => H z ω * Z ω) P :=
      (hbz.fun_mul hZ.bounded).integrable (show (1:ENNReal) ≤ ⊤ from le_top)
    have hi2 : Integrable (fun ω => H z ω ^ 2 * Z ω) P :=
      ((Power.boundedPow hbz 2).fun_mul hZ.bounded).integrable (show (1:ENNReal) ≤ ⊤ from le_top)
    have hi3 : Integrable Z P := hZ.bounded.integrable (show (1:ENNReal) ≤ ⊤ from le_top)
    have hpt : ∫ ω, H z ω * Z ω ∂P ≤ ∫ ω, (H z ω ^ 2 * Z ω + Z ω) ∂P := by
      apply integral_mono_ae hi1 (hi2.add hi3)
      filter_upwards [hZ.range] with ω hω
      show H z ω * Z ω ≤ H z ω ^ 2 * Z ω + Z ω
      nlinarith [mul_nonneg hω.1 (sq_nonneg (H z ω - 1/2)), hω.1]
    have hsum : ∫ ω, (H z ω ^ 2 * Z ω + Z ω) ∂P = (∫ ω, H z ω ^ 2 * Z ω ∂P) + ∫ ω, Z ω ∂P :=
      integral_add hi2 hi3
    have hg1 : 0 ≤ g z := hgz.1
    have hg2 : (∫ ω, H z ω ^ 2 * Z ω ∂P) ≤ g z := hgz.2
    refine ⟨by linarith [hg1, hc0], ?_⟩
    show F z ≤ g z + ∫ ω, Z ω ∂P
    linarith [hFz.2, hpt, hsum, hg2]

public theorem ShortShiftBefore : SKSharp.ShortShiftBeforeStatement := by
  intro hCut Z _ s a
  obtain ⟨K, haK, hK⟩ := exp_threshold a (16 * s.β ^ 2)
  filter_upwards [hCut s, eventually_ge_atTop K] with k hk hkK
  filter_upwards [hk] with n hn
  intro x hkA u hu f w hw hP
  obtain ⟨hWt, hAnc⟩ := hP
  have hWt' : u.Weighted f w a := hWt
  have hAnc' : u.Anchored f w := hAnc
  show u.Earlier f w k
  obtain ⟨q, B, hAn⟩ := hn x hkA f
  obtain ⟨hq, hBint, hBint2, hBy⟩ := hAn
  have := hu.listFinite
  have : IsFiniteMeasure (freeMeasure x.D) := ⟨freeMeasure_univ_lt_top x.D⟩
  have hβD : x.D.β = s.β := x.time.2.1
  have hND : 1 ≤ x.D.N := by
    have h1 : x.D.N = n := x.time.1
    have h2 := x.size
    omega
  have hr : 0 < x.r := by
    show 0 < SKSharp.radius x.D.N
    unfold SKSharp.radius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < x.D.N by omega)) _
  have hχ1 : u.χ.real univ ≤ 1 := chi_real_le_one u hu x.one hr
  have hak : a ≤ k := haK.trans hkK
  have hρ0 : 0 < x.D.ρ := f.ht.1
  have hρ1 : x.D.ρ ≤ 1 := f.ht.2.le
  have hβ1 : 1 ≤ s.β := (s.beta).le
  have hM : x.M = (x.D.N:ℝ) * (x.D.β^2 * x.D.ρ) := rfl
  refine ⟨fun y => ((Sides.price w.length a) + 1) * B y
    + (Sides.price w.length a * x.r^12) * 16, ?_, ?_, ?_⟩
  · exact (hBint.const_mul _).add (integrable_const _)
  · rw [integral_add (hBint.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul]
    have hfree1 := free_real_le_one x.D
    have hE0 : 0 ≤ (Sides.price w.length a * x.r^12) * 16 := by
      have : 0 ≤ x.r := hr.le
      unfold Sides.price
      positivity
    have h1 : ((Sides.price w.length a) + 1) * ∫ y, B y ∂freeMeasure x.D
        ≤ ((Sides.price w.length a) + 1) * ((k:ℝ) * x.A^10 / x.M) := by
      apply mul_le_mul_of_nonneg_left hBint2
      unfold Sides.price; positivity
    have h2 : (freeMeasure x.D).real univ * ((Sides.price w.length a * x.r^12) * 16)
        ≤ (Sides.price w.length a * x.r^12) * 16 := mul_le_of_le_one_left hE0 hfree1
    have harith := arith_core w.length a k u.j x.D.N s.β x.D.ρ x.A hβ1 hρ0 hρ1 hND x.one hak
      (hK k hkK)
    have hRHS : Sides.price w.length k * SKSharp.UpperFlank.shortPolynomial u.j * x.A^150 / x.M
        = (2:ℝ)^(k*(w.length+1)^2) * (((u.j:ℝ)+1)^200) * x.A^150
          / ((x.D.N:ℝ) * (s.β^2 * x.D.ρ)) := by
      rw [hM, hβD]
      unfold Sides.price SKSharp.UpperFlank.shortPolynomial
      rfl
    have hLHS : ((Sides.price w.length a) + 1) * ((k:ℝ) * x.A^10 / x.M)
        + (Sides.price w.length a * x.r^12) * 16
        = ((2:ℝ)^(a*(w.length+1)^2) + 1) * ((k:ℝ) * x.A^10 / ((x.D.N:ℝ) * (s.β^2 * x.D.ρ)))
          + (2:ℝ)^(a*(w.length+1)^2) * (SKSharp.radius x.D.N)^12 * 16 := by
      rw [hM, hβD]
      unfold Sides.price
      ring
    show _ ≤ Sides.price w.length k * SKSharp.UpperFlank.shortPolynomial u.j * x.A^150 / x.M
    rw [hRHS]
    linarith [h1, h2, harith, hLHS]
  · filter_upwards [hBy] with y hy
    obtain ⟨hMark, hcy⟩ := hy
    have hfix := hWt'.1.fixed hMark
    have hF := hAnc' q hq y
    have hb := hWt'.1.bounded.mono fun z h => h.1
    exact majorant_anchor hb hfix hMark hF hχ1 hcy (by unfold Sides.price; positivity)

end SKSharp.Short.Proofs
