module
public import SX.Lower.Statements.Off

namespace SKSharp.Lower.Proofs

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Energy SKSharp.Thermal SKSharp.Low
open scoped NNReal ENNReal Topology

private lemma band_of_trace {D : Trial} (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {β v A C d Q S K ε : ℝ}
    (hv : 0 < v) (hA : 0 < A) (hS : SignedThermalData D β v A C d Q S K ε) {T : ℝ}
    (hT : (∫ q, meanHessianSquare D q ∂freeMeasure D) ≤ T) :
    bandScoreEnergy D v ≤ T/(A*v) := by
  refine bandScoreEnergy_of_integratedTrace D hN ht hv hA ?_ hT
  intro q hq
  have hq' : v ≤ (q:ℝ) := hq
  exact hS.cdf (q:ℝ) ⟨by linarith only [hq', hv], q.property.2⟩

private lemma tail_of_signed {D : Trial} [IsFiniteMeasure (freeMeasure D)] (hN : 2 ≤ D.N)
    (ht : 0 < D.ρ) {β v A C d Q S K ε : ℝ}
    (hS : SignedThermalData D β v A C d Q S K ε) :
    (∫ p in cutoffBand v, physicalThermalSquare D p ∂freeMeasure D) ≤
      3*Q/clockMass D.N D.β D.ρ := by
  have hj : Integrable (SKUpper.longitudinal D) (freeMeasure D) :=
    Integrable.of_bound (native_longitudinal_continuous D hN ht).measurable.aestronglyMeasurable 4
      (.of_forall fun p => (Real.norm_of_nonneg (native_longitudinal_nonneg D p)).trans_le
        (native_longitudinal_le_four D p))
  have hm := meanCovarianceSquare_integrable (ν := freeMeasure D) D hN ht
  have hUni : ∀ p, physicalThermalSquare D p =
      meanCovarianceSquare D p + 2*SKUpper.longitudinal D p := (native.thermal.1 D hN ht).2
  simp_rw [hUni]
  rw [integral_add hm.integrableOn (hj.integrableOn.const_mul 2), integral_const_mul]
  have hsplit : 3*Q/clockMass D.N D.β D.ρ = Q/clockMass D.N D.β D.ρ + 2*(Q/clockMass D.N D.β D.ρ) := by
    ring
  rw [hsplit]
  linarith only [hS.transverse, hS.longitudinal]

private lemma three_along (P : Parameters) (g : ℕ) :
    ∃ C : ℕ, Along P fun X => X.Geo g → X.Charts →
      (∫ z in cutoffBand (P.J.a/2), Moving.scoreRate X.D z ∂freeMeasure X.D) ≤ 2^C * X.r^3 ∧
      bandScoreEnergy X.D (P.J.a/2) ≤ 2^C * X.r^3 ∧
      (∫ z in cutoffBand (P.J.a/2), physicalThermalSquare X.D z ∂freeMeasure X.D) ≤ 2^C * X.r^3 := by
  obtain ⟨M, hM⟩ := SKSharp.shapeBound
  have hv : 0 < P.J.a/2 := half_pos P.J.start
  have hv₁ : P.J.a/2 ≤ 1 := by linarith only [P.J.width, P.J.interior.trans P.J.top.2]
  obtain ⟨A, C₀, d, Q, S, K, H, hA, hC₀, hd, hQ, hS, hK, hH, hEv⟩ :=
    signedThermalData_eventually P.hβ P.J hM P.hA hv hv₁
  obtain ⟨K₀, hK₀, hTrace⟩ := signed_integrated_trace P.hβ P.J
  have hβ2 : 0 < P.β^2 := pow_pos (zero_lt_one.trans P.hβ) 2
  have hAv : 0 < A*(P.J.a/2) := mul_pos hA hv
  have ha : 0 ≤ S/P.β^2 := div_nonneg hS.le hβ2.le
  have hb : 0 ≤ 3*Q/P.β^2 := div_nonneg (by linarith only [hQ]) hβ2.le
  have hc : 0 ≤ (K₀+P.A)/(P.β^2*(A*(P.J.a/2))) :=
    div_nonneg (by linarith only [hK₀, P.hA]) (mul_pos hβ2 hAv).le
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt
    (S/P.β^2 + 3*Q/P.β^2 + (K₀+P.A)/(P.β^2*(A*(P.J.a/2)))) (by norm_num : (1:ℝ) < 2)
  refine ⟨C, ?_⟩
  filter_upwards [hEv] with b hb'
  filter_upwards [hb'] with n hn
  intro X hXb hXn hGeo _
  subst hXb hXn
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  have hr3 : 0 ≤ radius X.n^3 := pow_nonneg (radius_pos hn0).le 3
  have hSD := hn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small
  have hclock : clockMass X.D.N X.D.β X.D.ρ = P.β^2/radius X.n^3 :=
    signed_clockMass_eq hn0 X.hN X.hβ X.hρ
  have ha' : S/P.β^2 ≤ 2^C := by linarith only [hC, hb, hc]
  have hb' : 3*Q/P.β^2 ≤ 2^C := by linarith only [hC, ha, hc]
  have hc' : (K₀+P.A)/(P.β^2*(A*(P.J.a/2))) ≤ 2^C := by linarith only [hC, ha, hb]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hSD.score
    rw [hclock] at h1
    have h2 : S/(P.β^2/radius X.n^3) = (S/P.β^2) * radius X.n^3 := by
      rw [div_div_eq_mul_div]; ring
    calc _ ≤ S/(P.β^2/radius X.n^3) := h1
      _ = (S/P.β^2) * radius X.n^3 := h2
      _ ≤ 2^C * radius X.n^3 := mul_le_mul_of_nonneg_right ha' hr3
  · obtain ⟨B₀, M₀, hDes⟩ := hGeo.design
    have hTr := hTrace hDes X.formula hN2 hρ X.small
    have hband : bandScoreEnergy X.D (P.J.a/2) ≤
        ((K₀+P.A)/clockMass X.D.N X.D.β X.D.ρ)/(A*(P.J.a/2)) :=
      band_of_trace hN2 hρ hv hA hSD hTr
    rw [hclock] at hband
    have hmix : ((K₀+P.A)/(P.β^2/radius X.n^3))/(A*(P.J.a/2)) =
        ((K₀+P.A)/(P.β^2*(A*(P.J.a/2)))) * radius X.n^3 := by
      rw [div_div_eq_mul_div, div_div]; ring
    exact hband.trans (hmix.le.trans (mul_le_mul_of_nonneg_right hc' hr3))
  · have : IsFiniteMeasure (freeMeasure X.D) := parisiFreeMeasure_finite X.D.profile.val X.D.s
    have htail := tail_of_signed hN2 hρ hSD
    rw [hclock] at htail
    have h4 : 3*Q/(P.β^2/radius X.n^3) = (3*Q/P.β^2) * radius X.n^3 := by
      rw [div_div_eq_mul_div]; ring
    exact htail.trans (h4.le.trans (mul_le_mul_of_nonneg_right hb' hr3))

end SKSharp.Lower.Proofs

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open ProbabilityTheory
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Path SKSharp.Moving SKSharp.LowerFork
open SKSharp.Low SKSharp.Heat.CompactShape
open scoped Classical ENNReal Topology

private lemma sideAverage_one_sum {D : Trial} {j : ℕ} (x : JointTimes j)
    (f : Fin j → JointTest j D.N) (ω : Path.Point D) :
    jointSideAverage D x (fun w => 1 + ∑ i, f i w) ω =
      1 + ∑ i, jointSideAverage D x (f i) ω := by
  let S := SKSharp.Heat.Placement.comb (jointPast x.1)
  let φ (i : Fin j) (y : SideOutcome D.N S) := f i (fun o => readSideName D S y (.inl o))
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hmk : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  have hprob : IsProbabilityMeasure ((S.trialSideKernel D) ω) :=
    IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel D) ω
  change (∫ y, 1 + ∑ i, φ i y ∂S.trialSideKernel D ω) =
    1 + ∑ i, ∫ y, φ i y ∂S.trialSideKernel D ω
  rw [integral_add Integrable.of_finite (integrable_finsetSum _ fun _ _ => Integrable.of_finite)]
  simp [integral_const, probReal_univ, integral_finsetSum]

private lemma sidePair_memLp_off {D : Trial} (q : Level) (w : ℝ) (m : ℕ) :
    MemLp (Path.sidePair D q w m) ⊤ (Path.law D) := by
  refine MemLp.of_bound
    ((SKSharp.Path.sidePair_meas D w m).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    ((2 / |w|) ^ m) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Path.sidePair_nonneg D q w m ω)]
  exact Path.sidePair_bound D q w m ω

private lemma pp_of_le_off {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {q p : Level} (hqp : q ≤ p) (W : ℝ) (m : ℕ) :
    SKSharp.Heat.Sites.pairProjection D p q W m =ᵐ[Path.law D] Path.sidePair D q W m := by
  have h := SKSharp.Energy.pairProjection_eq_cut D hN hρ p q W m
  rw [min_eq_right hqp] at h
  rw [condExp_of_stronglyMeasurable (Path.pastLe hN hρ q)
    (SKSharp.Sides.side_known hN hρ q W m).stronglyMeasurable
    ((sidePair_memLp_off q W m).integrable le_top)] at h
  exact h

private lemma chargeAverage_pair {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hJS : SKSharp.JointSlotsStatement) (hCh : X.Charts) (s : History.Word) (hs : s.length < X.d)
    (x : ℝ) (hx : x ∈ X.region) (i : Fin (row s).length) (n : ℕ) :
    jointSideAverage X.D (X.times (row s) false x)
      (fun z => |X.charge (row s) i x z| ^ n) =ᵐ[Path.law X.D]
        Path.sidePair X.D (X.past (row s) x i) (X.widths (row s) i) n := by
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  have hDom := hCh.strict (row s) (by simp [depth, row]; omega) false x hx
  have hWeak : X.times (row s) false x ∈ jointDomain X.D (row s).length (· ≤ ·) := by
    obtain ⟨h1,h2⟩ := hDom
    exact ⟨h1.imp fun hh => le_of_lt hh,h2⟩
  obtain ⟨_,hc⟩ := hJS X.D (row s).length (X.times (row s) false x) hWeak
  obtain ⟨c,hl,hr,hcharge⟩ := hc i
  have hlt : X.past (row s) x i < X.mark (row s) false x := by
    obtain ⟨h1,_⟩ := hDom
    exact (List.pairwise_append.mp h1).2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _
      (List.mem_singleton_self _)
  have hcm := c.charge_marginal X.D hN hρ (X.widths (row s) i) n
  have hJ : (fun ω => jointSideAverage X.D (X.times (row s) false x)
        (fun z => |X.charge (row s) i x z| ^ n) ω) =ᵐ[Path.law X.D]
      fun ω => SKSharp.Heat.Sites.pairProjection X.D (X.mark (row s) false x)
        (X.past (row s) x i) (X.widths (row s) i) n ω := by
    filter_upwards [hcm] with ω hω
    refine Eq.trans ?_ hω
    simp only [jointSideAverage]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hpnt : X.charge (row s) i x
        (fun o => readSideName X.D (SKSharp.Heat.Placement.comb
          (jointPast (X.times (row s) false x).1)) y (.inl o)) =
        c.charge X.D (X.widths (row s) i) y := by
      unfold Sample.charge
      dsimp only
      change (overlap X.D.N
          (readSideName X.D (SKSharp.Heat.Placement.comb
            (jointPast (X.times (row s) false x).1)) y (.inl (some i,false)))
          (readSideName X.D (SKSharp.Heat.Placement.comb
            (jointPast (X.times (row s) false x).1)) y (.inl (some i,true))) -
        expectedSelfOverlap X.D ((X.times (row s) false x).1 i)) /
          X.widths (row s) i = c.charge X.D (X.widths (row s) i) y
      rw [← hcharge (X.widths (row s) i) y]
    change |X.charge (row s) i x
        (fun z => readSideName X.D (SKSharp.Heat.Placement.comb
          (jointPast (X.times (row s) false x).1)) y (.inl z))| ^ n =
      |c.charge X.D (X.widths (row s) i) y| ^ n
    rw [hpnt]
  filter_upwards [hJ, pp_of_le_off hN hρ hlt.le (X.widths (row s) i) n] with ω h1 h2
  exact h1.trans h2

private lemma nat_cast_le_two_pow_off (n : ℕ) : (n : ℝ) ≤ (2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    nlinarith

private lemma succ_le_two_pow_off {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) + 1 ≤ (2:ℝ)^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k; norm_num
    · have hk' : 1 ≤ k := by omega
      have hprev := ih hk'
      rw [pow_succ]
      push_cast
      nlinarith [hprev]

private lemma off_moment_growth (g k : ℕ) (hk : 1 ≤ k) :
    (2 * (k:ℝ) + 2) *
      (1 + (k:ℝ) * (((2:ℝ)^g * ((8*k:ℕ):ℝ)^7)^(8*k))) ≤
      (2:ℝ)^((250+10*g)*k^2) := by
  have hkpow : (k:ℝ) ≤ (2:ℝ)^k := nat_cast_le_two_pow_off k
  have h8 : (8:ℝ)*(k:ℝ) ≤ (2:ℝ)^(4*k) := by
    calc (8:ℝ)*(k:ℝ) ≤ 8*(2:ℝ)^k := by nlinarith [hkpow]
      _ = (2:ℝ)^(k+3) := by rw [pow_add]; norm_num; ring
      _ ≤ (2:ℝ)^(4*k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbase : (2:ℝ)^g * ((8*k:ℕ):ℝ)^7 ≤ (2:ℝ)^(g+28*k) := by
    have hpow : ((8*k:ℕ):ℝ)^7 ≤ (2:ℝ)^(28*k) := by
      calc ((8*k:ℕ):ℝ)^7 ≤ ((2:ℝ)^(4*k))^7 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h8) 7
        _ = (2:ℝ)^(28*k) := by rw [← pow_mul]; congr 1; omega
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hM : (((2:ℝ)^g * ((8*k:ℕ):ℝ)^7)^(8*k)) ≤
      (2:ℝ)^((g+28*k)*(8*k)) := by
    calc _ ≤ ((2:ℝ)^(g+28*k))^(8*k) := pow_le_pow_left₀ (by positivity) hbase _
      _ = (2:ℝ)^((g+28*k)*(8*k)) := by rw [← pow_mul]
  have houter : 2*(k:ℝ)+2 ≤ (2:ℝ)^(2*k) := by
    have hs := succ_le_two_pow_off hk
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ (2:ℝ) by norm_num)
    calc 2*(k:ℝ)+2 = 2*((k:ℝ)+1) := by ring
      _ ≤ 2*(2:ℝ)^k := h
      _ = (2:ℝ)^(k+1) := by rw [pow_add]; norm_num; ring
      _ ≤ (2:ℝ)^(2*k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkm : (1:ℝ) ≤ (k:ℝ)*(((2:ℝ)^g*((8*k:ℕ):ℝ)^7)^(8*k)) := by
    have hkreal : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hpow1 : (1:ℝ) ≤ (2:ℝ)^g := one_le_pow₀ (by norm_num)
    have h8k : (1:ℝ) ≤ ((8*k:ℕ):ℝ) := by
      norm_cast
      omega
    have hpow2 : (1:ℝ) ≤ ((8*k:ℕ):ℝ)^7 := one_le_pow₀ h8k
    have hbase1 : (1:ℝ) ≤ (2:ℝ)^g*((8*k:ℕ):ℝ)^7 := by
      exact one_le_mul_of_one_le_of_one_le hpow1 hpow2
    have hmreal : (1:ℝ) ≤ ((2:ℝ)^g*((8*k:ℕ):ℝ)^7)^(8*k) := one_le_pow₀ hbase1
    calc (1:ℝ) ≤ k*1 := by simpa only [mul_one] using hkreal
      _ ≤ k * (((2:ℝ)^g*((8*k:ℕ):ℝ)^7)^(8*k)) :=
        mul_le_mul_of_nonneg_left hmreal (by positivity)
  have hk2 : 2*(k:ℝ) ≤ (2:ℝ)^(k+1) := by
    calc 2*(k:ℝ) ≤ 2*(2:ℝ)^k := mul_le_mul_of_nonneg_left hkpow (by norm_num)
      _ = (2:ℝ)^(k+1) := by rw [pow_succ]; ring
  have hinner' : 1+(k:ℝ)*(((2:ℝ)^g*((8*k:ℕ):ℝ)^7)^(8*k)) ≤
      (2:ℝ)^(2*k) * (2:ℝ)^((g+28*k)*(8*k)) := by
    calc 1+(k:ℝ)*(((2:ℝ)^g*((8*k:ℕ):ℝ)^7)^(8*k))
        ≤ 2*(k:ℝ)*(((2:ℝ)^g*((8*k:ℕ):ℝ)^7)^(8*k)) := by linarith
      _ ≤ (2:ℝ)^(k+1)*(((2:ℝ)^g*((8*k:ℕ):ℝ)^7)^(8*k)) := by
        exact mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ ≤ (2:ℝ)^(2*k)*(2:ℝ)^((g+28*k)*(8*k)) := by
        have hp : (2:ℝ)^(k+1) ≤ (2:ℝ)^(2*k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul hp hM (by positivity) (by positivity)
  have hprod := mul_le_mul houter hinner' (by positivity) (by positivity)
  have hexpR : 2*(k:ℝ) + 2*(k:ℝ) + ((g:ℝ)+28*(k:ℝ))*(8*(k:ℝ)) ≤
      (250+10*(g:ℝ))*(k:ℝ)^2 := by
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hkk : (k:ℝ) ≤ k^2 := by
      have ht := mul_nonneg (show (0:ℝ) ≤ k by positivity) (show (0:ℝ) ≤ k-1 by linarith)
      nlinarith
    have hgk : (g:ℝ)*(k:ℝ) ≤ (g:ℝ)*k^2 :=
      mul_le_mul_of_nonneg_left hkk (Nat.cast_nonneg g)
    have hk4 : 4*(k:ℝ) ≤ 4*k^2 := by nlinarith
    have hgk8 : 8*(g:ℝ)*(k:ℝ) ≤ 8*(g:ℝ)*k^2 := by nlinarith
    have hcoef : (228+8*(g:ℝ))*k^2 ≤ (250+10*(g:ℝ))*k^2 := by
      have hc : 228+8*(g:ℝ) ≤ 250+10*(g:ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right hc (sq_nonneg (k:ℝ))
    calc 2*(k:ℝ)+2*k+(g+28*k)*(8*k) = 4*(k:ℝ)+8*(g:ℝ)*(k:ℝ)+224*(k:ℝ)^2 := by
          ring
      _ ≤ 4*(k:ℝ)^2+8*(g:ℝ)*(k:ℝ)^2+224*(k:ℝ)^2 := by
          nlinarith [hkk, hgk]
      _ = (228+8*(g:ℝ))*(k:ℝ)^2 := by ring
      _ ≤ (250+10*(g:ℝ))*k^2 := hcoef
  have hexp : 2*k + 2*k + (g+28*k)*(8*k) ≤ (250+10*g)*k^2 := by
    exact_mod_cast hexpR
  calc _ ≤ (2:ℝ)^(2*k) * ((2:ℝ)^(2*k)*(2:ℝ)^((g+28*k)*(8*k))) := hprod
    _ = (2:ℝ)^(2*k+2*k+(g+28*k)*(8*k)) := by ring
    _ ≤ (2:ℝ)^((250+10*g)*k^2) := pow_le_pow_right₀ (by norm_num) hexp

section Avg
variable {D : Trial} {j : ℕ} (x : JointTimes j)

private lemma avg_mono {G G' : JointTest j D.N} (h : ∀ w, G w ≤ G' w) (ω : Path.Point D) :
    jointSideAverage D x G ω ≤ jointSideAverage D x G' ω := by
  let S := SKSharp.Heat.Placement.comb (jointPast x.1)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hmk : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  have hprob : IsProbabilityMeasure ((S.trialSideKernel D) ω) :=
    IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel D) ω
  exact integral_mono Integrable.of_finite Integrable.of_finite (fun y => h _)

private lemma avg_abs (G : JointTest j D.N) (ω : Path.Point D) :
    |jointSideAverage D x G ω| ≤ jointSideAverage D x (fun w => |G w|) ω :=
  abs_integral_le_integral_abs

private lemma avg_sq (G : JointTest j D.N) (ω : Path.Point D) :
    (jointSideAverage D x G ω)^2 ≤ jointSideAverage D x (fun w => (G w)^2) ω := by
  let S := SKSharp.Heat.Placement.comb (jointPast x.1)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hmk : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  have hprob : IsProbabilityMeasure ((S.trialSideKernel D) ω) :=
    IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel D) ω
  exact Moving.square_average Integrable.of_finite Integrable.of_finite
    (Filter.Eventually.of_forall fun _ => le_rfl)

private lemma avg_const_mul (c : ℝ) (G : JointTest j D.N) (ω : Path.Point D) :
    jointSideAverage D x (fun w => c * G w) ω = c * jointSideAverage D x G ω :=
  integral_const_mul _ _

private lemma avg_nonneg {G : JointTest j D.N} (h : ∀ w, 0 ≤ G w) (ω : Path.Point D) :
    0 ≤ jointSideAverage D x G ω :=
  integral_nonneg fun _ => h _

private lemma avg_measurable (G : JointTest j D.N) :
    Measurable (jointSideAverage D x G) := by
  let S := SKSharp.Heat.Placement.comb (jointPast x.1)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hm : Measurable (fun ω => ∫ z, G (fun o => readSideName D S z (.inl o))
      ∂S.trialSideKernel D ω) :=
    (StronglyMeasurable.integral_kernel (κ := S.trialSideKernel D)
      (measurable_of_finite _).stronglyMeasurable).measurable
  exact hm.comp (Path.measurable_sample D)

private lemma avg_bound (G : JointTest j D.N) :
    ∃ M : ℝ, ∀ ω, |jointSideAverage D x G ω| ≤ M := by
  let S := SKSharp.Heat.Placement.comb (jointPast x.1)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hmk : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  obtain ⟨M, hM⟩ := (Set.finite_range
    (fun y : SideOutcome D.N S => |G (fun o => readSideName D S y (.inl o))|)).bddAbove
  refine ⟨M, fun ω => ?_⟩
  have hprob : IsProbabilityMeasure ((S.trialSideKernel D) ω) :=
    IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel D) ω
  refine (avg_abs x G ω).trans ?_
  change (∫ y, |G (fun o => readSideName D S y (.inl o))| ∂S.trialSideKernel D ω) ≤ M
  refine (integral_mono Integrable.of_finite (integrable_const M)
    (fun y => hM ⟨y, rfl⟩)).trans ?_
  simp

private lemma avg_memLp (G : JointTest j D.N) :
    MemLp (jointSideAverage D x G) ⊤ (Path.law D) := by
  obtain ⟨M, hM⟩ := avg_bound x G
  exact MemLp.of_bound (avg_measurable x G).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hM ω))

private theorem observedPast_le_past' (q : Level) :
    observedPast D q ≤ Path.past D q := by
  have hm (a b : Level) (hab : a ≤ b) : observedPast D a ≤ observedPast D b := by
    unfold observedPast
    refine sup_le_sup_left (iSup_le fun r' => ?_) _
    exact le_iSup_of_le (ι := {r : Level // r ≤ b}) ⟨r'.1, r'.2.trans hab⟩ le_rfl
  unfold Path.past augmentedPast
  split_ifs
  · exact le_sup_left
  · exact le_iInf fun r => le_sup_of_le_left (hm q r.1 r.2.le)

private lemma comb_ordered {O : Type} (L : SKSharp.Heat.Placement.Observations O)
    (a u : Level) (h : (a :: (L.map Prod.fst ++ [u])).Pairwise (· ≤ ·)) :
    (SKSharp.Heat.Placement.comb L).ordered a ∧ (SKSharp.Heat.Placement.comb L).cut a ≤ u := by
  induction L generalizing a with
  | nil =>
    have := List.rel_of_pairwise_cons h (by simp : u ∈ ([] ++ [u] : List Level))
    exact ⟨trivial, this⟩
  | cons p L ih =>
    obtain ⟨q, c, d⟩ := p
    have haq : a ≤ q := List.rel_of_pairwise_cons h (by simp)
    have ht := ih q (List.Pairwise.of_cons h)
    exact ⟨⟨haq, ht.1⟩, ht.2⟩

private lemma avg_past (G : JointTest j D.N) (u : Level)
    (h : (List.ofFn x.1 ++ [u]).Pairwise (· < ·)) :
    StronglyMeasurable[Path.past D u] (jointSideAverage D x G) := by
  let S := SKSharp.Heat.Placement.comb (jointPast x.1)
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hmk : IsMarkovKernel (S.trialSideKernel D) := S.trialSideKernel_markov D
  have hL : (((0:Level)) :: ((jointPast x.1).map Prod.fst ++ [u])).Pairwise (· ≤ ·) := by
    have hm : (jointPast x.1).map Prod.fst = List.ofFn x.1 := by
      simp [jointPast, List.map_ofFn]; rfl
    rw [hm]
    refine List.Pairwise.cons (fun b _ => b.2.1) (h.imp le_of_lt)
  obtain ⟨hord, hcut⟩ := comb_ordered _ 0 u hL
  have hk (z : SideOutcome D.N S) :
      Measurable[Path.past D u] (fun ω : Path.Point D => (S.trialSideKernel D ω).real {z}) :=
    ((trialSideKernel_singleton_observed D u S 0 hord hcut z).mono
      (observedPast_le_past' u) le_rfl).ennreal_toReal
  have he : jointSideAverage D x G = fun ω => ∑ z : SideOutcome D.N S,
      (S.trialSideKernel D ω).real {z} • G (fun o => readSideName D S z (.inl o)) := by
    funext ω
    have hprob : IsProbabilityMeasure ((S.trialSideKernel D) ω) :=
      IsMarkovKernel.isProbabilityMeasure (κ := S.trialSideKernel D) ω
    exact integral_fintype (hf := Integrable.of_finite)
  rw [he]
  refine Measurable.stronglyMeasurable ?_
  exact Finset.measurable_sum _ fun z _ => (hk z).smul_const _

end Avg

section Fixed
variable {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)

private lemma row_length (s : History.Word) : (row s).length = s.length + 1 := by
  simp [row]

private lemma row_depth (s : History.Word) : depth (row s) = s.length := by
  simp [depth, row]

private lemma law_prob (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  have _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  unfold Path.law
  infer_instance

private lemma weight_eq (s : History.Word) (x : ℝ) (ω : Path.Point X.D) :
    X.offWeight s x ω = 1 + ∑ a, jointSideAverage X.D (X.times (row s) false x)
      (fun w => |X.charge (row s) a x w|^(offOrder s)) ω :=
  sideAverage_one_sum _ _ ω

private lemma weight_one (s : History.Word) (x : ℝ) (ω : Path.Point X.D) :
    1 ≤ X.offWeight s x ω := by
  rw [weight_eq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun a _ =>
    avg_nonneg _ (fun w => pow_nonneg (abs_nonneg _) _) ω)

private lemma weight_memLp (s : History.Word) (x : ℝ) :
    MemLp (X.offWeight s x) ⊤ (Path.law X.D) :=
  avg_memLp _ _

private lemma weight_measurable (s : History.Word) (x : ℝ) :
    Measurable (X.offWeight s x) :=
  avg_measurable _ _

private lemma weight_ae (hJS : SKSharp.JointSlotsStatement) (hCh : X.Charts)
    (s : History.Word) (hs : s.length < X.d) (x : ℝ) (hx : x ∈ X.region) (n : ℕ) :
    (fun ω => ∑ a, jointSideAverage X.D (X.times (row s) false x)
      (fun w => |X.charge (row s) a x w|^n) ω) =ᵐ[Path.law X.D]
    fun ω => ∑ a, Path.sidePair X.D (X.past (row s) x a) (X.widths (row s) a) n ω := by
  have h := ae_all_iff.mpr fun a => chargeAverage_pair X hJS hCh s hs x hx a n
  filter_upwards [h] with ω hω
  exact Finset.sum_congr rfl fun a _ => hω a

private lemma weight_adapted (hCh : X.Charts) (s : History.Word) (hs : s.length < X.d)
    (x : ℝ) (hx : x ∈ X.region) :
    StronglyMeasurable[Path.past X.D (X.offEnd s false x)]
      (fun ω => Real.sqrt (X.offWeight s x ω)) := by
  have hDom := hCh.strict (row s) (by rw [row_depth]; omega) false x hx
  have h := avg_past (D := X.D) (X.times (row s) false x)
    (fun w => 1 + ∑ a, |X.charge (row s) a x w|^(offOrder s)) (X.offEnd s false x) hDom.1
  exact (Real.continuous_sqrt.measurable.comp h.measurable).stronglyMeasurable

private lemma sum_sq_bound {ι : Type*} (t : Finset ι) (y : ι → ℝ) :
    (1 + ∑ i ∈ t, y i)^2 ≤ (2*t.card+2) * (1 + ∑ i ∈ t, (y i)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := t) (f := y)
  have h0 : 0 ≤ ∑ i ∈ t, (y i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : (0:ℝ) ≤ t.card := Nat.cast_nonneg _
  nlinarith [sq_nonneg (1 - ∑ i ∈ t, y i)]

private lemma weight_sq_point (s : History.Word) (x : ℝ) (ω : Path.Point X.D) :
    (X.offWeight s x ω)^2 ≤ (2*((s.length+1:ℕ):ℝ)+2) *
      (1 + ∑ a, jointSideAverage X.D (X.times (row s) false x)
        (fun w => |X.charge (row s) a x w|^(2*offOrder s)) ω) := by
  have h1 := avg_sq (D := X.D) (X.times (row s) false x)
    (fun w => 1 + ∑ a, |X.charge (row s) a x w|^(offOrder s)) ω
  have h2 := avg_mono (D := X.D) (X.times (row s) false x)
    (G := fun w => (1 + ∑ a, |X.charge (row s) a x w|^(offOrder s))^2)
    (G' := fun w => (2*((s.length+1:ℕ):ℝ)+2) *
      (1 + ∑ a, |X.charge (row s) a x w|^(2*offOrder s))) (fun w => by
        have h := sum_sq_bound Finset.univ (fun a => |X.charge (row s) a x w|^(offOrder s))
        have hl : (((row s).length : ℕ) : ℝ) = ((s.length+1 : ℕ) : ℝ) := by
          rw [row_length]
        rw [Finset.card_univ, Fintype.card_fin, hl] at h
        convert h using 4
        rw [← pow_mul, mul_comm]) ω
  rw [avg_const_mul, sideAverage_one_sum] at h2
  exact h1.trans h2

private lemma weight_sq_int (hJS : SKSharp.JointSlotsStatement) {g : ℕ} (hG : X.Geo g)
    (hCh : X.Charts) (s : History.Word) (hs : s.length < X.d) (x : ℝ) (hx : x ∈ X.region) :
    (∫ ω, (X.offWeight s x ω)^2 ∂Path.law X.D) ≤ (2*((s.length+1:ℕ):ℝ)+2) *
      (1 + ((s.length+1:ℕ):ℝ) *
        ((2:ℝ)^g * ((2*offOrder s : ℕ):ℝ)^7)^(2*offOrder s)) := by
  have _ := law_prob X.D
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  set K : ℝ := 2*((s.length+1:ℕ):ℝ)+2 with hK
  set B : ℝ := ((2:ℝ)^g * ((2*offOrder s : ℕ):ℝ)^7)^(2*offOrder s) with hB
  let f := fun (a : Fin (row s).length) ω => jointSideAverage X.D (X.times (row s) false x)
    (fun w => |X.charge (row s) a x w|^(2*offOrder s)) ω
  have hf (a) : Integrable (f a) (Path.law X.D) := (avg_memLp _ _).integrable le_top
  have hsum : Integrable (fun ω => ∑ a, f a ω) (Path.law X.D) :=
    integrable_finsetSum _ fun a _ => hf a
  have hR : Integrable (fun ω => K * (1 + ∑ a, f a ω)) (Path.law X.D) :=
    ((integrable_const 1).add hsum).const_mul K
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hone (a : Fin (row s).length) : (∫ ω, f a ω ∂Path.law X.D) ≤ B := by
    rw [integral_congr_ae (chargeAverage_pair X hJS hCh s hs x hx a (2*offOrder s)),
      SKSharp.Energy.sidePair_integral_eq_replicaMoment X.D hN hρ]
    have hst := (hCh.stages (row s) (by rw [row_depth]; omega)).1 a
    exact hG.localMoment (depth (row s)) (by rw [row_depth]; omega) _ _ hst x hx
      (2*offOrder s) (by unfold offOrder; omega)
  have hsumle : (∑ a, ∫ ω, f a ω ∂Path.law X.D) ≤ ((s.length+1:ℕ):ℝ) * B := by
    refine (Finset.sum_le_card_nsmul _ _ B fun a _ => hone a).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, row_length]
  calc (∫ ω, (X.offWeight s x ω)^2 ∂Path.law X.D)
      ≤ ∫ ω, K * (1 + ∑ a, f a ω) ∂Path.law X.D :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _) hR
          (Filter.Eventually.of_forall (weight_sq_point X s x))
    _ = K * (1 + ∑ a, ∫ ω, f a ω ∂Path.law X.D) := by
        rw [integral_const_mul, integral_add (integrable_const _) hsum,
          integral_finsetSum _ (fun a _ => hf a), integral_const, probReal_univ, one_smul]
    _ ≤ K * (1 + ((s.length+1:ℕ):ℝ) * B) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hsumle 1) hK0

private lemma price_nonneg (d C : ℕ) : 0 ≤ Sides.price d C := by
  unfold Sides.price; positivity

private lemma envelope_point {m : ℕ} (hM : X.Moments m) (s : History.Word) (hs : s.length < X.d)
    (x : ℝ) (hx : x ∈ X.region) (ω : Path.Point X.D) :
    |jointSideAverage X.D (X.times (row s) false x) (X.test (row s) x) ω| ≤
      Sides.price s.length m * 2^(2*(s.length+1)) * Real.sqrt (X.offWeight s x ω) := by
  set pm := Sides.price s.length m
  have henv (w : JointName (row s).length → Configuration X.D.N) :
      |X.test (row s) x w| ≤ pm * ∏ a, (1+|X.charge (row s) a x w|) := by
    have h := hM.envelope (row s) (by rw [row_depth]; omega) x hx w
    rwa [row_depth] at h
  have hpm : 0 ≤ pm := price_nonneg _ _
  set A := jointSideAverage X.D (X.times (row s) false x)
    (fun w => ∏ a, (1+|X.charge (row s) a x w|)) ω with hAdef
  have hA0 : 0 ≤ A := avg_nonneg _ (fun w => Finset.prod_nonneg fun a _ => by positivity) ω
  have hn : 2*1*(Finset.univ : Finset (Fin (row s).length)).card ≤ offOrder s := by
    rw [Finset.card_univ, Fintype.card_fin, row_length]; unfold offOrder; omega
  have hA2 : A^2 ≤ 2^(offOrder s) * X.offWeight s x ω := by
    refine (avg_sq _ _ ω).trans ((avg_mono _ (G' := fun w => 2^(offOrder s) *
      (1 + ∑ a, |X.charge (row s) a x w|^(offOrder s))) (fun w => ?_) ω).trans_eq ?_)
    · simpa only [pow_one] using Moving.prod_moment_sq (s := Finset.univ) (d := 1)
        (fun a => X.charge (row s) a x w) hn
    · exact avg_const_mul _ _ _ _
  have hW0 : 0 ≤ X.offWeight s x ω := zero_le_one.trans (weight_one X s x ω)
  have h2 : (2:ℝ)^(offOrder s) = ((2:ℝ)^(2*(s.length+1)))^2 := by
    rw [← pow_mul]; unfold offOrder; ring_nf
  have hA : A ≤ 2^(2*(s.length+1)) * Real.sqrt (X.offWeight s x ω) := by
    have h := Real.sqrt_le_sqrt hA2
    rw [Real.sqrt_sq hA0, h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
    exact h
  calc |jointSideAverage X.D (X.times (row s) false x) (X.test (row s) x) ω|
      ≤ jointSideAverage X.D (X.times (row s) false x) (fun w => |X.test (row s) x w|) ω :=
        avg_abs _ _ _
    _ ≤ jointSideAverage X.D (X.times (row s) false x)
          (fun w => pm * ∏ a, (1+|X.charge (row s) a x w|)) ω := avg_mono _ henv ω
    _ = pm * A := avg_const_mul _ _ _ _
    _ ≤ pm * (2^(2*(s.length+1)) * Real.sqrt (X.offWeight s x ω)) :=
        mul_le_mul_of_nonneg_left hA hpm
    _ = _ := by ring

private lemma sqrt_le_of_one {y : ℝ} (h : 1 ≤ y) : Real.sqrt y ≤ y := by
  have h2 : y ≤ y^2 := by nlinarith
  calc Real.sqrt y ≤ Real.sqrt (y^2) := Real.sqrt_le_sqrt h2
    _ = y := Real.sqrt_sq (by linarith)

private lemma weight_list (hJS : SKSharp.JointSlotsStatement) {g : ℕ} (hG : X.Geo g)
    (hCh : X.Charts) (s : History.Word) (hs : s.length < X.d) {Cp E : ℝ}
    (Bud : Fin (row s).length → Path.Budget)
    (hv : ∀ i, (Bud i).Valid X.D X.χ (SKSharp.LowerFork.translatedMark (X.offsets (row s) i)))
    (hh : ∀ i, 0 ≤ (Bud i).h) (hw : ∀ i, (Bud i).w = X.widths (row s) i)
    (hj : ∀ i, (Bud i).j + 1 = offOrder s)
    (hp : ∀ i, Moving.primary (Bud i) (SKSharp.BudgetScale.threshold X.n) ≤ Cp)
    (he : ∀ i, Moving.secondary (Bud i) (SKSharp.BudgetScale.threshold X.n) ≤ E) :
    Moving.Weight (Path.law X.D) X.χ (fun x ω => Real.sqrt (X.offWeight s x ω))
      (1 * (1 + (Finset.univ : Finset (Fin (row s).length)).card * Cp))
      (1 * ((Finset.univ : Finset (Fin (row s).length)).card * E)) := by
  have _ := hG.finite
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  have hregion_meas : MeasurableSet X.region :=
    SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregion_meas
  have hu : 0 < SKSharp.BudgetScale.threshold X.n := by
    unfold SKSharp.BudgetScale.threshold
    exact Real.rpow_pos_of_pos (SKSharp.radius_pos (by have := X.hn; omega)) _
  refine Moving.list_weight (s := Finset.univ) (a := Bud)
    (r := fun i z => SKSharp.LowerFork.translatedMark (X.offsets (row s) i) z)
    (W := fun i z => Path.sidePair X.D (SKSharp.LowerFork.translatedMark (X.offsets (row s) i) z)
      (Bud i).w ((Bud i).j+1)) (p := 0) hG.mass_le zero_le_one hu
    (fun i _ => hv i) (fun i _ => hp i) (fun i _ => he i)
    (fun i _ => Filter.Eventually.of_forall fun z => Moving.Readout.both hN hρ (hh i)) ?_
  filter_upwards [hae] with z hz
  refine ⟨?_, Filter.Eventually.of_forall fun ω => Real.sqrt_nonneg _, ?_⟩
  · refine (weight_memLp X s z).mono
      (Real.continuous_sqrt.measurable.comp (weight_measurable X s z)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := weight_one X s z ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by linarith)]
    exact sqrt_le_of_one h1
  · filter_upwards [weight_ae X hJS hCh s hs z hz (offOrder s)] with ω hω
    rw [Real.sq_sqrt (zero_le_one.trans (weight_one X s z ω)), weight_eq, one_mul, hω]
    refine le_of_eq (congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => ?_))
    rw [hw i, hj i]
    rfl

end Fixed

private lemma weight_enlarge {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {μ : Measure Ω} {χ : Measure T} {H : T → Ω → ℝ} {C E C' E' : ℝ}
    (h : Moving.Weight μ χ H C E) (hc : C ≤ C') (he : E ≤ E') : Moving.Weight μ χ H C' E' := by
  refine ⟨h.main.trans hc, h.error.trans he, h.bounded, fun hz => (h.fixed hz).enlarge ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right hc hz.nonneg)
    (mul_le_mul_of_nonneg_right he hz.pos.le)

private lemma succ_le_two_pow_sq (N : ℕ) : ((N+1 : ℕ) : ℝ) ≤ (2:ℝ)^((N+1)^2) := by
  have h1 : N+1 < 2^(N+1) := Nat.lt_two_pow_self
  have h2 : 2^(N+1) ≤ 2^((N+1)^2) := Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow (by norm_num) _)
  exact_mod_cast (h1.trans_le h2).le

private lemma ar_env {N m C : ℕ} (hC : m + 2 ≤ C) :
    Sides.price N m * 2^(2*(N+1)) ≤ Sides.price N C := by
  unfold Sides.price
  rw [← pow_add]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have hE : N+1 ≤ (N+1)^2 := Nat.le_self_pow (by norm_num) _
  have := Nat.mul_le_mul_right ((N+1)^2) hC
  nlinarith

private lemma ar_main {N Pn C : ℕ} (hC : Pn + 2 ≤ C) :
    1 * (1 + ((N+1 : ℕ) : ℝ) * (2:ℝ)^(Pn*(N+1)^2)) ≤ Sides.price N C := by
  unfold Sides.price
  have hk := succ_le_two_pow_sq N
  have h1 : (1:ℝ) ≤ 2^((N+1)^2) := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ 2^(Pn*(N+1)^2) := one_le_pow₀ (by norm_num)
  have hE : 1 ≤ (N+1)^2 := Nat.one_le_pow _ _ (by omega)
  have h3 : (2:ℝ) * 2^((N+1)^2) * 2^(Pn*(N+1)^2) ≤ 2^(C*(N+1)^2) := by
    rw [← pow_succ', ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have := Nat.mul_le_mul_right ((N+1)^2) hC
    nlinarith
  nlinarith

private lemma ar_err {N C : ℕ} (hC : 1 ≤ C) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) :
    1 * (((N+1 : ℕ) : ℝ) * r^((3:ℝ)*((N:ℝ)+1))) ≤ Sides.price N C * r^3 := by
  have hr : r^((3:ℝ)*((N:ℝ)+1)) ≤ r^3 := by
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    calc r^((3:ℝ)*((N:ℝ)+1)) ≤ r^(3:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)
      _ = r^3 := by rw [← Real.rpow_natCast]; norm_num
  have hk : ((N+1 : ℕ) : ℝ) ≤ Sides.price N C := by
    unfold Sides.price
    refine (succ_le_two_pow_sq N).trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.le_mul_of_pos_left _ hC
  rw [one_mul]
  exact mul_le_mul hk hr (Real.rpow_nonneg h0.le _) (price_nonneg _ _)

private lemma eta_pos {P : SKSharp.Low.Parameters} : 0 < P.η := by
  unfold SKSharp.Low.Parameters.η
  exact div_pos (sub_pos.mpr P.J.width) (by norm_num)

private lemma eta_buf {P : SKSharp.Low.Parameters} : 2 * P.η ≤ P.J.c - P.J.a := by
  unfold SKSharp.Low.Parameters.η
  have := P.J.width
  linarith

private lemma list_along (hJS : SKSharp.JointSlotsStatement) (P : SKSharp.Low.Parameters)
    (g m : ℕ) : ∃ C₂ : ℕ, Along P fun X => X.Geo g → X.Charts → X.Moments m →
      ∀ C, C₂ ≤ C → ∀ s : History.Word, s.length < X.d →
      let c := Sides.price s.length C
      let H := fun x ω => Real.sqrt (X.offWeight s x ω)
      Moving.Weight (Path.law X.D) X.χ H c (c*X.r^3) ∧
      ∀ x ∈ X.region, MemLp (X.offWeight s x) ⊤ (Path.law X.D) ∧
        (∫ ω, (X.offWeight s x ω)^2 ∂Path.law X.D) ≤ c ∧
        StronglyMeasurable[Path.past X.D (X.offEnd s false x)] (H x) ∧
        ∀ᵐ ω ∂Path.law X.D,
          |jointSideAverage X.D (X.times (row s) false x) (X.test (row s) x) ω| ≤ c * H x ω := by
  obtain ⟨Pn, H₀, -, hT⟩ := SKSharp.LowerFork.retained_translated_budget (A := 3) P.hβ P.J
    (eta_pos (P := P)) (eta_buf (P := P)) 4
  refine ⟨Pn + m + 250 + 10*g + 2, ?_⟩
  refine Filter.Eventually.of_forall fun b => ?_
  filter_upwards [hT] with n h1
  intro X _ hXn hG hCh hM C hC s hs
  subst hXn
  have _ := hG.finite
  obtain ⟨B0, M0, hD0⟩ := hG.design
  have hr0 : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  have hr1 : X.r ≤ 1 := SKSharp.radius_le (by have := X.hn; omega)
  have hregion_meas : MeasurableSet X.region :=
    SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region := ae_restrict_mem hregion_meas
  have hχle : X.χ ≤ volume := Measure.restrict_le_self
  have hd : depth (row s) ≤ X.d := by rw [row_depth]; omega
  have hord : offOrder s - 1 + 1 = offOrder s := by unfold offOrder; omega
  obtain ⟨-, hG0, hGw⟩ := h1 (offOrder s - 1) (depth (row s))
    (by rw [hord, row_depth]; unfold offOrder; omega)
    ⟨2*(s.length+1), by rw [hord]; unfold offOrder; omega⟩
    (fun i hi => X.least i (lt_of_lt_of_le hi hd)) X.b X.hb hD0 X.formula X.hN X.hρ X.hs
    (χ := X.χ) hχle hae
  have hstage := (hCh.stages (row s) hd).1
  have hslot : ∀ i : Fin (row s).length, ∃ a : Path.Budget,
      a.Valid X.D X.χ (SKSharp.LowerFork.translatedMark (X.offsets (row s) i)) ∧
      a.h = Real.sqrt X.r ∧ a.w = X.widths (row s) i ∧ a.j = offOrder s - 1 ∧
      Moving.primary a (SKSharp.BudgetScale.threshold X.n) ≤
        (2:ℝ)^(Pn*(depth (row s)+1)^2) ∧
      Moving.secondary a (SKSharp.BudgetScale.threshold X.n) ≤
        (SKSharp.radius X.n)^((3:ℝ)*((depth (row s) : ℝ)+1)) := by
    intro i
    rcases hstage i with ⟨h0u, h0w⟩ | ⟨k, hk, hu, hw⟩
    · obtain ⟨a, ha1, ha2, ha3, ha4, -, ha6, ha7⟩ := hG0
      refine ⟨a, ?_, ha2, ?_, ha4, ha6, ha7⟩
      · rw [h0u]; exact ha1
      · rw [h0w]; exact ha3
    · obtain ⟨a, ha1, ha2, ha3, ha4, -, ha6, ha7⟩ := hGw k hk (X.offsets (row s) i) hu
      exact ⟨a, ha1, ha2, by rw [hw]; exact ha3, ha4, ha6, ha7⟩
  choose Bud hBud using hslot
  have hW := weight_list X hJS hG hCh s hs Bud (fun i => (hBud i).1)
    (fun i => by rw [(hBud i).2.1]; exact Real.sqrt_nonneg _) (fun i => (hBud i).2.2.1)
    (fun i => by rw [(hBud i).2.2.2.1, hord]) (fun i => (hBud i).2.2.2.2.1)
    (fun i => (hBud i).2.2.2.2.2)
  have hcard : ((Finset.univ : Finset (Fin (row s).length)).card : ℝ) =
      ((s.length+1 : ℕ) : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin, row_length]
  rw [hcard, row_depth] at hW
  refine ⟨weight_enlarge hW (ar_main (by omega)) (ar_err (by omega) hr0 hr1),
    fun x hx => ⟨weight_memLp X s x, ?_, weight_adapted X hCh s hs x hx,
      Filter.Eventually.of_forall fun ω => ?_⟩⟩
  · have h8 : 2*offOrder s = 8*(s.length+1) := by unfold offOrder; ring
    have hi := weight_sq_int X hJS hG hCh s hs x hx
    rw [h8] at hi
    refine (hi.trans (?_ : _ ≤ (2:ℝ)^((250+10*g)*(s.length+1)^2))).trans ?_
    · have := off_moment_growth g (s.length+1) (by omega)
      push_cast at this ⊢
      exact this
    · unfold Sides.price
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  · refine (envelope_point X hM s hs x hx ω).trans ?_
    exact mul_le_mul_of_nonneg_right (ar_env (by omega)) (Real.sqrt_nonneg _)

public theorem OffWeights : SKSharp.Low.OffWeightsStatement := by
  intro hSh P g m
  obtain ⟨C₁, h₁⟩ := three_along P g
  obtain ⟨C₂, h₂⟩ := list_along hSh.errors.2.2.1 P g m
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with b hb1 hb2
  filter_upwards [hb1, hb2] with n hn1 hn2
  intro X hXb hXn hG hCh hM
  obtain ⟨a1, a2, a3⟩ := hn1 X hXb hXn hG hCh
  have hr3 : 0 ≤ X.r^3 := pow_nonneg (SKSharp.radius_pos (by have := X.hn; omega)).le 3
  have hp : (2:ℝ)^C₁ * X.r^3 ≤ 2^(C₁+C₂) * X.r^3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr3
  exact ⟨a1.trans hp, a2.trans hp, a3.trans hp,
    fun s hs => hn2 X hXb hXn hG hCh hM (C₁+C₂) (by omega) s hs⟩

end SKSharp.Lower.Proofs
