module
public import SX.Long.Statements.ExteriorTwig

namespace SKSharp.Long.Proofs

open MeasureTheory Set

private theorem q27_capPoint (H P E s : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P) (hE : 0 ≤ E) (hs : 0 ≤ s) :
    0 ≤ 2*H*((8*s+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*s+2*E)) ∧
    2*H*((8*s+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*s+2*E)) ≤
      2*H*(2*P+40000)*E + 16*H*P*s + 120000*H*Real.sqrt E*Real.sqrt s := by
  have ha : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hb : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  have ha2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have hb2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE
  have hcle : Real.sqrt (8*s+2*E) ≤ 3*Real.sqrt s + 2*Real.sqrt E := by
    calc Real.sqrt (8*s+2*E) ≤ Real.sqrt ((3*Real.sqrt s + 2*Real.sqrt E)^2) :=
          Real.sqrt_le_sqrt (by nlinarith [mul_nonneg ha hb, sq_nonneg (Real.sqrt s), sq_nonneg (Real.sqrt E)])
      _ = 3*Real.sqrt s + 2*Real.sqrt E := Real.sqrt_sq (by positivity)
  have hX : 0 ≤ (8*s+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*s+2*E) := by
    have h1 : 0 ≤ (8*s+2*E)*P := mul_nonneg (by linarith) hP
    have h2 : 0 ≤ 20000*Real.sqrt E*Real.sqrt (8*s+2*E) := by positivity
    linarith
  refine ⟨mul_nonneg (by linarith) hX, ?_⟩
  have h1 : 20000*Real.sqrt E*Real.sqrt (8*s+2*E) ≤ 20000*Real.sqrt E*(3*Real.sqrt s + 2*Real.sqrt E) :=
    mul_le_mul_of_nonneg_left hcle (by positivity)
  have h2 : 2*H*((8*s+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*s+2*E)) ≤
      2*H*((8*s+2*E)*P + 20000*Real.sqrt E*(3*Real.sqrt s + 2*Real.sqrt E)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : 2*H*((8*s+2*E)*P + 20000*Real.sqrt E*(3*Real.sqrt s + 2*Real.sqrt E)) =
      2*H*(2*P+40000)*E + 16*H*P*s + 120000*H*Real.sqrt E*Real.sqrt s := by
    linear_combination (80000*H) * hb2
  exact h2.trans h3.le

private theorem q27_le_of_sq (a b : ℝ) (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  nlinarith

set_option maxHeartbeats 400000 in

private theorem q27_budget (H M v u R Δ t E P : ℝ) (hH : 0 < H) (hHu : H ≤ u) (hM : 0 < M)
    (hv : 0 < v) (hu : 0 < u) (hΔ : 0 ≤ Δ) (_hR : 1 ≤ R) (hRt : R^2 ≤ t) (ht : (10:ℝ)^12 ≤ t)
    (hE : E = 4320*H/(M*v^2*u)) (hP : P = 2*v+80000*R^2*(v+u+Δ)) :
    2*H*(2*P+40000)*E*(2*v) + 16*H*P*(t/(M*v)) + 120000*H*Real.sqrt E*(t/Real.sqrt M)
      ≤ t^4*(H/(M*v)*(v+Δ+u+Real.sqrt (H/u))) := by
  have ht1 : (1:ℝ) ≤ t := le_trans (by norm_num) ht
  have ht0 : 0 ≤ t := by linarith
  have hvu : 0 ≤ v+u+Δ := by linarith
  have hMne : M ≠ 0 := hM.ne'
  have hvne : v ≠ 0 := hv.ne'
  have hune : u ≠ 0 := hu.ne'
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact div_nonneg (mul_nonneg (by norm_num) hH.le) (mul_nonneg (mul_nonneg hM.le (sq_nonneg v)) hu.le)
  have hP0 : 0 ≤ P := by
    rw [hP]; linarith [mul_nonneg (sq_nonneg R) hvu]
  have hH0u : 0 ≤ H/u := div_nonneg hH.le hu.le
  have hHu1 : H/u ≤ 1 := (div_le_one hu).mpr hHu
  have hx0 : 0 < H/(M*v) := div_pos hH (mul_pos hM hv)
  have hp0 : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hpne : Real.sqrt M ≠ 0 := hp0.ne'
  have hp2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have he0 : 0 ≤ Real.sqrt E := Real.sqrt_nonneg E
  have he2 : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE0
  have hw0 : 0 ≤ Real.sqrt (H/u) := Real.sqrt_nonneg _
  have hw2 : Real.sqrt (H/u) ^ 2 = H/u := Real.sq_sqrt hH0u
  have hw1 : Real.sqrt (H/u) ≤ 1 := by
    have h := Real.sqrt_le_sqrt hHu1
    rw [Real.sqrt_one] at h
    exact h
  set x := H/(M*v) with hx
  set w := Real.sqrt (H/u) with hw
  set p := Real.sqrt M with hp
  set e := Real.sqrt E with he
  set S := v+Δ+u+w with hS
  have hS0 : 0 ≤ S := by linarith
  have hvS : v+u+Δ ≤ S := by linarith
  have hw1' : w^2 ≤ 1 := by rw [hw2]; exact hHu1
  have hwS : w ≤ S := by linarith
  have hw2S : w^2 ≤ S := by linarith [mul_nonneg hw0 (sub_nonneg.mpr hw1)]
  have h3S : S ≤ t*S := by
    have := mul_le_mul_of_nonneg_right ht1 hS0
    linarith
  have h4v : v ≤ t*S := by linarith
  have hPb : P ≤ 80002*t*S := by
    have h1 : R^2*(v+u+Δ) ≤ t*(v+u+Δ) := mul_le_mul_of_nonneg_right hRt hvu
    have h2 : t*(v+u+Δ) ≤ t*S := mul_le_mul_of_nonneg_left hvS ht0
    rw [hP]
    linarith [h1, h2, h3S, h4v]
  have hPw : (2*P+40000)*(H/u) ≤ 200004*t*S := by
    rw [← hw2]
    have k1 : P*w^2 ≤ P := mul_le_of_le_one_right hP0 hw1'
    have k2 : w^2 ≤ t*S := by linarith
    linarith [k1, k2, hPb]
  have hB : 16*H*P*(t/(M*v)) = 16*t*x*P := by rw [hx]; ring
  have hA : 2*H*(2*P+40000)*E*(2*v) = 17280*x*((2*P+40000)*(H/u)) := by
    rw [hE, hx]; field_simp; ring
  have key2 : (H*e)^2 = 4320*(x*w)^2*M := by
    rw [mul_pow, he2, hE, mul_pow, hw2, hx]
    field_simp
  have hsq : (66*x*w*p)^2 = 4356*(x*w)^2*M := by
    rw [← hp2]; ring
  have hle : (H*e)^2 ≤ (66*x*w*p)^2 := by
    rw [key2, hsq]; linarith [mul_nonneg (sq_nonneg (x*w)) hM.le]
  have hR0 : 0 ≤ 66*x*w*p :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx0.le) hw0) hp0.le
  have hHe : H*e ≤ 66*x*w*p :=
    q27_le_of_sq _ _ hR0 hle
  have hC1 : H*e*(t/p) ≤ 66*(x*w*t) := by
    calc H*e*(t/p) ≤ 66*x*w*p*(t/p) := mul_le_mul_of_nonneg_right hHe (div_nonneg ht0 hp0.le)
      _ = 66*(x*w*t) := by
        rw [show 66*x*w*p*(t/p) = 66*(x*w*t)*(p/p) by ring, div_self hpne, mul_one]
  have hC : 120000*H*e*(t/p) ≤ 7920000*(t*x*S) := by
    have : t*x*w ≤ t*x*S := mul_le_mul_of_nonneg_left hwS (mul_nonneg ht0 hx0.le)
    linarith [hC1, this]
  have hA' : 17280*x*((2*P+40000)*(H/u)) ≤ 17280*x*(200004*t*S) :=
    mul_le_mul_of_nonneg_left hPw (by linarith)
  have hB' : 16*t*x*P ≤ 16*t*x*(80002*t*S) :=
    mul_le_mul_of_nonneg_left hPb (mul_nonneg (mul_nonneg (by norm_num) ht0) hx0.le)
  have ht2 : (10:ℝ)^24 ≤ t^2 := by
    have h := mul_le_mul ht ht (by positivity) ht0
    linarith
  have ht3 : t ≤ t^2 := by
    have := mul_le_mul_of_nonneg_left ht1 ht0
    linarith
  have ht4 : (10:ℝ)^24 * t^2 ≤ t^2 * t^2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
  have hk : 3456069120*t + 1280032*t^2 + 7920000*t ≤ t^4 := by
    linarith [ht3, ht4, sq_nonneg t]
  have hY : (3456069120*t + 1280032*t^2 + 7920000*t)*(x*S) ≤ t^4*(x*S) :=
    mul_le_mul_of_nonneg_right hk (mul_nonneg hx0.le hS0)
  linarith [hA, hB, hA', hB', hC, hY]

set_option maxHeartbeats 400000 in

private theorem q27_caseOne {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (T : α → ℝ) (H M v u R Δ t E P : ℝ) (hH : 0 < H) (hHu : H ≤ u) (hM : 0 < M)
    (hv : 0 < v) (hu : 0 < u) (hΔ : 0 ≤ Δ) (hR : 1 ≤ R) (hRt : R^2 ≤ t) (ht : (10:ℝ)^12 ≤ t)
    (hE : E = 4320*H/(M*v^2*u)) (hP : P = 2*v+80000*R^2*(v+u+Δ))
    (hT0 : ∀ z, 0 ≤ T z) (hTi : Integrable T μ) (hsi : Integrable (fun z => Real.sqrt (T z)) μ)
    (hTint : ∫ z, T z ∂μ ≤ t/(M*v)) (hsint : ∫ z, Real.sqrt (T z) ∂μ ≤ t/Real.sqrt M)
    (hmass : μ.real univ ≤ 2*v) :
    Integrable (fun z => 2*H*((8*T z+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*T z+2*E))) μ ∧
    ∫ z, 2*H*((8*T z+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*T z+2*E)) ∂μ ≤
      t^4*(H/(M*v)*(v+Δ+u+Real.sqrt (H/u))) := by
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact div_nonneg (mul_nonneg (by norm_num) hH.le) (mul_nonneg (mul_nonneg hM.le (sq_nonneg v)) hu.le)
  have hP0 : 0 ≤ P := by
    have hvu : 0 ≤ v+u+Δ := by linarith
    rw [hP]; linarith [mul_nonneg (sq_nonneg R) hvu]
  have hpt : ∀ z, 0 ≤ 2*H*((8*T z+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*T z+2*E)) ∧
      2*H*((8*T z+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*T z+2*E)) ≤
        2*H*(2*P+40000)*E + 16*H*P*T z + 120000*H*Real.sqrt E*Real.sqrt (T z) :=
    fun z => q27_capPoint H P E (T z) hH.le hP0 hE0 (hT0 z)
  have hcont : Continuous (fun s : ℝ => 2*H*((8*s+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*s+2*E))) := by
    fun_prop
  have i0 : Integrable (fun _ : α => 2*H*(2*P+40000)*E) μ := integrable_const _
  have i1 : Integrable (fun z => 16*H*P*T z) μ := hTi.const_mul _
  have i2 : Integrable (fun z => 120000*H*Real.sqrt E*Real.sqrt (T z)) μ := hsi.const_mul _
  have i01 : Integrable (fun z => 2*H*(2*P+40000)*E + 16*H*P*T z) μ := i0.add i1
  have hG : Integrable (fun z => 2*H*(2*P+40000)*E + 16*H*P*T z + 120000*H*Real.sqrt E*Real.sqrt (T z)) μ :=
    i01.add i2
  have hF : Integrable (fun z => 2*H*((8*T z+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*T z+2*E))) μ :=
    Integrable.mono' hG (hcont.comp_aestronglyMeasurable hTi.aestronglyMeasurable)
      (ae_of_all _ fun z => (Real.norm_of_nonneg (hpt z).1).le.trans (hpt z).2)
  refine ⟨hF, ?_⟩
  have hint1 : ∫ z, 2*H*((8*T z+2*E)*P + 20000*Real.sqrt E*Real.sqrt (8*T z+2*E)) ∂μ ≤
      ∫ z, (2*H*(2*P+40000)*E + 16*H*P*T z + 120000*H*Real.sqrt E*Real.sqrt (T z)) ∂μ :=
    integral_mono hF hG (fun z => (hpt z).2)
  have hG_eq : ∫ z, (2*H*(2*P+40000)*E + 16*H*P*T z + 120000*H*Real.sqrt E*Real.sqrt (T z)) ∂μ
      = 2*H*(2*P+40000)*E * μ.real univ + 16*H*P * (∫ z, T z ∂μ)
        + 120000*H*Real.sqrt E * (∫ z, Real.sqrt (T z) ∂μ) := by
    rw [integral_add i01 i2, integral_add i0 i1, integral_const, integral_const_mul,
      integral_const_mul, smul_eq_mul]
    ring
  have hb := q27_budget H M v u R Δ t E P hH hHu hM hv hu hΔ hR hRt ht hE hP
  have c0 : 0 ≤ 2*H*(2*P+40000)*E :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hE0
  have c1 : 0 ≤ 16*H*P := mul_nonneg (by linarith) hP0
  have c2 : 0 ≤ 120000*H*Real.sqrt E := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have m1 := mul_le_mul_of_nonneg_left hmass c0
  have m2 := mul_le_mul_of_nonneg_left hTint c1
  have m3 := mul_le_mul_of_nonneg_left hsint c2
  linarith [hint1, hG_eq, m1, m2, m3, hb]

private theorem q27_caseTwo {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (T : α → ℝ) (H M v u R Δ t : ℝ) (hH : 0 < H) (hM : 0 < M) (hv : 0 < v) (hu : 0 < u)
    (hΔ : 0 ≤ Δ) (hR : 1 ≤ R) (hRt : R^2 ≤ t) (ht : (10:ℝ)^12 ≤ t)
    (hc : 1/(8*R) < v) (hTi : Integrable T μ) (hTint : ∫ z, T z ∂μ ≤ t/(M*v)) :
    Integrable (fun z => 64*H*T z) μ ∧
    ∫ z, 64*H*T z ∂μ ≤ t^4*(H/(M*v)*(v+Δ+u+Real.sqrt (H/u))) := by
  have ht1 : (1:ℝ) ≤ t := le_trans (by norm_num) ht
  have ht0 : 0 ≤ t := by linarith
  have hR8 : 0 < 8*R := by linarith
  have h8 : 1 < v*(8*R) := (div_lt_iff₀ hR8).mp hc
  have hRR : 1*R ≤ R*R := mul_le_mul_of_nonneg_right hR (by linarith)
  have hRt' : R ≤ t := by linarith
  have htv : 1 < 8*t*v := by
    have := mul_le_mul_of_nonneg_left hRt' hv.le
    linarith
  have ht2 : (10:ℝ)^24 ≤ t^2 := by
    have h := mul_le_mul ht ht (by positivity) ht0
    linarith
  have hA : t^2 ≤ t^2*(8*t*v) := le_mul_of_one_le_right (sq_nonneg t) htv.le
  have hkey : 64 ≤ t^3*v := by linarith
  have hx0 : 0 < H/(M*v) := div_pos hH (mul_pos hM hv)
  have hS : v ≤ v+Δ+u+Real.sqrt (H/u) := by
    have := Real.sqrt_nonneg (H/u); linarith
  have hxS : H/(M*v)*v ≤ H/(M*v)*(v+Δ+u+Real.sqrt (H/u)) := mul_le_mul_of_nonneg_left hS hx0.le
  have ht4 : (0:ℝ) ≤ t^4 := by positivity
  have e2 : 64*t ≤ t^4*v := by
    have := mul_le_mul_of_nonneg_left hkey ht0
    linarith
  have e3 : 64*t*(H/(M*v)) ≤ t^4*v*(H/(M*v)) := mul_le_mul_of_nonneg_right e2 hx0.le
  have e1 : 64*H*(t/(M*v)) = 64*t*(H/(M*v)) := by ring
  have hmain := mul_le_mul_of_nonneg_left hxS ht4
  have hint : 64*H*(t/(M*v)) ≤ t^4*(H/(M*v)*(v+Δ+u+Real.sqrt (H/u))) := by
    linarith [hmain, e3, e1]
  refine ⟨hTi.const_mul _, ?_⟩
  rw [integral_const_mul]
  have := mul_le_mul_of_nonneg_left hTint (by linarith : (0:ℝ) ≤ 64*H)
  linarith [this, hint]

public theorem ExteriorTwigIntegral : SKSharp.Long.Exterior.TwigIntegralStatement := by
  unfold SKSharp.Long.Exterior.TwigIntegralStatement
  intro d t dat
  obtain ⟨hM, hv, hH, hu, hΔ, hpad⟩ := dat.scale.pos
  have hRt : d.R^2 ≤ t := dat.scale.par.1
  have ht : (10:ℝ)^12 ≤ t := dat.scale.large
  have hratio : d.H ≤ SKSharp.Long.Exterior.uScale d := dat.scale.ratio
  have hR : 1 ≤ d.R := d.hR
  have hs : 0 < d.D.s := (Set.mem_Ioc.mp d.D.floorRange).1
  obtain ⟨hTi, hTint, hsi, hsint⟩ := dat.thermal.old
  have hmass : d.π.real univ ≤ 2*d.v := dat.support.mass
  have := dat.support.finite
  have hT0 : ∀ z : SKSharp.LongList, 0 ≤ SKUpper.physicalThermalSquare d.D z.2 := fun z => by
    unfold SKUpper.physicalThermalSquare
    exact integral_nonneg fun _ => sq_nonneg _
  have hcost : d.H/(d.M*d.v)*(d.v+d.Δ+SKSharp.Long.Exterior.uScale d+Real.sqrt (d.H/SKSharp.Long.Exterior.uScale d))
      ≤ SKSharp.Long.Exterior.cost d := by
    unfold SKSharp.Long.Exterior.cost
    have h1 : 0 ≤ d.H^2 * SKUpper.paddedDefect d.D := mul_nonneg (sq_nonneg _) hpad
    have h2 : 0 ≤ d.H^2/(d.M*d.D.s) := div_nonneg (sq_nonneg _) (mul_nonneg hM.le hs.le)
    have h3 : 0 ≤ d.H/d.M := div_nonneg hH.le hM.le
    linarith
  have ht4 : (0:ℝ) ≤ t^4 := by positivity
  by_cases hc : d.v ≤ 1/(8*d.R)
  · have key := q27_caseOne d.π (fun z => SKUpper.physicalThermalSquare d.D z.2) d.H d.M d.v
      (SKSharp.Long.Exterior.uScale d) d.R d.Δ t (4320*d.H/(d.M*d.v^2*SKSharp.Long.Exterior.uScale d))
      (2*d.v+80000*d.R^2*(d.v+SKSharp.Long.Exterior.uScale d+d.Δ))
      hH hratio hM hv hu hΔ hR hRt ht rfl rfl hT0 hTi hsi hTint hsint hmass
    unfold SKSharp.Long.Exterior.twigCap
    simp only [hc, ↓reduceIte]
    exact ⟨key.1, key.2.trans (mul_le_mul_of_nonneg_left hcost ht4)⟩
  · have hc' : 1/(8*d.R) < d.v := lt_of_not_ge hc
    have key := q27_caseTwo d.π (fun z => SKUpper.physicalThermalSquare d.D z.2) d.H d.M d.v
      (SKSharp.Long.Exterior.uScale d) d.R d.Δ t hH hM hv hu hΔ hR hRt ht hc' hTi hTint
    unfold SKSharp.Long.Exterior.twigCap
    simp only [hc, ↓reduceIte]
    exact ⟨key.1, key.2.trans (mul_le_mul_of_nonneg_left hcost ht4)⟩

end SKSharp.Long.Proofs
