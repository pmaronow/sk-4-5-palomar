module
public import SX.Short.Statements.OrderedDelay
public import ULongWindowLocal
public import LowerReplicaMoments
public import ShortThermalEarlyRead
public import ShortThermalTrace

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp SKSharp.Path SKSharp.BudgetScale QuantitativePaper
open SKSharp.UpperFlank SKSharp.Thermal
open scoped Classical Topology InnerProductSpace

private theorem sop_replica_second (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    replicaMoment D q 1 2 = replicaVariance D q := by
  rw [← replica_centered_second D hρ q]
  unfold replicaMoment
  congr 1
  funext z
  simp [centeredOverlap, sq_abs]

private theorem sop_long_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    2 * longitudinal D q ≤ physicalThermalSquare D q := by
  have hTherm : physicalThermalSquare D q =
      meanCovarianceSquare D q + 2 * longitudinal D q :=
    (native.thermal.1 D hN hρ).2 q
  have hCov : 0 ≤ meanCovarianceSquare D q := (Thermal.traceChain D hN hρ q).2.1
  rw [hTherm]
  linarith

private theorem sop_var_eq (D : Trial) (q : Level) :
    (∫ ω : Point D, centeredSelf D q ω ^ 2 ∂law D) = varianceIntegrand D q := by
  have hm : Measurable (fun z : Sample D => centeredSelf D q z ^ 2) :=
    ((QuantitativeFollowup.measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).sub_const (expectedSelfOverlap D q)).pow_const 2
  exact Thermal.integralCompletion (Ω := Sample D) (physicalLaw D)
    (f := fun z => centeredSelf D q z ^ 2) hm

private theorem sop_long_eq (D : Trial) (q : Level) :
    (∫ ω : Point D, longitudinalResidual D q ω ^ 2 ∂law D) = longitudinal D q := by
  rw [← longitudinal_eq_native D q]
  rfl

private theorem sop_Ymeas2 (D : Trial) (q : Level) :
    Measurable (fun ω : Point D => ((q, ω) : Level × Point D)) :=
  measurable_prodMk_left

private theorem sop_Ymeas (D : Trial) (q : Level) : Measurable (Y D q) := by
  simpa only [Function.comp_def, Function.uncurry] using (Path.Y_meas D).comp (sop_Ymeas2 D q)

private theorem sop_Y_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    (∫ ω, |Y D q ω|^2 ∂law D) ≤
      2 * varianceIntegrand D q + 8 * longitudinal D q := by
  let X : Point D → ℝ := fun ω => centeredSelf D q ω
  let L : Point D → ℝ := fun ω => longitudinalResidual D q ω
  have hYmeas : Measurable (Y D q) := sop_Ymeas D q
  have hYmem : MemLp (Y D q) 2 (law D) :=
    MemLp.of_bound hYmeas.aestronglyMeasurable 4
      (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using Path.Y_bound D q ω)
  have hXmem : MemLp X 2 (law D) := centeredSelf_memLp D q 2
  have hLmem : MemLp L 2 (law D) := directionMemLp hN hρ q q 2
  have hXint : Integrable (fun ω => X ω ^ 2) (law D) := hXmem.integrable_sq
  have hLint : Integrable (fun ω => L ω ^ 2) (law D) := hLmem.integrable_sq
  have hYint : Integrable (fun ω => (Y D q ω) ^ 2) (law D) := hYmem.integrable_sq
  have hYeq (ω : Point D) : Y D q ω = X ω + 2 * L ω := by
    rw [Path.Y_eq]
    exact planted_eq_residual D q ω
  calc
    _ = ∫ ω, (Y D q ω) ^ 2 ∂law D := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by simp only [sq_abs]
    _ ≤ ∫ ω, (2 * X ω ^ 2 + 8 * L ω ^ 2) ∂law D := by
      apply integral_mono hYint (hXint.const_mul 2 |>.add (hLint.const_mul 8))
      intro ω
      simp only [Pi.add_apply]
      rw [hYeq]
      nlinarith [sq_nonneg (X ω - 2 * L ω)]
    _ = 2 * varianceIntegrand D q + 8 * longitudinal D q := by
      rw [integral_add (hXint.const_mul 2) (hLint.const_mul 8),
        integral_const_mul, integral_const_mul, sop_var_eq D q, sop_long_eq D q]

private theorem sop_planted_second (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : Level) :
    (∫ ω, |Y D q ω|^2 ∂law D) ≤ 4 * replicaMoment D q 1 2 := by
  have h1 := sop_Y_le D hN hρ q
  have h2 := sop_long_le D hN hρ q
  have hVar : 0 ≤ varianceIntegrand D q := integral_nonneg fun _ => sq_nonneg _
  rw [sop_replica_second D hρ q]
  change _ ≤ 4 * (varianceIntegrand D q + physicalThermalSquare D q)
  linarith

private theorem sop_G_bound (D : Trial) (W : ℝ) (hW : 0 < W) (q : Level) :
    0 ≤ (∫ ω, |Y D q ω / W|^2 ∂law D) ∧ (∫ ω, |Y D q ω / W|^2 ∂law D) ≤ (4/W)^2 := by
  have _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have _ : IsProbabilityMeasure (law D) := by unfold Path.law; infer_instance
  refine ⟨integral_nonneg fun _ => by positivity, ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := law D)
    (f := fun ω => |Y D q ω / W|^2) (C := (4/W)^2) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_div, abs_of_pos hW]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (Path.Y_bound D q ω) hW.le) 2)
  rw [probReal_univ, mul_one] at h
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)

private theorem sop_G_meas (D : Trial) (W : ℝ) :
    Measurable (fun q : Level => ∫ ω, |Y D q ω / W|^2 ∂law D) := by
  have _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have _ : IsProbabilityMeasure (law D) := by unfold Path.law; infer_instance
  have hj : Measurable (fun p : Level × Point D => |Function.uncurry (Y D) p / W|^2) :=
    (((Path.Y_meas D).div_const W).abs).pow_const 2
  have h := hj.stronglyMeasurable.integral_prod_right' (ν := law D)
  simpa only [Function.uncurry_apply_pair] using h.measurable

private theorem sop_G_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (W : ℝ) (hW : 0 < W)
    (q : Level) :
    (∫ ω, |Y D q ω / W|^2 ∂law D) ≤ (4/W^2) * replicaMoment D q 1 2 := by
  have h := sop_planted_second D hN hρ q
  have he : (fun ω : Point D => |Y D q ω / W|^2) = fun ω => (W^2)⁻¹ * |Y D q ω|^2 := by
    funext ω
    rw [abs_div, abs_of_pos hW, div_pow, div_eq_inv_mul]
  rw [he, integral_const_mul]
  calc
    _ ≤ (W^2)⁻¹ * (4 * replicaMoment D q 1 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem sop_orders {n : ℕ} (hn : 0 < n) :
    ((2*(2*(2*order n+2)) : ℕ) : ℝ) ≤ 123 * (ell n)^3 ∧
      (((2 + BudgetScale.cutoff n) * (order n + 1) : ℕ) : ℝ) ≤ 123 * (ell n)^3 := by
  have hℓ := ell_ge_one hn
  have hdepth : ((1:ℕ):ℝ) + 1 ≤ 2 * ((shortResponseDepth n:ℝ) + 1) := by
    have hd : 0 ≤ (shortResponseDepth n:ℝ) := by positivity
    push_cast
    linarith
  obtain ⟨-, -, h3, h4⟩ := orderEnvelope hn (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 5) hdepth (shortResponseDepth_size hn)
  have hℓ3 : 0 ≤ (ell n)^3 := by positivity
  constructor
  · have e : (2*(2*(2*order n+2)) : ℕ) = 2*((1+1)*(2*order n+2)) := by ring
    rw [e]
    linarith
  · have e : ((2 + BudgetScale.cutoff n) * (order n + 1) : ℕ) =
        (2*1 + BudgetScale.cutoff n) * (order n + 1) := by ring
    rw [e]
    linarith

private theorem sop_orders_two {n j : ℕ}
    (hj : j ∈ ({2*(2*(2*order n+2)),(2+BudgetScale.cutoff n)*(order n+1)} : Finset ℕ)) :
    2 ≤ j := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with h | h
  · omega
  · subst h
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))

private def MomAt (s : ShortScope) (n : ℕ) : Prop :=
  ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ 1/2 →
      ∀ O : Trial, AtTimeSumNode n s.β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
      let D := atProfile O μ
      let A := ρ/hardStart n
      let W := UpperFlank.width (radius n) A
      ∀ Δ : ℝ, CDFControls D s.top s.C Δ → Δ ≤ s.Q*(root n)^40 →
      A ≤ (radius n)^(-(7/20:ℝ)) → ∀ i : ℕ,
        A^(-(501/500:ℝ)) ≤ bandValue D.s i → bandValue D.s i ≤ 1 →
        let v := bandValue D.s i
        let ν := baseBand O D s.top A i
        let m := W/flankFactor A v
        ∀ η : Measure Level, η ≤ trimmedMeasure ν W m →
        ∀ᵐ q ∂η, ∀ k : ℕ, 2 ≤ k → ((2*k:ℕ):ℝ) ≤ (root n)⁻¹ →
          MomentBound (law D) k (fun ω => Y D q ω/W) (momentConstant s.top s.C*(k:ℝ)^7) ∧
            replicaMoment D q W k ≤ (momentConstant s.top s.C*(k:ℝ)^7)^k

private theorem sop_mom (s : ShortScope) : ∀ᶠ n : ℕ in atTop, MomAt s n :=
  long_trial_trimmed_moments s.beta s.c s.q s.interior

set_option maxHeartbeats 1000000 in
private theorem sop_case {s : ShortScope} {n : ℕ} (x : ShortCase s n) (hM : MomAt s n) :
    ∀ᵐ q ∂x.η, ∀ k : ℕ, 2 ≤ k → ((2*k:ℕ):ℝ) ≤ (root n)⁻¹ →
      MomentBound (law x.D) k (fun ω => Y x.D q ω/x.W) (momentConstant s.top s.C*(k:ℝ)^7) ∧
        replicaMoment x.D q x.W k ≤ (momentConstant s.top s.C*(k:ℝ)^7)^k := by
  have hN : x.O.N = n := x.time.1
  have hρ : x.O.ρ = x.ρ := x.time.2.2.1
  have hA : x.A = x.ρ / hardStart n := by
    show x.O.ρ / hardStart x.O.N = _
    rw [hN, hρ]
  have hW : x.W = UpperFlank.width (radius n) (x.ρ / hardStart n) := by
    show UpperFlank.width (radius x.O.N) x.A = _
    rw [hA, hN]
  have hcap : x.ρ / hardStart n ≤ (radius n)^(-(7/20:ℝ)) := by
    have h := x.cap
    rwa [hN, hρ] at h
  have hhigh : (x.ρ / hardStart n)^(-(501/500:ℝ)) ≤ bandValue x.D.s x.i := by
    have h := x.high
    rwa [hN, hρ] at h
  have hTrim : x.η ≤ trimmedMeasure (baseBand x.O x.D s.top (x.ρ / hardStart n) x.i)
      (UpperFlank.width (radius n) (x.ρ / hardStart n))
      (UpperFlank.width (radius n) (x.ρ / hardStart n) /
        flankFactor (x.ρ / hardStart n) (bandValue x.D.s x.i)) := by
    obtain ⟨-, -, -, htrim, -⟩ := x.geometry
    rw [← hW, ← hA]
    exact Measure.restrict_le_self.trans htrim
  have h := hM x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty _ x.controls x.delta
    hcap x.i hhigh x.band x.η hTrim
  rw [hW]
  exact h

private theorem sop_end_meas (b : Bool) : Measurable (shortOrderedEnd b) := by
  cases b
  · exact measurable_snd
  · exact measurable_fst

private theorem sop_high {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hG : d.Good k) (hM : MomAt s n) (hn : 0 < n)
    (hRoot : 246 * (ell n)^3 ≤ (root n)⁻¹)
    (hkC : momentConstant s.top s.C * (123:ℝ)^7 ≤ k) (b : Bool) :
    ∀ᵐ z ∂d.χ, ∀ j ∈ ({2*(2*(2*order n+2)),(2+BudgetScale.cutoff n)*(order n+1)} : Finset ℕ),
      MomentBound (law d.D) j (d.F b z) (k*(ell n)^21) ∧
      replicaMoment d.D (shortOrderedEnd b z) d.x.W j ≤ (k*(ell n)^21)^j := by
  have hAt := ae_of_ae_map (sop_end_meas b).aemeasurable
    (ae_mono (hG.geom.dom b) (sop_case d.x hM))
  filter_upwards [hAt] with z hz
  intro j hj
  have hℓ := ell_ge_one hn
  have hj2 := sop_orders_two hj
  have hjb : (j:ℝ) ≤ 123 * (ell n)^3 := by
    have ho := sop_orders hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h <;> rw [h]
    · exact ho.1
    · exact ho.2
  have hj2r : ((2*j:ℕ):ℝ) ≤ (root n)⁻¹ := by
    push_cast
    linarith
  have hjpow : (j:ℝ)^7 ≤ (123:ℝ)^7 * (ell n)^21 := by
    calc
      _ ≤ (123 * (ell n)^3)^7 := pow_le_pow_left₀ (by positivity) hjb 7
      _ = _ := by ring
  have hMC := momentConstant_pos s.top s.C
  have hcoef : momentConstant s.top s.C * (j:ℝ)^7 ≤ (k:ℝ) * (ell n)^21 := by
    calc
      _ ≤ momentConstant s.top s.C * ((123:ℝ)^7 * (ell n)^21) :=
        mul_le_mul_of_nonneg_left hjpow hMC.le
      _ = (momentConstant s.top s.C * (123:ℝ)^7) * (ell n)^21 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hkC (by positivity)
  have hpair := hz j hj2 hj2r
  refine ⟨hpair.1.enlarge hcoef, hpair.2.trans ?_⟩
  exact pow_le_pow_left₀ (by positivity) hcoef j

private theorem sop_W_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.W := by
  have hN : x.O.N = n := x.time.1
  have hn : 0 < x.D.N := by
    show 0 < x.O.N
    have := x.size
    omega
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  show 0 < UpperFlank.width (radius x.D.N) x.A
  unfold UpperFlank.width
  exact mul_pos (radius_pos hn) (Real.rpow_pos_of_pos hA _)

private theorem sop_scale {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    d.scale^2 = d.x.r^2 * d.x.A^(-(2/3:ℝ)) := by
  have hA : 0 ≤ d.x.A := zero_le_one.trans d.x.one
  show (d.x.r * d.x.A^(-(1/3:ℝ)))^2 = _
  rw [mul_pow, ← Real.rpow_mul_natCast hA]
  norm_num

set_option maxHeartbeats 1000000 in
private theorem sop_integrated {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (k : ℕ)
    (hG : d.Good k) (hk : 4 ≤ k) (b : Bool) :
    Integrable (fun z => ∫ ω, |d.F b z ω|^2 ∂law d.D) d.χ ∧
      (∫ z, ∫ ω, |d.F b z ω|^2 ∂law d.D ∂d.χ) ≤ d.B k := by
  have hW := sop_W_pos d.x
  have hN2 : 2 ≤ d.D.N := by
    show 2 ≤ d.x.O.N
    rw [d.x.time.1]
    exact d.x.size
  have hρ : 0 < d.D.ρ := d.f.ht.1
  have _ : IsFiniteMeasure d.χ := hG.geom.finite
  have _ : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  let G : Level → ℝ := fun q => ∫ ω, |Y d.D q ω / d.x.W|^2 ∂law d.D
  have hGm : Measurable G := sop_G_meas d.D d.x.W
  have hGb := sop_G_bound d.D d.x.W hW
  have hend := sop_end_meas b
  have hcomp : (fun z => ∫ ω, |d.F b z ω|^2 ∂law d.D) = G ∘ shortOrderedEnd b := rfl
  have hGν : Integrable G d.ν :=
    Integrable.of_bound hGm.aestronglyMeasurable ((4/d.x.W)^2)
      (.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hGb q).1]
        exact (hGb q).2)
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact Integrable.of_bound (hGm.comp hend).aestronglyMeasurable ((4/d.x.W)^2)
      (.of_forall fun z => by
        rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (hGb _).1]
        exact (hGb _).2)
  · rw [hcomp]
    have hle : d.χ.map (shortOrderedEnd b) ≤ d.ν := (hG.geom.dom b).trans hG.geom.νdom
    have hP : 0 ≤ d.x.r^2 * d.x.A^(-(2/3:ℝ)) := by
      have hA : 0 ≤ d.x.A := zero_le_one.trans d.x.one
      positivity
    have hD₂ : d.D₂ ≤ k * (d.x.r^2 * d.x.A^(-(2/3:ℝ))) := by
      have := hG.bounds.replica.2
      rw [← mul_assoc]
      exact this
    have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
    have hD₂0 : 0 ≤ d.D₂ := by
      apply integral_nonneg
      intro q
      unfold replicaMoment
      exact integral_nonneg fun _ => by positivity
    calc
      (∫ z, (G ∘ shortOrderedEnd b) z ∂d.χ) = ∫ q, G q ∂(d.χ.map (shortOrderedEnd b)) :=
        (integral_map hend.aemeasurable hGm.aestronglyMeasurable).symm
      _ ≤ ∫ q, G q ∂d.ν :=
        integral_mono_measure hle (.of_forall fun q => (hGb q).1) hGν
      _ ≤ ∫ q, (4/d.x.W^2) * replicaMoment d.D q 1 2 ∂d.ν :=
        integral_mono hGν (hG.bounds.replica.1.const_mul _)
          (fun q => sop_G_le d.D hN2 hρ d.x.W hW q)
      _ = (4/d.x.W^2) * d.D₂ := integral_const_mul _ _
      _ ≤ d.B k := by
        show _ ≤ (k:ℝ)^2 * d.scale^2 / d.x.W^2
        rw [sop_scale d, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith

public theorem ShortOrderedLocalPowers : SKSharp.ShortOrderedLocalPowersStatement := by
  intro s
  let K₀ : ℕ := max 4 ⌈momentConstant s.top s.C * (123:ℝ)^7⌉₊
  filter_upwards [eventually_ge_atTop K₀] with k hk
  have hk4 : 4 ≤ k := le_trans (le_max_left _ _) hk
  have hkC : momentConstant s.top s.C * (123:ℝ)^7 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
  filter_upwards [sop_mom s, polylog_to_root (A := 246) (by norm_num) 3,
    eventually_ge_atTop (1:ℕ)] with n hM hRoot hn
  intro d _ hG b
  obtain ⟨h1, h2⟩ := sop_integrated d k hG hk4 b
  exact ⟨h1, h2, sop_high d k hG hM hn hRoot hkC b⟩

end SKSharp.Short.Proofs
