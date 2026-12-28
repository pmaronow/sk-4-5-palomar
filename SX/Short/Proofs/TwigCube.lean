module
public import SX.Short.Statements.TwigCore
public import ULongConeMoments
public import UClippedPhysical
public import LowerReplicaMoments
public import SKUpper.Assemblies.III.TaylorOverlapTransport

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open SKUpper SKSharp.Path SKSharp.UpperFlank

noncomputable section

private theorem cube_pt (x b R W : ℝ) (hR : 0 < R) (hW : 0 < W) :
    |x|^3 ≤ 8*|b|^3 + 8*R*(x-b)^2 + 2048*W^8/R^5*(|x/W|^8+|b/W|^8) := by
  set y := x - b with hy
  have hxw : |x/W|^8 = |x|^8/W^8 := by rw [abs_div, abs_of_pos hW, div_pow]
  have hbw : |b/W|^8 = |b|^8/W^8 := by rw [abs_div, abs_of_pos hW, div_pow]
  have hW8 : 0 < W^8 := by positivity
  have hlast : 2048*W^8/R^5*(|x/W|^8+|b/W|^8) = 2048*(|x|^8+|b|^8)/R^5 := by
    rw [hxw, hbw]; field_simp
  rw [hlast]
  have ha := abs_nonneg x
  have hb := abs_nonneg b
  have hc := abs_nonneg y

  have hyle : |y| ≤ |x| + |b| := by
    rw [hy]; exact (abs_sub _ _)
  have hxle : |x| ≤ |b| + |y| := by
    have : x = b + y := by rw [hy]; ring
    rw [this]; exact abs_add_le _ _

  have hy8 : |y|^8 ≤ 256*(|x|^8+|b|^8) := by
    have h1 : |y|^8 ≤ (|x|+|b|)^8 := pow_le_pow_left₀ hc hyle 8
    have h2 : (|x|+|b|)^8 ≤ (2*max |x| |b|)^8 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [le_max_left |x| |b|, le_max_right |x| |b|]
    have h3 : (max |x| |b|)^8 ≤ |x|^8 + |b|^8 := by
      rcases le_total |x| |b| with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg ha 8]
      · rw [max_eq_left h]; linarith [pow_nonneg hb 8]
    have h4 : (2*max |x| |b|)^8 = 256*(max |x| |b|)^8 := by ring
    linarith
  have hx3 : |x|^3 ≤ 8*(|b|^3+|y|^3) := by
    have h1 : |x|^3 ≤ (|b|+|y|)^3 := pow_le_pow_left₀ ha hxle 3
    have h2 : (|b|+|y|)^3 ≤ 8*(|b|^3+|y|^3) := by
      nlinarith [mul_nonneg hb hc, sq_nonneg (|b|-|y|), mul_nonneg (add_nonneg hb hc) (sq_nonneg (|b|-|y|))]
    linarith
  have hy3 : |y|^3 ≤ R*y^2 + |y|^8/R^5 := by
    have hy2 : y^2 = |y|^2 := (sq_abs y).symm
    rw [hy2]
    rcases le_total |y| R with h | h
    · have : |y|^3 ≤ R*|y|^2 := by
        have := mul_le_mul_of_nonneg_left h (sq_nonneg |y|)
        nlinarith
      have : 0 ≤ |y|^8/R^5 := by positivity
      linarith
    · have h5 : R^5 ≤ |y|^5 := pow_le_pow_left₀ hR.le h 5
      have : |y|^3 ≤ |y|^8/R^5 := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left h5 (pow_nonneg hc 3)
        nlinarith
      have : 0 ≤ R*|y|^2 := by positivity
      linarith
  have hdiv : |y|^8/R^5 ≤ 256*(|x|^8+|b|^8)/R^5 :=
    div_le_div_of_nonneg_right hy8 (by positivity)
  have : 2048*(|x|^8+|b|^8)/R^5 = 8*(256*(|x|^8+|b|^8)/R^5) := by ring
  rw [this]
  nlinarith

private theorem bdd_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ z, |f z| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact h z)

private theorem cube_abstract {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X B : Ω → ℝ) (hX : Measurable X) (hB : Measurable B)
    (hXb : ∀ z, |X z| ≤ 2) (hBb : ∀ z, |B z| ≤ 1) (R W : ℝ) (hR : 0 < R) (hW : 0 < W) :
    ∫ z, |X z|^3 ∂μ ≤ 8*∫ z, |B z|^3 ∂μ + 8*R*∫ z, (X z - B z)^2 ∂μ +
      2048*W^8/R^5*(∫ z, |X z/W|^8 ∂μ + ∫ z, |B z/W|^8 ∂μ) := by
  have hXa : ∀ z, |X z| ≤ 2 := hXb
  have i1 : Integrable (fun z => |B z|^3) μ := bdd_int (hB.abs.pow_const 3) 1 (fun z => by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (abs_nonneg _) (hBb z))
  have i2 : Integrable (fun z => (X z - B z)^2) μ := bdd_int ((hX.sub hB).pow_const 2) 9
    (fun z => by
      rw [abs_of_nonneg (by positivity), ← sq_abs]
      have : |X z - B z| ≤ 3 := (abs_sub _ _).trans (by linarith [hXa z, hBb z])
      nlinarith [abs_nonneg (X z - B z)])
  have i3 : Integrable (fun z => |X z/W|^8) μ := bdd_int ((hX.div_const W).abs.pow_const 8)
    ((2/W)^8) (fun z => by
      rw [abs_of_nonneg (by positivity)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_div, abs_of_pos hW]
      exact div_le_div_of_nonneg_right (hXa z) hW.le)
  have i4 : Integrable (fun z => |B z/W|^8) μ := bdd_int ((hB.div_const W).abs.pow_const 8)
    ((1/W)^8) (fun z => by
      rw [abs_of_nonneg (by positivity)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_div, abs_of_pos hW]
      exact div_le_div_of_nonneg_right (hBb z) hW.le)
  have i0 : Integrable (fun z => |X z|^3) μ := bdd_int (hX.abs.pow_const 3) 8 (fun z => by
    rw [abs_of_nonneg (by positivity)]
    calc |X z|^3 ≤ 2^3 := pow_le_pow_left₀ (abs_nonneg _) (hXa z) 3
      _ = 8 := by norm_num)
  have hrhs : Integrable (fun z => 8*|B z|^3 + 8*R*(X z - B z)^2 +
      2048*W^8/R^5*(|X z/W|^8+|B z/W|^8)) μ :=
    ((i1.const_mul 8).add (i2.const_mul (8*R))).add ((i3.add i4).const_mul _)
  have hm := integral_mono i0 hrhs (fun z => cube_pt (X z) (B z) R W hR hW)
  refine hm.trans (le_of_eq ?_)
  have e1 := integral_add (μ := μ) (f := fun z => 8*|B z|^3 + 8*R*(X z - B z)^2)
    (g := fun z => 2048*W^8/R^5*(|X z/W|^8+|B z/W|^8))
    ((i1.const_mul 8).add (i2.const_mul (8*R))) ((i3.add i4).const_mul _)
  have e2 := integral_add (μ := μ) (f := fun z => 8*|B z|^3) (g := fun z => 8*R*(X z - B z)^2)
    (i1.const_mul 8) (i2.const_mul (8*R))
  have e3 := integral_add (μ := μ) (f := fun z => |X z/W|^8) (g := fun z => |B z/W|^8) i3 i4
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, e3]

private theorem rep_prob (D : Trial) (q : Level) : IsProbabilityMeasure (replicaLaw D q) :=
  vectorConditionalReplicaLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q

private theorem rep_fst (D : Trial) (q : Level) :
    (replicaLaw D q).map Prod.fst = physicalLaw D := by
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel (terminalKernel D q) :=
    vectorConditionalTerminalSpinKernel_markov D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  change ((physicalLaw D) ⊗ₘ (terminalKernel D q ×ₖ terminalKernel D q)).map Prod.fst = _
  exact Measure.fst_compProd _ _

private theorem cs_meas (D : Trial) (q : Level) :
    Measurable (fun z : Sample D => centeredSelf D q z) := by
  have h := SKSharp.actualCenteredSelf_joint D
  exact h.of_uncurry_left

private theorem rep_fst_int (D : Trial) (q : Level) (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ z : ForkSample D, g (centeredSelf D q z.1) ∂replicaLaw D q =
      ∫ z, g (centeredSelf D q z) ∂physicalLaw D := by
  have h := integral_map (μ := replicaLaw D q) (φ := Prod.fst) measurable_fst.aemeasurable
    (f := fun y => g (centeredSelf D q y))
    (by rw [rep_fst D q]; exact (hg.comp (cs_meas D q)).aestronglyMeasurable)
  rw [rep_fst D q] at h
  exact h.symm

private theorem cube_q (D : Trial) (hρ : 0 < D.ρ) (q : Level) (R W : ℝ) (hR : 0 < R)
    (hW : 0 < W) :
    replicaMoment D q 1 3 ≤ 8*∫ z, |centeredSelf D q z|^3 ∂physicalLaw D +
      8*R*physicalThermalSquare D q + 2048*W^8/R^5*(2*replicaMoment D q W 8) := by
  have _ := rep_prob D q
  have h := cube_abstract (replicaLaw D q) (centeredOverlap D q)
    (fun z => centeredSelf D q z.1) (centeredOverlap_measurable D q)
    ((cs_meas D q).comp measurable_fst) (centeredOverlap_bound D q)
    (fun z => actualCenteredSelf_abs_le D q z.1) R W hR hW
  have e0 : replicaMoment D q 1 3 = ∫ z, |centeredOverlap D q z|^3 ∂replicaLaw D q := by
    simp only [replicaMoment, centeredOverlap, div_one]
  have e1 : ∫ z : ForkSample D, |centeredSelf D q z.1|^3 ∂replicaLaw D q =
      ∫ z, |centeredSelf D q z|^3 ∂physicalLaw D :=
    rep_fst_int D q (fun x => |x|^3) (measurable_id.abs.pow_const 3)
  have e2 : ∫ z : ForkSample D, (centeredOverlap D q z - centeredSelf D q z.1)^2
      ∂replicaLaw D q = physicalThermalSquare D q := by
    unfold physicalThermalSquare
    congr 1; funext z
    simp only [centeredOverlap, centeredSelf]
    ring
  have e3 : ∫ z : ForkSample D, |centeredOverlap D q z/W|^8 ∂replicaLaw D q =
      replicaMoment D q W 8 := by
    simp only [replicaMoment, centeredOverlap]
  have e4 : ∫ z : ForkSample D, |centeredSelf D q z.1/W|^8 ∂replicaLaw D q ≤
      replicaMoment D q W 8 := by
    rw [rep_fst_int D q (fun x => |x/W|^8) ((measurable_id.div_const W).abs.pow_const 8)]
    exact centeredSelf_moment_le_replica D hρ q hW 8
  rw [e0]
  rw [e1, e2, e3] at h
  refine h.trans ?_
  have hc : 0 ≤ 2048*W^8/R^5 := by positivity
  have hm : 0 ≤ replicaMoment D q W 8 := integral_nonneg fun _ => by positivity
  nlinarith [mul_le_mul_of_nonneg_left e4 hc]

private theorem cube_small_cutoff {r A v : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hA : 1 ≤ A) (hCap : A ≤ r^(-(7/20:ℝ)))
    (hFloor : A^(-(501/500:ℝ)) ≤ v) :
    r*A^(89/100:ℝ)*A^(9/10:ℝ) ≤ v := by
  have hA0 : 0 < A := by linarith
  have hAexp : A^(89/100:ℝ)*A^(9/10:ℝ)*A^(501/500:ℝ) = A^(349/125:ℝ) := by
    rw [← Real.rpow_add hA0, ← Real.rpow_add hA0]
    norm_num
  have hCapPow : A^(349/125:ℝ) ≤ (r^(-(7/20:ℝ)))^(349/125:ℝ) :=
    Real.rpow_le_rpow hA0.le hCap (by norm_num)
  have hCapPow' : (r^(-(7/20:ℝ)))^(349/125:ℝ) = r^(-(2443/2500:ℝ)) := by
    rw [← Real.rpow_mul hr.le]
    norm_num
  have htail : r*r^(-(2443/2500:ℝ)) = r^(57/2500:ℝ) := by
    have e : r * r^(-(2443/2500:ℝ)) = r^(1:ℝ) * r^(-(2443/2500:ℝ)) := by rw [Real.rpow_one]
    rw [e, ← Real.rpow_add hr]
    norm_num
  have hpowle : r^(57/2500:ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
  have hprod : r*(A^(89/100:ℝ)*A^(9/10:ℝ)*A^(501/500:ℝ)) ≤ 1 := by
    rw [hAexp]
    calc r*A^(349/125:ℝ) ≤ r*r^(-(2443/2500:ℝ)) :=
          mul_le_mul_of_nonneg_left (hCapPow.trans_eq hCapPow') hr.le
      _ = r^(57/2500:ℝ) := htail
      _ ≤ 1 := hpowle
  have hneg : A^(-(501/500:ℝ)) = (A^(501/500:ℝ))⁻¹ := Real.rpow_neg hA0.le _
  have hpos : 0 < A^(501/500:ℝ) := Real.rpow_pos_of_pos hA0 _
  rw [hneg] at hFloor
  have h1 : r*A^(89/100:ℝ)*A^(9/10:ℝ) ≤ (A^(501/500:ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos]
    calc r*A^(89/100:ℝ)*A^(9/10:ℝ)*A^(501/500:ℝ)
        = r*(A^(89/100:ℝ)*A^(9/10:ℝ)*A^(501/500:ℝ)) := by ring
      _ ≤ 1 := hprod
  exact h1.trans hFloor

private theorem cube_width_tail {r A : ℝ} (hr : 0 < r) (hA : 1 ≤ A) :
    (r*A^(89/100:ℝ))^8/(r*A^(89/100:ℝ)*A^(9/10:ℝ))^5 ≤ r^3/A := by
  have hA0 : 0 < A := by linarith
  set W := r*A^(89/100:ℝ) with hWdef
  have hW0 : 0 < W := mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hWle : W ≤ r*A := by
    rw [hWdef]
    apply mul_le_mul_of_nonneg_left _ hr.le
    calc A^(89/100:ℝ) ≤ A^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
      _ = A := Real.rpow_one A
  have hA5 : (A^(9/10:ℝ))^5 = A^(9/2:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]; norm_num
  have hA4 : A^4 ≤ A^(9/2:ℝ) := by
    calc A^4 = A^(4:ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ A^(9/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hD : 0 < A^(9/2:ℝ) := Real.rpow_pos_of_pos hA0 _
  have e : W^8/(W*A^(9/10:ℝ))^5 = W^3/A^(9/2:ℝ) := by
    rw [mul_pow W (A^(9/10:ℝ)) 5, hA5]; field_simp
  rw [e]
  have h1 : W^3 ≤ (r*A)^3 := pow_le_pow_left₀ hW0.le hWle 3
  calc W^3/A^(9/2:ℝ) ≤ (r*A)^3/A^(9/2:ℝ) := div_le_div_of_nonneg_right h1 hD.le
    _ ≤ (r*A)^3/A^4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hA4
    _ = r^3/A := by field_simp

private theorem band_facts {f : Twig.Fixed} (b : Twig.Band f) :
    0 < b.D.ρ ∧ 1 ≤ b.A ∧ 0 < b.r ∧ b.r ≤ 1 ∧ 0 < b.v ∧
      b.M = f.β^2*b.A/b.r^3 ∧ 1 ≤ b.L ∧ b.r*b.A^(89/100:ℝ)*b.A^(9/10:ℝ) ≤ b.v ∧
      b.W = b.r*b.A^(89/100:ℝ) := by
  have hNb : b.D.N = b.n := b.node.1
  have hβb : b.D.β = f.β := b.node.2.1
  have hρb : b.D.ρ = b.ρ := b.node.2.2.1
  have hNpos : 0 < b.D.N := b.D.positiveSize
  have hρpos : 0 < b.D.ρ := b.ht.1
  have hsp : 0 < hardStart b.D.N := by
    unfold hardStart endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hNpos) _) 2
  have hA1 : 1 ≤ b.A := by
    show 1 ≤ b.D.ρ/hardStart b.D.N
    rw [le_div_iff₀ hsp, one_mul, hNb, hρb]
    exact b.hρ
  have hr : 0 < b.r := SKSharp.radius_pos hNpos
  have hr1 : b.r ≤ 1 := SKSharp.radius_le hNpos
  have hA0 : 0 < b.A := by linarith
  have hvpos : 0 < b.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) b.floor
  have hM : b.M = f.β^2*b.A/b.r^3 := by
    have hm := UpperFlank.physical_clockMass hNpos rfl
    change clockMass b.D.N b.D.β b.D.ρ = _
    rw [hm, hβb]
  have hL : 1 ≤ b.L := by
    show 1 ≤ 1+Real.log b.A
    linarith [Real.log_nonneg hA1]
  exact ⟨hρpos, hA1, hr, hr1, hvpos, hM, hL,
    cube_small_cutoff hr hr1 hA1 b.upper b.floor, rfl⟩

private theorem eta_le_free {f : Twig.Fixed} (b : Twig.Band f) : b.η ≤ freeMeasure b.D := by
  show earlyLongOriginal b.O b.D f.top b.h f.K.far b.U ≤ _
  unfold earlyLongOriginal coarseRetainedBand trimmedMeasure
  exact Measure.restrict_le_self.trans (Measure.restrict_le_self.trans
    (Measure.restrict_le_self.trans ((baseBand_le _ _ _ _ _).2.trans Measure.restrict_le_self)))

private theorem free_mass (D : Trial) : (freeMeasure D) univ ≤ 1 := by
  rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (sub_le_self _ D.floorRange.1.le)

private theorem final_arith {I p t R v M L K C Kc X m β : ℝ}
    (hI : I ≤ 8*p + 8*R*t + 4096*X*Kc*m) (hp : p ≤ K*L^2/M) (ht : t ≤ C*L/(M*v))
    (hRv : R ≤ v) (hR : 0 < R) (hv : 0 < v) (hX : X ≤ β^2/M) (hm : m ≤ 1) (hm0 : 0 ≤ m)
    (hKc : 0 ≤ Kc) (hL : 1 ≤ L) (hM : 0 < M) (hC : 0 ≤ C) :
    I ≤ (8*K + 8*C + 4096*Kc*β^2)*L^2/M := by
  have hX0 : 0 ≤ β^2/M := by positivity
  have h1 : R*t ≤ C*L/M := by
    calc R*t ≤ R*(C*L/(M*v)) := by
          have := mul_le_mul_of_nonneg_left ht hR.le; exact this
      _ = (R/v)*(C*L/M) := by field_simp
      _ ≤ 1*(C*L/M) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_one hv]; exact hRv
      _ = C*L/M := one_mul _
  have h2 : C*L/M ≤ C*L^2/M := by
    apply div_le_div_of_nonneg_right _ hM.le
    apply mul_le_mul_of_nonneg_left _ hC
    nlinarith
  have hXm : X*Kc*m ≤ β^2/M*Kc := by
    rcases le_total 0 X with hX0' | hX0'
    · calc X*Kc*m ≤ X*Kc*1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hX0' hKc)
        _ ≤ β^2/M*Kc := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hX hKc
    · have : X*Kc*m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hX0' hKc) hm0
      exact this.trans (mul_nonneg hX0 hKc)
  have h3 : β^2/M*Kc ≤ Kc*β^2*L^2/M := by
    have : β^2/M*Kc = Kc*β^2*1/M := by ring
    rw [this]
    apply div_le_div_of_nonneg_right _ hM.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have e : (8*K + 8*C + 4096*Kc*β^2)*L^2/M =
      8*(K*L^2/M) + 8*(C*L^2/M) + 4096*(Kc*β^2*L^2/M) := by ring
  rw [e]
  nlinarith

private def cubeKc (f : Twig.Fixed) : ℝ := (UpperFlank.momentConstant f.top f.C*(8:ℝ)^7)^8

private theorem cubeKc_nonneg (f : Twig.Fixed) : 0 ≤ cubeKc f := by
  unfold cubeKc; positivity

private theorem listAbs_eq {η : Measure Level} {g : Level → ℝ} (h : ∀ q, 0 ≤ g q) :
    listAbs η g = ∫ q, g q ∂η := by
  unfold listAbs
  exact integral_congr_ae (ae_of_all _ fun q => abs_of_nonneg (h q))

private theorem rm_int {f : Twig.Fixed} (b : Twig.Band f) (η : Measure Level) (hη : η ≤ b.η) :
    Integrable (fun q => replicaMoment b.D q 1 3) η := by
  have h := integrable_overlapMoment b.D b.ht.1 3
  have e : (fun q => replicaMoment b.D q 1 3) = fun q => momentPower b.D q .overlap 3 := by
    funext q
    simp only [replicaMoment, momentPower, div_one]
  rw [e]
  exact h.mono_measure (hη.trans (eta_le_free b))

private theorem cube_band {f : Twig.Fixed} (C K : ℝ) (hC : 1 ≤ C)
    (b : Twig.Band f) (hTrim : Twig.Trim b) (hTherm : Twig.Therm b C)
    (hPred : Twig.Predictor b K) (η : Measure Level) (hη : η ≤ b.η) :
    Twig.Pay η (fun q => replicaMoment b.D q 1 3)
      ((8*K + 8*C + 4096*cubeKc f*f.β^2)*b.L^2/b.M) := by
  obtain ⟨hρ, hA1, hr, hr1, hv, hM, hL, hcut, hW⟩ := band_facts b
  have hA0 : 0 < b.A := by linarith
  have hWpos : 0 < b.W := by rw [hW]; exact mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  set R : ℝ := b.W*b.A^(9/10:ℝ) with hRdef
  have hR : 0 < R := mul_pos hWpos (Real.rpow_pos_of_pos hA0 _)
  have hRv : R ≤ b.v := by rw [hRdef, hW]; exact hcut
  have hMpos : 0 < b.M := by
    rw [hM]; have : 0 < f.β := by linarith [f.β₁]
    positivity
  have hX : b.W^8/R^5 ≤ f.β^2/b.M := by
    rw [hRdef, hW]
    refine (cube_width_tail hr hA1).trans (le_of_eq ?_)
    rw [hM]
    have : 0 < f.β := by linarith [f.β₁]
    field_simp
  have hfree := eta_le_free b
  have hηfree : η ≤ freeMeasure b.D := hη.trans hfree
  have _ : IsFiniteMeasure η := by
    refine ⟨lt_of_le_of_lt (Measure.le_iff'.1 hηfree univ) ?_⟩
    exact lt_of_le_of_lt (free_mass b.D) ENNReal.one_lt_top
  have hmass : η.real univ ≤ 1 := by
    have h1 : η univ ≤ 1 := (Measure.le_iff'.1 hηfree univ).trans (free_mass b.D)
    have := ENNReal.toReal_mono ENNReal.one_ne_top h1
    simpa [Measure.real] using this
  have hm0 : 0 ≤ η.real univ := measureReal_nonneg
  obtain ⟨hPi, hPb⟩ := hPred η hη
  obtain ⟨hTi, hTb⟩ := hTherm η hη
  have hPnn : ∀ q, 0 ≤ ∫ z, |centeredSelf b.D q z|^3 ∂physicalLaw b.D :=
    fun q => integral_nonneg fun _ => by positivity
  have hTnn : ∀ q, 0 ≤ physicalThermalSquare b.D q :=
    fun q => integral_nonneg fun _ => by positivity
  have hRMnn : ∀ q, 0 ≤ replicaMoment b.D q 1 3 :=
    fun q => integral_nonneg fun _ => by positivity
  rw [listAbs_eq hPnn] at hPb
  rw [listAbs_eq hTnn] at hTb
  have hK8 : ∀ᵐ q ∂η, replicaMoment b.D q b.W 8 ≤ cubeKc f := by
    have h : ∀ᵐ q ∂b.η, replicaMoment b.D q b.W 8 ≤ cubeKc f := by
      filter_upwards [hTrim] with q hq
      have := hq 8 (by norm_num) (by omega)
      simpa [cubeKc] using this
    exact ae_mono hη h
  have hpt : ∀ᵐ q ∂η, replicaMoment b.D q 1 3 ≤
      8*(∫ z, |centeredSelf b.D q z|^3 ∂physicalLaw b.D) +
        8*R*physicalThermalSquare b.D q + 4096*(b.W^8/R^5)*cubeKc f := by
    filter_upwards [hK8] with q hq
    have h := cube_q b.D hρ q R b.W hR hWpos
    have hc : 0 ≤ 2048*b.W^8/R^5 := by positivity
    have := mul_le_mul_of_nonneg_left hq hc
    have e : 4096*(b.W^8/R^5)*cubeKc f = 2048*b.W^8/R^5*(2*cubeKc f) := by ring
    rw [e]
    nlinarith
  have hrhs : Integrable (fun q => 8*(∫ z, |centeredSelf b.D q z|^3 ∂physicalLaw b.D) +
      8*R*physicalThermalSquare b.D q + 4096*(b.W^8/R^5)*cubeKc f) η :=
    ((hPi.const_mul 8).add (hTi.const_mul (8*R))).add (integrable_const _)
  have hint := integral_mono_ae (rm_int b η hη) hrhs hpt
  have e1 := integral_add (μ := η)
    (f := fun q => 8*(∫ z, |centeredSelf b.D q z|^3 ∂physicalLaw b.D) +
      8*R*physicalThermalSquare b.D q)
    (g := fun _ => 4096*(b.W^8/R^5)*cubeKc f)
    ((hPi.const_mul 8).add (hTi.const_mul (8*R))) (integrable_const _)
  have e2 := integral_add (μ := η)
    (f := fun q => 8*(∫ z, |centeredSelf b.D q z|^3 ∂physicalLaw b.D))
    (g := fun q => 8*R*physicalThermalSquare b.D q)
    (hPi.const_mul 8) (hTi.const_mul (8*R))
  rw [e1, e2, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at hint
  refine ⟨rm_int b η hη, ?_⟩
  rw [listAbs_eq hRMnn]
  have hI : ∫ q, replicaMoment b.D q 1 3 ∂η ≤
      8*(∫ q, ∫ z, |centeredSelf b.D q z|^3 ∂physicalLaw b.D ∂η) +
        8*R*(∫ q, physicalThermalSquare b.D q ∂η) +
          4096*(b.W^8/R^5)*cubeKc f*η.real univ := by
    refine hint.trans (le_of_eq ?_)
    ring
  exact final_arith hI hPb hTb hRv hR hv hX hmass hm0 (cubeKc_nonneg f) hL hMpos
    (by linarith)

public theorem TwigCube : SKSharp.Twig.CubeStatement := by
  intro f C K hC hK
  refine ⟨8*K + 8*C + 4096*cubeKc f*f.β^2, ?_, ?_⟩
  · have := cubeKc_nonneg f
    have : 0 ≤ 4096*cubeKc f*f.β^2 := by positivity
    linarith
  · exact Filter.Eventually.of_forall fun _ b _ hTrim hTherm hPred η hη =>
      cube_band C K hC b hTrim hTherm hPred η hη

end

end SKSharp.Short.Proofs
