module
public import FourPapersCommon.FiniteStateCascadeGrowth
public import FourPapersCommon.ExponentialSmoothBounds
public import QuantitativePaper.VariableGaussianAverageJetBounds
public import QuantitativePaper.LogExponentialJetBounds
public import QuantitativePaper.LogValueExponentialBounds
public import QuantitativePaper.CommonFiniteExponentialJetBounds
public import QuantitativePaper.ExponentialJetProducts
public import QuantitativePaper.VectorSharpMassBounds

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal

set_option maxHeartbeats 2400000
set_option maxSynthPendingDepth 128
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

theorem finiteGaussianScalarAmplitudeCell_smoothV4
    {S : Type} [Fintype S] {m : ℕ}
    (F : ℝ → FiniteStateField S → ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hF : ExponentialSmoothOn (Function.uncurry F) (U ×ˢ univ))
    (hLip : ∀ t, LipschitzWith 1 (F t))
    (a : ℝ) (ha : 0 < a) (A : QuantitativePaper.Field m →L[ℝ] FiniteStateField S)
    (ℓ : ℝ → ℝ) (hℓ : ContDiffOn ℝ ∞ ℓ U)
    (l u : ℝ) (hcrop : Icc l u ⊆ U) :
    ExponentialSmoothOn (fun p : ℝ × FiniteStateField S =>
      finiteStateGaussianStep a (ℓ p.1 • A) (F p.1) p.2) (Ioo l u ×ˢ univ) := by
  let E := FiniteStateField S
  let W : Set (ℝ × E) := Ioo l u ×ˢ univ
  let V : Set (ℝ × E) := U ×ˢ univ
  let f : ℝ × E → ℝ := fun p => F p.1 p.2
  let G : ℝ × E → ℝ := fun p => Real.exp (a*f p)
  let G₀ : ℝ × E → ℝ := fun p =>
    ∫ z : QuantitativePaper.Field m, G (p.1,p.2+ℓ p.1 • A z) ∂stdGaussian (QuantitativePaper.Field m)
  have hW : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hV : IsOpen V := hU.prod isOpen_univ
  have hWV : W ⊆ V := fun p hp => ⟨hcrop (Ioo_subset_Icc_self hp.1), mem_univ _⟩
  have hf : ContDiffOn ℝ ∞ f V := fun x hx => (hF.smooth x hx).contDiffWithinAt
  obtain ⟨C₀,hC₀⟩ := (isCompact_Icc (a:=l) (b:=u)).exists_bound_of_continuousOn
    (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨hcrop ht,mem_univ (0:E)⟩))
  obtain ⟨L₀,hL₀⟩ := (isCompact_Icc (a:=l) (b:=u)).exists_bound_of_continuousOn
    (hℓ.continuousOn.mono hcrop)
  let C := max 0 C₀
  let L := max 0 L₀
  have hC : 0 ≤ C := le_max_left _ _
  have hL : 0 ≤ L := le_max_left _ _
  have hlin (t : ℝ) (ht : t ∈ Icc l u) (H : E) : |F t H| ≤ C + ‖H‖ := by
    have hb : |F t 0| ≤ C := by
      exact (by simpa [f,Real.norm_eq_abs] using hC₀ t ht : |F t 0| ≤ C₀).trans (le_max_right _ _)
    have hLip' := (hLip t).norm_sub_le H 0
    rw [Real.norm_eq_abs,sub_zero,NNReal.coe_one,one_mul] at hLip'
    have hh := abs_add_le (F t H - F t 0) (F t 0)
    rw [sub_add_cancel] at hh
    linarith
  have hG : ∀ p ∈ W, ContDiffAt ℝ ∞ G p := fun p hp =>
    (contDiffAt_const.mul (hF.smooth p (hWV hp))).exp
  have hGjets (N : ℕ) : ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧
      ∀ j ≤ N, ∀ p ∈ W, ‖iteratedFDeriv ℝ j G p‖ ≤ B*Real.exp (R*‖p‖) := by
    obtain ⟨K,R,hK,hR,hb⟩ := hF.common_bound N
    let D : ℝ := (1+a)*K
    have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith) hK
    refine ⟨(N.factorial:ℝ)*Real.exp (a*C)*D^N,a+(N:ℝ)*R,by positivity,by positivity,?_⟩
    intro j hj p hp
    have hP (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
        ‖iteratedFDeriv ℝ i (fun w => a*f w) p‖ ≤ (D*Real.exp (R*‖p‖))^i := by
      rw [show (fun w => a*f w) = fun w => a • f w from rfl,
        iteratedFDeriv_const_smul_apply' (show ContDiffAt ℝ i f p from
          (hF.smooth p (hWV hp)).of_le (by simp)), norm_smul, Real.norm_of_nonneg ha.le]
      calc
        _ ≤ a*(K*Real.exp (R*‖p‖)) :=
          mul_le_mul_of_nonneg_left (hb i (hij.trans hj) p (hWV hp)) ha.le
        _ ≤ D*Real.exp (R*‖p‖) := by
          dsimp [D]
          nlinarith [mul_nonneg (zero_le_one.trans hK) (Real.exp_pos (R*‖p‖)).le]
        _ ≤ _ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hD
          (Real.one_le_exp_iff.mpr (mul_nonneg hR (norm_nonneg _)))) (by omega)
    have hExp := norm_iteratedFDeriv_exp_le_on_open (fun w => a*f w) W hW
      (contDiffOn_const.mul ((hf.mono hWV).of_le (by simp : (N:ℕ∞ω) ≤ ∞)))
      hj (D*Real.exp (R*‖p‖)) p hp hP
    have he : Real.exp (a*f p) ≤ Real.exp (a*C)*Real.exp (a*‖p‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hh := (le_abs_self (f p)).trans (hlin p.1 (Ioo_subset_Icc_self hp.1) p.2)
      have := norm_snd_le p
      nlinarith [mul_le_mul_of_nonneg_left hh ha.le,mul_le_mul_of_nonneg_left this ha.le]
    apply hExp.trans
    calc
      _ ≤ (N.factorial:ℝ)*(Real.exp (a*C)*Real.exp (a*‖p‖)) *
          (D*Real.exp (R*‖p‖))^N := by
        have hfac : (j.factorial : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hj
        have hbase : 1 ≤ D * Real.exp (R*‖p‖) := one_le_mul_of_one_le_of_one_le hD
          (Real.one_le_exp_iff.mpr (mul_nonneg hR (norm_nonneg p)))
        have hpow := pow_le_pow_right₀ hbase hj
        exact mul_le_mul (mul_le_mul hfac he (Real.exp_pos _).le (by positivity))
          hpow (by positivity) (by positivity)
      _ = _ := by
        rw [mul_pow,← Real.exp_nat_mul,
          show (a+(N:ℝ)*R)*‖p‖ = a*‖p‖+(N:ℝ)*(R*‖p‖) by ring,Real.exp_add]
        ring
  let A' : QuantitativePaper.Field m →L[ℝ] ℝ × E := (ContinuousLinearMap.inr ℝ ℝ E).comp A
  let B' : (ℝ × E) →L[ℝ] ℝ × E := ContinuousLinearMap.id ℝ _
  have hshift : ∀ p ∈ W, ∀ z, variableGaussianEvaluation B' A' ℓ z p ∈ W := by
    intro p hp z
    exact ⟨by simpa [B',A',variableGaussianEvaluation,Prod.smul_mk] using hp.1,mem_univ _⟩
  have hgauss : (fun p : ℝ × E =>
      ∫ z, G (variableGaussianEvaluation B' A' ℓ z p) ∂fieldGaussian m) = G₀ := by
    funext p
    rw [fieldGaussian_eq_stdGaussian]

    cases p
    simp [G₀,A',B',variableGaussianEvaluation,Prod.smul_mk,Prod.mk_add_mk]
    rfl
  have hG₀ (N : ℕ) : ContDiffOn ℝ N G₀ W ∧
      ∃ C R : ℝ, 1 ≤ C ∧ 0 ≤ R ∧ ∀ j ≤ N, ∀ p ∈ W,
        ‖iteratedFDeriv ℝ j G₀ p‖ ≤ C*Real.exp (R*‖p‖) := by
    obtain ⟨K,R,hK,hR,hjets⟩ := hGjets N
    constructor
    · rw [← hgauss]
      exact variableGaussianAverage_contDiffOn N G W hW hG B' A' ℓ U hU
        (fun t ht => hℓ.contDiffAt (hU.mem_nhds ht)) W hW l u hcrop
        (fun p hp => Ioo_subset_Icc_self hp.1) hshift K R hK hR hjets
    · have hb := variableGaussianAverage_iteratedFDeriv_bound N G W hW hG B' A' ℓ U hU
        (fun t ht => hℓ.contDiffAt (hU.mem_nhds ht)) W hW l u hcrop
        (fun p hp => Ioo_subset_Icc_self hp.1) hshift K R hK hR hjets
      apply exists_common_finite_exponential_jet_bound N G₀ W
      intro j hj
      obtain ⟨C,S,hC,hS,hb⟩ := hb j hj
      rw [hgauss] at hb
      exact ⟨C,S,hC,hS,fun p hp => (hb p hp).2⟩
  let K := a*L*‖A‖
  let c := Real.exp (-a*C) * (∫ z : QuantitativePaper.Field m,
    Real.exp (-K*‖z‖) ∂stdGaussian (QuantitativePaper.Field m))
  have hc : 0 < c := mul_pos (Real.exp_pos _)
    (integral_exp_pos (integrable_exp_mul_norm_gaussian _ (-K)))
  have hlow (p : ℝ × E) (hp : p ∈ W) : c * Real.exp (-a*‖p‖) ≤ G₀ p := by
    have hℓp : |ℓ p.1| ≤ L :=
      (by simpa [Real.norm_eq_abs] using hL₀ p.1 (Ioo_subset_Icc_self hp.1) : |ℓ p.1| ≤ L₀)
        |>.trans (le_max_right _ _)
    have hInt : Integrable (fun z : QuantitativePaper.Field m =>
        G (p.1,p.2+ℓ p.1 • A z)) (stdGaussian (QuantitativePaper.Field m)) :=
      integrable_exp_finiteStateGaussian_lipschitz (F p.1) (hLip p.1) (ℓ p.1 • A) p.2 a
    rw [show G₀ p = _ from rfl, show c * Real.exp (-a*‖p‖) =
        Real.exp (-a*C-a*‖p‖) * (∫ z : QuantitativePaper.Field m,
          Real.exp (-K*‖z‖) ∂stdGaussian (QuantitativePaper.Field m)) by
      rw [show -a*C-a*‖p‖ = (-a*C)+(-a*‖p‖) by ring, Real.exp_add]
      dsimp [c]
      ring, ← integral_const_mul]
    apply integral_mono ((integrable_exp_mul_norm_gaussian _ (-K)).const_mul _) hInt
    intro z
    change Real.exp (-a*C-a*‖p‖) * Real.exp (-K*‖z‖) ≤ G (p.1,p.2+ℓ p.1 • A z)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnorm : ‖p.2+ℓ p.1 • A z‖ ≤ ‖p‖ + L*‖A‖*‖z‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (norm_snd_le p) ((mul_le_mul hℓp (A.le_opNorm z) (norm_nonneg _) hL).trans_eq (by ring))
    have hlin' := hlin p.1 (Ioo_subset_Icc_self hp.1) (p.2+ℓ p.1 • A z)
    have hh := (neg_le_neg (hlin'.trans (add_le_add (le_rfl : C ≤ C) hnorm))).trans
      (neg_abs_le (F p.1 (p.2+ℓ p.1 • A z)))
    dsimp [G,f,K]
    nlinarith [mul_le_mul_of_nonneg_left hh ha.le]
  have hpos (p : ℝ × E) (hp : p ∈ W) : 0 < G₀ p :=
    (mul_pos hc (Real.exp_pos _)).trans_le (hlow p hp)
  let U' : ℝ × E → ℝ := fun p => (1/a) * Real.log (G₀ p)
  have hU' : ExponentialSmoothOn U' W := by
    constructor
    · intro p hp
      apply contDiffAt_infty.mpr
      intro n
      exact ((contDiffOn_const.mul ((hG₀ n).1.log (fun y hy => (hpos y hy).ne'))) p hp)
        |>.contDiffAt (hW.mem_nhds hp)
    · intro n
      obtain ⟨hs, C',R',hC',hR',hb⟩ := hG₀ n
      have h₀ : 0 ≤ C' := zero_le_one.trans hC'
      have hlog := log_iteratedFDeriv_exponential_bound G₀ W hW hs C' R' c a h₀ hR' hc ha.le hb hlow
      by_cases hn : n = 0
      · subst n
        let B := |Real.log C'|+|Real.log c|
        let R := R'+a
        refine ⟨(1/a)*(B+R),1,by positivity,zero_le_one,?_⟩
        intro p hp
        have hu : G₀ p ≤ C'*Real.exp (R'*‖p‖) := by
          simpa only [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hpos p hp).le] using hb 0 le_rfl p hp
        have hh := abs_log_le_of_exponential_bounds (G₀ p) C' R' c a ‖p‖
          (zero_lt_one.trans_le hC') hc hR' ha.le (norm_nonneg _) (hlow p hp) hu
        have hR₀ : 0 ≤ R := add_nonneg hR' ha.le
        have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
        simp only [norm_iteratedFDeriv_zero,U',Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/a),one_mul]
        exact (mul_le_mul_of_nonneg_left (hh.trans
          (linear_growth_le_exponential B R ‖p‖ hB hR₀ (norm_nonneg _))) (by positivity)).trans_eq (by ring)
      · obtain ⟨A',R'',hA',hR'',hA⟩ := hlog n (by omega) le_rfl
        refine ⟨(1/a)*A',R'',by positivity,hR'',fun p hp => ?_⟩
        have hl := ((hs.log (fun y hy => (hpos y hy).ne')) p hp).contDiffAt (hW.mem_nhds hp)
        change ‖iteratedFDeriv ℝ n (fun y => (1/a) • Real.log (G₀ y)) p‖ ≤ _
        rw [iteratedFDeriv_const_smul_apply' hl, norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/a)]
        exact (mul_le_mul_of_nonneg_left (hA p hp) (by positivity)).trans_eq (by ring)
  apply hU'.congr
  intro p hp
  filter_upwards with y
  unfold U' finiteStateGaussianStep OverlapPaper.sourceLogAverage
  rw [ite_eq_right ha.ne']
  change (1/a) * Real.log (∫ z : QuantitativePaper.Field m, G (y.1,y.2+ℓ y.1 • A z)
    ∂stdGaussian (QuantitativePaper.Field m)) = _
  simp only [smul_apply]
  ring

end SKUpper.Marked
