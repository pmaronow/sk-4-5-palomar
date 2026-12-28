module
public import Maximum
public import Prefix

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper SKUpper
open scoped InnerProductSpace
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private abbrev level (z : ℝ) : Level := projIcc 0 1 zero_le_one z

def traceRate (D : Trial) (q : Level) (ω : Path.Point D) : ℝ :=
  fieldSpeed D.β D.ρ / (D.N : ℝ) * (spinHessian D q ω.1 * spinHessian D q ω.1).trace

def traceIntegral (D : Trial) (a b : ℝ) (ω : Path.Point D) : ℝ :=
  ∫ z in a..b, traceRate D (projIcc 0 1 zero_le_one z) ω

private theorem traceRate_eq_energy (D : Trial) (q : Level) (ω : Path.Point D) :
    traceRate D q ω = fieldSpeed D.β D.ρ / (D.N : ℝ) *
      vectorMeasureHessianEnergy D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1 := by
  unfold traceRate spinHessian
  rw [vectorMeasureHessianMatrix_trace_square]
  rfl

private theorem rateCoefficient_nonneg (D : Trial) : 0 ≤ fieldSpeed D.β D.ρ / (D.N : ℝ) :=
  div_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (Nat.cast_nonneg _)

theorem traceRate_bounds (D : Trial) (q : Level) (ω : Path.Point D) :
    traceRate D q ω ∈ Icc (0:ℝ) (fieldSpeed D.β D.ρ/(D.N : ℝ)*(D.N : ℝ)^3) := by
  rw [traceRate_eq_energy]
  have h := vectorMeasureHessianEnergy_nonneg_le D.profile.val D.β (oldTime D) (oldTimeBound D) q ω.1
  exact ⟨mul_nonneg (rateCoefficient_nonneg D) h.1,
    mul_le_mul_of_nonneg_left h.2 (rateCoefficient_nonneg D)⟩

theorem traceRate_cont (D : Trial) (ω : Path.Point D) : Continuous (fun q => traceRate D q ω) := by
  simp_rw [traceRate_eq_energy]
  apply continuous_const.mul
  exact continuous_vectorHessianHilbertSquare.comp (continuous_vectorMeasureHessianProcess_path
    D.profile.val D.β (oldTime D) (oldTimeBound D) ω.1)

theorem traceRate_past (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    Measurable[Path.past D q] (traceRate D q) := by
  have hH := (adapted_vectorMeasureHessianProcess (n := D.N) D.profile.val D.β
    (oldTime D) (oldTimeBound D) q)
  have hbare : Measurable[brownianPast D q] (fun ω : Sample D => traceRate D q ω) := by
    simp only [traceRate_eq_energy]
    exact (measurable_const.mul ((continuous_vectorHessianHilbertSquare (n := D.N)).measurable.comp hH)).comp
      (comap_measurable Prod.fst)
  have hraw := (native.spin.1 D hN ht).1
  have hmono : Monotone (brownianPast D) := fun _ _ h =>
    MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono h))
  have h : brownianPast D q ≤ Path.past D q := by
    unfold Path.past augmentedPast
    split_ifs
    · exact le_sup_of_le_left ((hraw q).ge)
    · exact le_iInf fun r => le_sup_of_le_left ((hmono r.2.le).trans ((hraw r.val).ge))
  exact hbare.mono h le_rfl

private theorem traceIntegral_add (D : Trial) (a b c : ℝ) (ω : Path.Point D) :
    traceIntegral D a b ω + traceIntegral D b c ω = traceIntegral D a c ω := by
  have hc := (traceRate_cont D ω).comp (show Continuous level from continuous_projIcc)
  exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable a b) (hc.intervalIntegrable b c)

private theorem meas_sample (D : Trial) : Measurable (fun ω : Path.Point D => (show Sample D from ω)) :=
  fun _ h => h.nullMeasurableSet

private theorem traceRate_meas (D : Trial) (q : Level) : Measurable (traceRate D q) := by
  have h : Measurable (fun ω : Sample D => traceRate D q ω) := by
    simp only [traceRate_eq_energy]
    exact measurable_const.mul ((measurable_vectorMeasureHessianEnergy (n := D.N) D.profile.val
      D.β (oldTime D) (oldTimeBound D) q).comp measurable_fst)
  exact h.comp (meas_sample D)

private theorem jointlyMeasurable {Ω : Type*} [MeasurableSpace Ω] {f : ℝ → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun s => f s ω)) (hm : ∀ s, Measurable (f s)) :
    Measurable (fun p : Ω × ℝ => f p.2 p.1) := by
  have h : Measurable (Function.uncurry f) := measurable_uncurry_of_continuous_of_measurable hc hm
  exact h.comp measurable_swap

private theorem traceRate_joint_meas (D : Trial) :
    Measurable (fun p : Path.Point D × ℝ => traceRate D (level p.2) p.1) :=
  jointlyMeasurable (fun ω => (traceRate_cont D ω).comp (show Continuous level from continuous_projIcc))
    (fun q => traceRate_meas D (level q))

private theorem measurable_accum {Ω : Type*} [MeasurableSpace Ω] {j : Ω × ℝ → ℝ}
    (hj : Measurable j) (hc : ∀ ω, Continuous (fun z => j (ω,z))) (a : ℝ) :
    Measurable (fun p : Ω × ℝ => ∫ z in a..p.2, j (p.1,z)) := by
  let f := fun p : (Ω × ℝ) × ℝ => j (p.1.1,p.2)
  let A := {p : (Ω × ℝ) × ℝ | a < p.2 ∧ p.2 ≤ p.1.2}
  let B := {p : (Ω × ℝ) × ℝ | p.1.2 < p.2 ∧ p.2 ≤ a}
  let g := A.indicator f - B.indicator f
  have hf : Measurable f := hj.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have hB : MeasurableSet B := (measurableSet_lt measurable_fst.snd measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)
  have hg : Measurable g := (hf.indicator hA).sub (hf.indicator hB)
  have hEq : (fun p : Ω × ℝ => ∫ z in a..p.2, j (p.1,z)) = fun p => ∫ z, g (p,z) := by
    funext p
    have hi := (hc p.1).intervalIntegrable (μ := volume) a p.2
    unfold intervalIntegral
    rw [← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc,
      ← integral_sub (hi.1.integrable_indicator measurableSet_Ioc)
        (hi.2.integrable_indicator measurableSet_Ioc)]
    rfl
  rw [hEq]
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

private theorem traceIntegral_joint_meas (D : Trial) (a : ℝ) :
    Measurable (fun p : Path.Point D × ℝ => traceIntegral D a p.2 p.1) :=
  measurable_accum (traceRate_joint_meas D)
    (fun ω => (traceRate_cont D ω).comp (show Continuous level from continuous_projIcc)) a

def rateBound (D : Trial) : ℝ :=
  fieldSpeed D.β D.ρ/(D.N : ℝ)*(D.N : ℝ)^3

private theorem rateBound_nonneg (D : Trial) : 0 ≤ rateBound D :=
  mul_nonneg (rateCoefficient_nonneg D) (by positivity)

theorem traceIntegral_bounds (D : Trial) {a b : ℝ} (hab : a ≤ b) (ω : Path.Point D) :
    traceIntegral D a b ω ∈ Icc (0:ℝ) (rateBound D*(b-a)) := by
  have hc := (traceRate_cont D ω).comp (show Continuous level from continuous_projIcc)
  have hh (z : ℝ) : traceRate D (level z) ω ∈ Icc (0:ℝ) (rateBound D) :=
    traceRate_bounds D _ _
  refine ⟨intervalIntegral.integral_nonneg (μ := volume) hab (fun z _ => (hh z).1),?_⟩
  change (∫ z in a..b, traceRate D (level z) ω) ≤ _
  exact (intervalIntegral.integral_mono_on hab (hc.intervalIntegrable a b) intervalIntegrable_const
    (fun z _ => (hh z).2)).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul,mul_comm])

theorem traceIntegral_meas (D : Trial) (a b : ℝ) :
    Measurable (traceIntegral D a b) := by
  let f : Path.Point D → Path.Point D × ℝ := fun ω => (ω,b)
  have hf : Measurable f := measurable_id.prodMk measurable_const
  have h : Measurable ((fun p : Path.Point D × ℝ => traceIntegral D a p.2 p.1) ∘ f) :=
    (traceIntegral_joint_meas D a).comp hf
  simpa only [Function.comp_def, f] using h

theorem traceIntegral_int (D : Trial) {a b : ℝ} (hab : a ≤ b) :
    Integrable (traceIntegral D a b) (Path.law D) := by
  apply Integrable.of_bound (traceIntegral_meas D a b).aestronglyMeasurable (rateBound D*(b-a))
  exact .of_forall fun ω => by
    rw [Real.norm_of_nonneg (traceIntegral_bounds D hab ω).1]
    exact (traceIntegral_bounds D hab ω).2

private theorem finiteMartingaleSum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {F : Filtration Level (inferInstance : MeasurableSpace Ω)}
    {X : ι → Level → Ω → ℝ} (h : ∀ i, Martingale (X i) F P) :
    Martingale (fun q ω => ∑ i, X i q ω) F P := by
  classical
  have H (s : Finset ι) : Martingale (∑ i ∈ s, X i) F P := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using martingale_zero ℝ F P
    | @insert i s hi hs => rw [Finset.sum_insert hi]; exact (h i).add hs
  have he : (∑ i, X i) = (fun q ω => ∑ i, X i q ω) := by
    funext q ω
    rw [Finset.sum_apply,Finset.sum_apply]
  rw [← he]
  exact H Finset.univ

private theorem normSq_coord (D : Trial) (q : Level) (ω : Path.Point D) :
    ‖Path.x D q ω‖^2 = ∑ i : Fin D.N, (spinMean D q ω.1 i)^2 / (D.N : ℝ) := by
  change ‖(Real.sqrt (D.N:ℝ))⁻¹ • spinMean D q ω.1‖^2 = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [div_eq_mul_inv,mul_comm]

private theorem traceComp_martingale (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) :
    ∃ F : Filtration Level (inferInstance : MeasurableSpace (Path.Point D)),
      (∀ q, F q = Path.past D q) ∧ Martingale (Path.x D) F (Path.law D) ∧
      Martingale (fun q ω => ‖Path.x D q ω‖^2-traceIntegral D 0 q ω) F (Path.law D) := by
  obtain ⟨F,hF,_,_,_,hX,_,hcomp⟩ := native.spin.2.2.2 D hN ht
  refine ⟨F,hF,hX.smul (Real.sqrt D.N)⁻¹,?_⟩
  have H := finiteMartingaleSum (fun i => hcomp i i)
  convert H using 1
  funext q ω
  simp only [traceIntegral,traceRate,Matrix.trace,Matrix.diag,Finset.sum_sub_distrib,
    Finset.mul_sum,← pow_two,normSq_coord]
  rw [intervalIntegral.integral_finsetSum]
  intro i _
  have hH := ((native.spin.2.1 D hN ht).2.1 ω).comp
    (show Continuous level from continuous_projIcc)
  simpa only [pow_two] using
    (show Continuous (fun z : ℝ => fieldSpeed D.β D.ρ/(D.N : ℝ)*
      (spinHessian D (level z) ω.1*spinHessian D (level z) ω.1) i i) by fun_prop).intervalIntegrable
        (μ := volume) 0 (q:ℝ)

private theorem traceIntegral_past (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {a b : Level} (hab : a ≤ b) : Measurable[Path.past D b] (traceIntegral D a b) := by
  obtain ⟨F,hF,hX,hQ⟩ := traceComp_martingale D hN ht
  have hJ (q : Level) : StronglyMeasurable[F q] (traceIntegral D 0 q) := by
    have hh := ((hX.stronglyMeasurable q).norm.pow 2).sub (hQ.stronglyMeasurable q)
    convert hh using 1
    funext ω
    simp only [Pi.sub_apply,Pi.pow_apply,sub_sub_cancel]
  rw [← hF b]
  have he : traceIntegral D a b = (fun ω => traceIntegral D 0 b ω - traceIntegral D 0 a ω) := by
    funext ω
    linarith only [traceIntegral_add D 0 a b ω]
  rw [he]
  exact ((hJ b).sub ((hJ a).mono (F.mono hab))).measurable

theorem conditional_traceBracket (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {a b : Level} (hab : a ≤ b) :
    (Path.law D)[(fun ω => ‖Path.x D b ω-Path.x D a ω‖^2) | Path.past D a] =ᵐ[Path.law D]
      (Path.law D)[traceIntegral D a b | Path.past D a] := by
  obtain ⟨F,hF,hX,hComp⟩ := traceComp_martingale D hN ht
  rw [← hF a]
  let P := Path.law D
  let Q := fun q : Level => fun ω => ‖Path.x D q ω‖^2
  let J := fun q : Level => traceIntegral D 0 q
  let L := fun ω => ⟪Path.x D a ω,Path.x D b ω⟫_ℝ
  have hQi (q : Level) : Integrable (Q q) P := by
    have hm : StronglyMeasurable (Q q) := ((hX.stronglyMeasurable q).mono (F.le q)).norm.pow 2
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact .of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg _) (Path.meanNorm D q ω)
  have hJi (q : Level) : Integrable (J q) P := traceIntegral_int D q.property.1
  have hLi : Integrable L P := by
    apply Integrable.of_bound (((Path.xMeas hN ht a).inner (𝕜 := ℝ)
      (Path.xMeas hN ht b)).aestronglyMeasurable) 1
    exact .of_forall fun ω => (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (Path.meanNorm D a ω) (Path.meanNorm D b ω) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
  have hCL : P[L | F a] =ᵐ[P] Q a := by
    have hLin := FourPapersCommon.condExp_bounded_random_linear (P := P) (F a) (F.le a)
      (fun i : Fin D.N => fun ω => Path.x D a ω i) (fun i => fun ω => Path.x D b ω i)
      (fun i => (EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hX.stronglyMeasurable a))
      (fun i => (EuclideanSpace.proj i).continuous.measurable.comp (Path.xMeas hN ht b))
      1 zero_le_one
      (fun i ω => (PiLp.norm_apply_le _ i).trans (Path.meanNorm D a ω))
      (fun i ω => (PiLp.norm_apply_le _ i).trans (Path.meanNorm D b ω))
    have hProj (i : Fin D.N) : P[(fun ω => Path.x D b ω i) | F a] =ᵐ[P]
        (fun ω => Path.x D a ω i) := by
      have hh := (EuclideanSpace.proj i).comp_condExp_comm (m := F a) (μ := P) (hX.integrable b)
      exact hh.symm.trans ((hX.condExp_ae_eq hab).fun_comp (EuclideanSpace.proj i))
    have he : L = fun ω => ∑ i : Fin D.N, Path.x D a ω i * Path.x D b ω i := by
      funext ω
      simp only [L,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
    rw [he]
    filter_upwards [hLin,ae_all_iff.mpr hProj] with ω hω hP
    rw [hω]
    simp only [Q,hP,← pow_two]
    exact (EuclideanSpace.real_norm_sq_eq _).symm
  have hQa : StronglyMeasurable[F a] (Q a) := (hX.stronglyMeasurable a).norm.pow 2
  have hJa : StronglyMeasurable[F a] (J a) := by
    have hh := hQa.sub (hComp.stronglyMeasurable a)
    convert hh using 1
    funext ω
    simp only [Q,J,Pi.sub_apply,sub_sub_cancel]
  have hEQ : (fun ω => ‖Path.x D b ω-Path.x D a ω‖^2) = Q b - (2:ℝ) • L + Q a := by
    funext ω
    simp only [Q,L,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,norm_sub_sq_real]
    rw [real_inner_comm]
  have hEJ : traceIntegral D a b = J b - J a := by
    funext ω
    have hh := traceIntegral_add D 0 a b ω
    change J a ω + traceIntegral D a b ω = J b ω at hh
    change traceIntegral D a b ω = J b ω-J a ω
    linarith only [hh]
  rw [hEQ,hEJ]
  have hsub := condExp_sub (hQi b) (hJi b) (F a)
  have hcomp := hComp.condExp_ae_eq hab
  change P[Q b-J b | F a] =ᵐ[P] Q a-J a at hcomp
  have hdiff : P[Q b | F a]-P[J b | F a] =ᵐ[P] Q a-J a := hsub.symm.trans hcomp
  have hL2 : Integrable ((2:ℝ) • L) P := hLi.const_mul 2
  filter_upwards [hdiff, hCL, condExp_smul (μ := P) (2:ℝ) L (F a),
    condExp_sub (hQi b) hL2 (F a),
    condExp_add ((hQi b).sub hL2) (hQi a) (F a),
    condExp_sub (hJi b) (hJi a) (F a)] with ω h_diff h_cross h_scale h_sub h_add h_j
  change P[Q b-(2:ℝ) • L+Q a | F a] ω = P[J b-J a | F a] ω
  rw [h_add,h_j]
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [h_sub]
  simp only [Pi.sub_apply]
  rw [h_scale,condExp_of_stronglyMeasurable (F.le a) hQa (hQi a),
    condExp_of_stronglyMeasurable (F.le a) hJa (hJi a)]
  simp only [Pi.smul_apply,smul_eq_mul,h_cross]
  simp only [Pi.sub_apply] at h_diff
  linarith only [h_diff]

private theorem displacement_bounded (D : Trial) {a b : Level} (hab : a ≤ b)
    (ω : Path.Point D) : Path.disp D a b ω ∈ Icc (0:ℝ) 4 := by
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  let _ : Nonempty (Icc a b) := ⟨i⟩
  refine ⟨(sq_nonneg _).trans (Path.leDisp D ω i),ciSup_le fun z => ?_⟩
  have hn : ‖Path.x D z.val ω - Path.x D a ω‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [Path.meanNorm D z.val ω,Path.meanNorm D a ω])
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by norm_num)

private theorem prefixSign {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {w f R : Ω → ℝ} (hw : StronglyMeasurable[m] w) {C : ℝ}
    (hwC : ∀ ω, ‖w ω‖ ≤ C) (hwn : ∀ ω, 0 ≤ w ω)
    (hf : Integrable f P) (hR : Integrable R P) (he : P[f | m] ≤ᵐ[P] P[R | m]) :
    (∫ ω, w ω*(f ω-R ω) ∂P) ≤ 0 := by
  have hwi := (hw.mono hm).aestronglyMeasurable (μ := P)
  have hbd : ∀ᵐ ω ∂P, ‖w ω‖ ≤ C := .of_forall hwC
  have hF : Integrable (w*f) P := hf.bdd_mul hwi hbd
  have hS : Integrable (w*R) P := hR.bdd_mul hwi hbd
  have hCEf : Integrable (w * P[f | m]) P := integrable_condExp.bdd_mul hwi hbd
  have hCER : Integrable (w * P[R | m]) P := integrable_condExp.bdd_mul hwi hbd
  have eF : (∫ ω, w ω*f ω ∂P) = ∫ ω, w ω*P[f | m] ω ∂P := by
    rw [show (fun ω => w ω*f ω) = w*f by rfl, ← integral_condExp hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hw hF hf)
  have eR : (∫ ω, w ω*R ω ∂P) = ∫ ω, w ω*P[R | m] ω ∂P := by
    rw [show (fun ω => w ω*R ω) = w*R by rfl, ← integral_condExp hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hw hS hR)
  have hl : (∫ ω, w ω*P[f | m] ω ∂P) ≤ ∫ ω, w ω*P[R | m] ω ∂P :=
    integral_mono_ae hCEf hCER (he.mono fun ω hω => mul_le_mul_of_nonneg_left hω (hwn ω))
  simp_rw [mul_sub]
  change (∫ ω, (w*f) ω - (w*R) ω ∂P) ≤ 0
  rw [integral_sub hF hS]
  change (∫ ω, w ω*f ω ∂P)-(∫ ω, w ω*R ω ∂P) ≤ 0
  rw [eF,eR]
  exact sub_nonpos.mpr hl

private theorem squared_triangle {E : Type*} [SeminormedAddCommGroup E] (v w u : E) :
    ‖v-w‖^2 ≤ 2*(‖v-u‖^2+‖w-u‖^2) := by
  have ht : ‖v-w‖ ≤ ‖v-u‖+‖w-u‖ := by
    calc
      ‖v-w‖ = ‖(v-u)-(w-u)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have hp := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith only [hp,sq_nonneg (‖v-u‖-‖w-u‖)]

private theorem conditional_trace_le_displacement (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {a q b : Level} (haq : a ≤ q) (hqb : q ≤ b) :
    (Path.law D)[traceIntegral D q b | Path.past D q] ≤ᵐ[Path.law D]
      (Path.law D)[(4:ℝ) • Path.disp D a b | Path.past D q] := by
  let P := Path.law D
  let R : Path.Point D → ℝ := Path.disp D a b
  let f : Path.Point D → ℝ := fun ω => ‖Path.x D b ω-Path.x D q ω‖^2
  have hab := haq.trans hqb
  have hmR : Measurable R := Path.dispMeas hN ht hab
  have hR : Integrable R P := Integrable.of_bound hmR.aestronglyMeasurable 4 <|
    .of_forall fun ω => by
      have h := displacement_bounded D hab ω
      rw [Real.norm_of_nonneg h.1]
      exact h.2
  have hfm : Measurable f :=
    (((Path.xMeas hN ht b).sub (Path.xMeas hN ht q)).norm.pow_const 2)
  have hf : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 4 <|
    .of_forall fun ω => by
      change ‖‖Path.x D b ω-Path.x D q ω‖^2‖ ≤ 4
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h : ‖Path.x D b ω-Path.x D q ω‖ ≤ 2 := (norm_sub_le _ _).trans
        (by linarith only [Path.meanNorm D b ω,Path.meanNorm D q ω])
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
  have hbound : f ≤ᵐ[P] (4:ℝ) • R := .of_forall fun ω => by
    have h₁ : ‖Path.x D q ω-Path.x D a ω‖^2 ≤ R ω :=
      Path.leDisp D ω (⟨q,haq,hqb⟩ : Icc a b)
    have h₂ : ‖Path.x D b ω-Path.x D a ω‖^2 ≤ R ω :=
      Path.leDisp D ω (⟨b,hab,le_rfl⟩ : Icc a b)
    change ‖Path.x D b ω-Path.x D q ω‖^2 ≤ 4*R ω
    exact (squared_triangle _ _ (Path.x D a ω)).trans (by linarith only [h₁,h₂])
  have hCE : P[f | Path.past D q] ≤ᵐ[P] P[(4:ℝ) • R | Path.past D q] :=
    condExp_mono hf (hR.const_mul 4) hbound
  have hbr : P[f | Path.past D q] =ᵐ[P] P[traceIntegral D q b | Path.past D q] :=
    conditional_traceBracket D hN ht hqb
  filter_upwards [hCE,hbr] with ω h1 h2
  exact h2 ▸ h1

theorem traceMoment (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {a b : Level} (hab : a ≤ b) (m : ℕ) :
    lpNorm (traceIntegral D a b) ((m+2 : ℕ) : ENNReal) (Path.law D) ≤
      4*((m:ℝ)+2)*lpNorm (Path.disp D a b) ((m+2 : ℕ) : ENNReal) (Path.law D) := by
  let P := Path.law D
  let J := fun (ω : Path.Point D) s => traceIntegral D a s ω
  let V := fun (ω : Path.Point D) s => traceRate D (level s) ω
  let R : Path.Point D → ℝ := (4:ℝ) • Path.disp D a b
  let C := rateBound D
  let B := C*((b:ℝ)-a)
  let K := ((m:ℝ)+1)*B^m*C
  have hC : 0 ≤ C := rateBound_nonneg D
  have hB : 0 ≤ B := mul_nonneg hC (sub_nonneg.mpr hab)
  have hK : 0 ≤ K := by positivity
  have hRm : Measurable R := measurable_const.mul (Path.dispMeas hN ht hab)
  have hR0 (ω : Path.Point D) : R ω ∈ Icc (0:ℝ) 16 := by
    change 4 * Path.disp D a b ω ∈ Icc (0:ℝ) 16
    constructor <;> linarith only [(displacement_bounded D hab ω).1,
      (displacement_bounded D hab ω).2]
  have hJ0 {z : ℝ} (hz : z ∈ Icc (a:ℝ) (b:ℝ)) (ω : Path.Point D) :
      J ω z ∈ Icc (0:ℝ) B := ⟨(traceIntegral_bounds D hz.1 ω).1,
    (traceIntegral_bounds D hz.1 ω).2.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 _) hC)⟩
  have hV0 (ω : Path.Point D) (z : ℝ) : V ω z ∈ Icc (0:ℝ) C := traceRate_bounds D _ _
  let w := fun (ω : Path.Point D) (z : ℝ) => ((m:ℝ)+1)*(J ω z)^m*V ω z
  have hw0 {z : ℝ} (hz : z ∈ Icc (a:ℝ) (b:ℝ)) (ω : Path.Point D) :
      w ω z ∈ Icc (0:ℝ) K := by
    have h1 := (hJ0 hz ω).1
    have h2 := (hV0 ω z).1
    unfold w K
    exact ⟨by positivity,mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 (hJ0 hz ω).2 _) (by positivity))
      (hV0 ω z).2 h2 (by positivity)⟩
  have hEnd : ∀ᵐ ω ∂P, J ω (a:ℝ) = 0 ∧ 0 ≤ J ω (b:ℝ) ∧ 0 ≤ R ω :=
    .of_forall fun ω => ⟨intervalIntegral.integral_same, (hJ0 ⟨hab, le_rfl⟩ ω).1,(hR0 ω).1⟩
  have hDerivative : ∀ᵐ ω ∂P,
      (∀ z ∈ uIcc (a:ℝ) (b:ℝ), HasDerivAt (J ω) (V ω z) z) ∧
        ContinuousOn (V ω) (uIcc (a:ℝ) (b:ℝ)) :=
    .of_forall fun ω => by
      have hc : Continuous (V ω) :=
        (traceRate_cont D ω).comp (show Continuous level from continuous_projIcc)
      exact ⟨fun z _ => intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt,hc.continuousOn⟩
  let U := fun p : Path.Point D × ℝ =>
    Prefix.charge m (J p.1) (V p.1) (b:ℝ) (R p.1) p.2
  have hUm : Measurable U := by
    unfold U Prefix.charge
    apply Measurable.mul
    · exact (measurable_const.mul ((traceIntegral_joint_meas D a).pow_const m)).mul
        (traceRate_joint_meas D)
    · exact (((traceIntegral_meas D a b).comp measurable_fst).sub
        (traceIntegral_joint_meas D a)).sub (hRm.comp measurable_fst)
  let μ := volume.restrict (Ioc (a:ℝ) (b:ℝ))
  have hUi : Integrable U (P.prod μ) := by
    apply Integrable.of_bound hUm.aestronglyMeasurable (K*(2*B+16))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hUm.norm measurable_const)).mpr
    filter_upwards with ω
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc (a:ℝ) (b:ℝ)))] with z hz
    have hz' : z ∈ Icc (a:ℝ) (b:ℝ) := Ioc_subset_Icc_self hz
    have hb' : (b:ℝ) ∈ Icc (a:ℝ) (b:ℝ) := ⟨hab,le_rfl⟩
    change ‖w ω z*(J ω (b:ℝ)-J ω z-R ω)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (hw0 hz' ω).1]
    refine mul_le_mul (hw0 hz' ω).2 ?_ (norm_nonneg _) hK
    have htri := (norm_sub_le (J ω (b:ℝ)-J ω z) (R ω)).trans
      (add_le_add_left (norm_sub_le _ _) _)
    rw [Real.norm_of_nonneg (hJ0 hb' ω).1,Real.norm_of_nonneg (hJ0 hz' ω).1,
      Real.norm_of_nonneg (hR0 ω).1] at htri
    linarith only [htri,(hJ0 hb' ω).2,(hJ0 hz' ω).2,(hR0 ω).2]
  have hSign (z : ℝ) (hz : z ∈ Ioc (a:ℝ) (b:ℝ)) : (∫ ω, U (ω,z) ∂P) ≤ 0 := by
    let q : Level := ⟨z,a.property.1.trans hz.1.le,hz.2.trans b.property.2⟩
    have haq : a ≤ q := hz.1.le
    have hqb : q ≤ b := hz.2
    have hlevel : level z = q := projIcc_of_mem zero_le_one q.property
    have hwJ : Measurable[Path.past D q] (fun ω => J ω z) :=
      traceIntegral_past D hN ht haq
    have hwM : StronglyMeasurable[Path.past D q] (fun ω => w ω z) := by
      have hV : Measurable[Path.past D q] (traceRate D (level z)) := hlevel ▸ traceRate_past D hN ht q
      exact ((measurable_const.mul (hwJ.pow_const m)).mul hV).stronglyMeasurable
    have he : (fun ω => J ω (b:ℝ)-J ω z) = traceIntegral D q b := by
      funext ω
      have hh := traceIntegral_add D a z b ω
      change traceIntegral D a z ω + traceIntegral D q b ω = traceIntegral D a b ω at hh
      change traceIntegral D a b ω-traceIntegral D a z ω = traceIntegral D q b ω
      linarith only [hh]
    have hμ : Path.past D q ≤ (inferInstance : MeasurableSpace (Path.Point D)) := by
      obtain ⟨F,hF,_,_⟩ := traceComp_martingale D hN ht
      exact (hF q).symm.le.trans (F.le q)
    have hRInt : Integrable R P := Integrable.of_bound hRm.aestronglyMeasurable 16
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (hR0 ω).1]; exact (hR0 ω).2)
    have hs := prefixSign hμ hwM (C := K)
      (fun ω => by
        rw [Real.norm_of_nonneg (hw0 (Ioc_subset_Icc_self hz) ω).1]
        exact (hw0 (Ioc_subset_Icc_self hz) ω).2)
      (fun ω => (hw0 (Ioc_subset_Icc_self hz) ω).1)
      (traceIntegral_int D hqb) hRInt (conditional_trace_le_displacement D hN ht haq hqb)
    rw [← he] at hs
    exact hs
  have hJp : MemLp (fun ω => J ω (b:ℝ)) ((m+2 : ℕ) : ENNReal) P :=
    MemLp.of_bound (traceIntegral_meas D a b).aestronglyMeasurable B (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hJ0 ⟨hab,le_rfl⟩ ω).1]
      exact (hJ0 ⟨hab,le_rfl⟩ ω).2)
  have hRp : MemLp R ((m+2 : ℕ) : ENNReal) P := MemLp.of_bound hRm.aestronglyMeasurable 16
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hR0 ω).1]; exact (hR0 ω).2)
  have h := Prefix.moment m (show (a:ℝ) ≤ b from hab) J V R
    hEnd hDerivative hUi hSign hJp hRp
  rw [show R = (4:ℝ) • Path.disp D a b by rfl,lpNorm_const_smul] at h
  change lpNorm (traceIntegral D a b) ((m+2 : ℕ) : ENNReal) P ≤ _
  simpa only [coe_nnnorm, Real.norm_ofNat, ← mul_assoc, mul_comm ((m:ℝ)+2) 4] using h

end
end SKSharp.Energy
