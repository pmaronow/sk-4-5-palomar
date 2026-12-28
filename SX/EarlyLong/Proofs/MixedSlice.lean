module
public import SX.EarlyLong.Statements.Mixed
public import LowerWindowScore
public import MovingResidual
public import ShortThermalPath

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set Filter SKUpper SKSharp SKSharp.EL

noncomputable section

private lemma two_le_of_site (s : Site) : 2 ≤ s.D.N := by
  have h1 := s.size
  have h2 := s.hm
  omega

private lemma rho_pos_of_site (s : Site) : 0 < s.D.ρ := s.time.1

private lemma finite_free (s : Site) : IsFiniteMeasure (freeMeasure s.D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite s.D.profile.val s.D.s

private lemma cs_joint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    Measurable (Function.uncurry fun (z : Level) (ω : Path.Point D) => centeredSelf D z ω) :=
  Moving.fluctuation_meas hN hρ

private lemma dir_joint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    Measurable (Function.uncurry fun (z : Level) (ω : Path.Point D) =>
      Thermal.direction D z z ω) :=
  Moving.xi_meas hN hρ

private lemma cs_abs (D : Trial) (z : Level) (ω : Path.Point D) :
    |centeredSelf D z ω| ≤ 1 :=
  Path.centeredSelf_bound D z ω

private lemma dir_abs (D : Trial) (z : Level) (ω : Path.Point D) :
    |Thermal.direction D z z ω| ≤ 2 :=
  Thermal.directionBound D z z ω

private lemma cs_slice (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (z : Level) :
    Measurable (fun ω : Path.Point D => centeredSelf D z ω) :=
  Measurable.of_uncurry_left (cs_joint D hN hρ)

private lemma lfo_joint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (b : Bool) :
    Measurable (Function.uncurry fun (z : Level) (ω : Path.Point D) =>
      longFreshObservation D b z ω) := by
  cases b
  · exact cs_joint D hN hρ
  · exact dir_joint D hN hρ

private lemma lfo_abs (D : Trial) (b : Bool) (z : Level) (ω : Path.Point D) :
    |longFreshObservation D b z ω| ≤ 2 := by
  cases b
  · exact (cs_abs D z ω).trans (by norm_num)
  · exact dir_abs D z ω

private lemma cs_mean_abs (D : Trial) (p : Level) :
    |∫ u, centeredSelf D p u ∂(Path.law D)| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := Path.law D)
    (f := fun u => centeredSelf D p u) (C := 1)
    (Filter.Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]
      exact cs_abs D p u)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

private lemma g_abs (D : Trial) (p : Level) (ω : Path.Point D) :
    |centeredSelf D p ω - ∫ u, centeredSelf D p u ∂(Path.law D)| ≤ 2 := by
  have h1 := cs_abs D p ω
  have h2 := cs_mean_abs D p
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma projected_eq (s : Site) (t : Option Level) (p : Level) :
    projected s t p = project s t
      (fun ω => centeredSelf s.D p ω - ∫ u, centeredSelf s.D p u ∂(Path.law s.D)) := by
  cases t <;> rfl

private lemma project_meas (s : Site) (hN : 2 ≤ s.D.N) (hρ : 0 < s.D.ρ) (u : Option Level)
    {f : Path.Point s.D → ℝ} (hf : Measurable f) : Measurable (project s u f) := by
  cases u with
  | none => exact hf
  | some y =>
    show Measurable ((Path.law s.D)[f | Path.past s.D y])
    exact (stronglyMeasurable_condExp.mono (Path.pastLe hN hρ y)).measurable

private lemma project_abs (s : Site) (u : Option Level) {f : Path.Point s.D → ℝ} {C : ℝ}
    (hf : ∀ ω, |f ω| ≤ C) : ∀ᵐ ω ∂(Path.law s.D), |project s u f ω| ≤ C := by
  cases u with
  | none => exact Filter.Eventually.of_forall hf
  | some y =>
    exact ae_bdd_abs_condExp_of_ae_bdd_abs (R := C) (Filter.Eventually.of_forall hf)

private lemma projected_meas (s : Site) (hN : 2 ≤ s.D.N) (hρ : 0 < s.D.ρ) (t : Option Level)
    (p : Level) : Measurable (projected s t p) := by
  rw [projected_eq]
  exact project_meas s hN hρ t ((cs_slice s.D hN hρ p).sub measurable_const)

private lemma projected_abs (s : Site) (t : Option Level) (p : Level) :
    ∀ᵐ ω ∂(Path.law s.D), |projected s t p ω| ≤ 2 := by
  rw [projected_eq]
  exact project_abs s t (C := 2) (fun ω => g_abs s.D p ω)

private lemma pp_sm (s : Site) (hN : 2 ≤ s.D.N) (hρ : 0 < s.D.ρ) (t : Option Level) (b : Bool)
    (p : Level) : StronglyMeasurable (fun z : Level => pathPair s t b p z) := by
  have hm : Measurable (Function.uncurry fun (z : Level) (ω : Path.Point s.D) =>
      projected s t p ω * longFreshObservation s.D b z ω) :=
    ((projected_meas s hN hρ t p).comp measurable_snd).mul (lfo_joint s.D hN hρ b)
  exact MeasureTheory.StronglyMeasurable.integral_prod_right (ν := Path.law s.D)
    hm.stronglyMeasurable

private lemma pp_abs (s : Site) (t : Option Level) (b : Bool) (p z : Level) :
    |pathPair s t b p z| ≤ 4 := by
  have hae : ∀ᵐ ω ∂(Path.law s.D),
      ‖projected s t p ω * longFreshObservation s.D b z ω‖ ≤ 4 := by
    filter_upwards [projected_abs s t p] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    have h := mul_le_mul hω (lfo_abs s.D b z ω) (abs_nonneg _) (by norm_num)
    linarith
  have h := norm_integral_le_of_norm_le_const
    (f := fun ω => projected s t p ω * longFreshObservation s.D b z ω) hae
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

private lemma mul_int (s : Site) {a g : Level → ℝ} (ham : Measurable a)
    (ha1 : ∀ z, |a z| ≤ 1) (hg : StronglyMeasurable g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z => a z * g z) (freeMeasure s.D) := by
  have := finite_free s
  refine Integrable.of_bound (ham.aestronglyMeasurable.mul hg.aestronglyMeasurable) (1 * C) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (ha1 z) (hC z) (abs_nonneg _) zero_le_one

private lemma fam_sm (s : Site) {R : Path.Point s.D → ℝ} (hR : Measurable R)
    {G : Level → Path.Point s.D → ℝ} (hG : Measurable (Function.uncurry G)) :
    StronglyMeasurable (fun z : Level => ∫ ω, R ω * G z ω ∂(Path.law s.D)) := by
  have hm : Measurable (Function.uncurry fun (z : Level) (ω : Path.Point s.D) =>
      R ω * G z ω) :=
    (hR.comp measurable_snd).mul hG
  exact MeasureTheory.StronglyMeasurable.integral_prod_right (ν := Path.law s.D)
    hm.stronglyMeasurable

private lemma fam_abs (s : Site) {R : Path.Point s.D → ℝ}
    (hRb : ∀ᵐ ω ∂(Path.law s.D), |R ω| ≤ 2) {G : Level → Path.Point s.D → ℝ} {K : ℝ}
    (hG : ∀ z ω, |G z ω| ≤ K) (z : Level) :
    |∫ ω, R ω * G z ω ∂(Path.law s.D)| ≤ 2 * K := by
  have hae : ∀ᵐ ω ∂(Path.law s.D), ‖R ω * G z ω‖ ≤ 2 * K := by
    filter_upwards [hRb] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hω (hG z ω) (abs_nonneg _) (by norm_num)
  have h := norm_integral_le_of_norm_le_const
    (f := fun ω => R ω * G z ω) hae
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

private lemma resid_meas (s : Site) (w : Cut) (p : Level) (hN : 2 ≤ s.D.N) (hρ : 0 < s.D.ρ) :
    Measurable (Cut.residual s w p) := by
  cases w with
  | pivot => exact measurable_const
  | fresh => exact Thermal.directionMeasurable hN hρ p p
  | fixed u => exact project_meas s hN hρ u (Thermal.directionMeasurable hN hρ p p)

private lemma resid_abs (s : Site) (w : Cut) (p : Level) :
    ∀ᵐ ω ∂(Path.law s.D), |Cut.residual s w p ω| ≤ 2 := by
  cases w with
  | pivot =>
    refine Filter.Eventually.of_forall fun ω => ?_
    show |(0:ℝ)| ≤ 2
    norm_num
  | fresh => exact Filter.Eventually.of_forall fun ω => Thermal.directionBound s.D p p ω
  | fixed u =>
    have hf : ∀ ω, |Thermal.direction s.D p p ω| ≤ 2 := fun ω => Thermal.directionBound s.D p p ω
    exact project_abs s u hf

public theorem MixedSlice : SKSharp.EL.MixedSliceStatement := by
  intro s w p a hw hid
  obtain ⟨ham, ha1, -⟩ := hw
  have hN := two_le_of_site s
  have hρ := rho_pos_of_site s
  have := finite_free s
  unfold ResidualIdentity at hid
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mul_int s ham ha1 (pp_sm s hN hρ _ false p) (fun z => pp_abs s _ false p z)
  · cases w with
    | pivot =>
      exact mul_int s ham ha1 (pp_sm s hN hρ _ true p) (fun z => pp_abs s _ true p z)
    | fresh =>
      have h0 : (fun z => a z * Cut.second s .fresh p z) = fun _ => 0 := by
        funext z
        simp [Cut.second]
      rw [h0]
      exact integrable_zero _ _ _
    | fixed u =>
      exact mul_int s ham ha1 (pp_sm s hN hρ _ true p) (fun z => pp_abs s _ true p z)
  · exact mul_int s ham ha1 (fam_sm s (resid_meas s w p hN hρ) (cs_joint s.D hN hρ))
      (fun z => fam_abs s (resid_abs s w p) (fun z ω => cs_abs s.D z ω) z)
  · cases w with
    | pivot =>
      have h0 : ∀ z, Cut.difference s .pivot p z = 0 := fun z => hid z
      have hfun : (fun z => a z * Cut.difference s .pivot p z) = fun _ => 0 :=
        funext fun z => by rw [h0 z, mul_zero]
      rw [hfun]
      exact integrable_zero _ _ _
    | fresh =>
      have h0 : ∀ z, Cut.difference s .fresh p z = 0 := fun z => hid z
      have hfun : (fun z => a z * Cut.difference s .fresh p z) = fun _ => 0 :=
        funext fun z => by rw [h0 z, mul_zero]
      rw [hfun]
      exact integrable_zero _ _ _
    | fixed u =>
      have hd : ∀ z, Cut.difference s (.fixed u) p z =
          ∫ ω, Cut.residual s (.fixed u) p ω * Thermal.longitudinalResidual s.D z ω
            ∂(Path.law s.D) := fun z => hid z
      have hfun : (fun z => a z * Cut.difference s (.fixed u) p z) =
          fun z => a z * ∫ ω, Cut.residual s (.fixed u) p ω *
            Thermal.longitudinalResidual s.D z ω ∂(Path.law s.D) :=
        funext fun z => by rw [hd z]
      rw [hfun]
      exact mul_int s ham ha1
        (fam_sm s (resid_meas s (.fixed u) p hN hρ) (dir_joint s.D hN hρ))
        (fun z => fam_abs s (resid_abs s (.fixed u) p) (fun z ω => dir_abs s.D z ω) z)
  · have hR := resid_meas s w p hN hρ
    have hRb := resid_abs s w p
    have hF : Measurable (Function.uncurry fun (z : Level) (ω : Path.Point s.D) =>
        a z * (Cut.residual s w p ω * centeredSelf s.D z ω)) :=
      (ham.comp measurable_fst).mul ((hR.comp measurable_snd).mul (cs_joint s.D hN hρ))
    have hset : MeasurableSet {q : Level × Path.Point s.D |
        ‖Function.uncurry (fun (z : Level) (ω : Path.Point s.D) =>
          a z * (Cut.residual s w p ω * centeredSelf s.D z ω)) q‖ ≤ 2} :=
      measurableSet_le hF.norm measurable_const
    have hae : ∀ᵐ q ∂((freeMeasure s.D).prod (Path.law s.D)),
        ‖Function.uncurry (fun (z : Level) (ω : Path.Point s.D) =>
          a z * (Cut.residual s w p ω * centeredSelf s.D z ω)) q‖ ≤ 2 := by
      refine (Measure.ae_prod_iff_ae_ae hset).2 (Filter.Eventually.of_forall fun z => ?_)
      filter_upwards [hRb] with ω hω
      show ‖a z * (Cut.residual s w p ω * centeredSelf s.D z ω)‖ ≤ 2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := ha1 z
      have h2 := cs_abs s.D z ω
      have h3 : |Cut.residual s w p ω| * |centeredSelf s.D z ω| ≤ 2 * 1 :=
        mul_le_mul hω h2 (abs_nonneg _) (by norm_num)
      have h4 : |a z| * (|Cut.residual s w p ω| * |centeredSelf s.D z ω|) ≤ 1 * (2 * 1) :=
        mul_le_mul h1 h3 (by positivity) (by norm_num)
      linarith
    have hint := Integrable.of_bound hF.aestronglyMeasurable 2 hae
    have hL : ∀ z, a z * Cut.cross s w p z = ∫ ω, a z * (Cut.residual s w p ω *
        centeredSelf s.D z ω) ∂(Path.law s.D) := fun z => by
      rw [Cut.cross, integral_const_mul]
    calc ∫ z, a z * Cut.cross s w p z ∂(freeMeasure s.D)
        = ∫ z, ∫ ω, a z * (Cut.residual s w p ω * centeredSelf s.D z ω)
            ∂(Path.law s.D) ∂(freeMeasure s.D) :=
          integral_congr_ae (Filter.Eventually.of_forall hL)
      _ = ∫ ω, ∫ z, a z * (Cut.residual s w p ω * centeredSelf s.D z ω)
            ∂(freeMeasure s.D) ∂(Path.law s.D) := integral_integral_swap hint
      _ = ∫ ω, Cut.residual s w p ω * prefixIntegral s a ω ∂(Path.law s.D) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
          show ∫ z, a z * (Cut.residual s w p ω * centeredSelf s.D z ω) ∂(freeMeasure s.D) =
            Cut.residual s w p ω * prefixIntegral s a ω
          rw [prefixIntegral, ← integral_const_mul]
          congr 1
          funext z
          ring

end

end SKSharp.EarlyLong.Proofs
