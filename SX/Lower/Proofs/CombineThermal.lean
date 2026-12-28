module
public import SX.Lower.Statements.Start

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set ProbabilityTheory
open SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.CompactShape SKSharp.Heat.Sites
open SKSharp.Heat.MarkedNames Cavity
open SKSharp.Thermal CompactTree
open SKSharp.LowerFork
open SKSharp.Heat.Placement
open SKSharp.Energy

private theorem integral_side_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) (c : ℝ) (F Z : Ω → ℝ) (G : ι → Ω → ℝ)
    (hF0 : ∀ ω, 0 ≤ F ω) (hZ0 : 0 ≤ᵐ[μ] Z) (hZ : Integrable Z μ)
    (hGZ : ∀ i ∈ s, Integrable (fun ω => G i ω * Z ω) μ)
    (hF : ∀ ω, F ω ≤ c * (1 + ∑ i ∈ s, G i ω)) :
    ∫ ω, F ω * Z ω ∂μ ≤ c * ((∫ ω, Z ω ∂μ) + ∑ i ∈ s, ∫ ω, G i ω * Z ω ∂μ) := by
  have hS : Integrable (fun ω => ∑ i ∈ s, G i ω * Z ω) μ := by
    have := integrable_finsetSum' s hGZ
    convert this using 1
    funext ω
    simp [Finset.sum_apply]
  have hR : Integrable (fun ω => c * (Z ω + ∑ i ∈ s, G i ω * Z ω)) μ :=
    (hZ.add hS).const_mul c
  have key : ∫ ω, c * (Z ω + ∑ i ∈ s, G i ω * Z ω) ∂μ
      = c * ((∫ ω, Z ω ∂μ) + ∑ i ∈ s, ∫ ω, G i ω * Z ω ∂μ) := by
    rw [integral_const_mul, integral_add hZ hS, integral_finsetSum s hGZ]
  rw [← key]
  refine integral_mono_of_nonneg ?_ hR ?_
  · filter_upwards [hZ0] with ω hω
    exact mul_nonneg (hF0 ω) hω
  · filter_upwards [hZ0] with ω hω
    calc F ω * Z ω ≤ c * (1 + ∑ i ∈ s, G i ω) * Z ω := mul_le_mul_of_nonneg_right (hF ω) hω
      _ = c * (Z ω + ∑ i ∈ s, G i ω * Z ω) := by
        rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]

private theorem majorant_finset_sum {T ι : Type*} [MeasurableSpace T] {χ : Measure T}
    (t : Finset ι) (f : ι → T → ℝ) (K : ℝ) (hf : ∀ i ∈ t, SKSharp.Moving.Majorant χ (f i) K) :
    SKSharp.Moving.Majorant χ (fun x => ∑ i ∈ t, f i x) (t.card * K) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, integrable_zero _ _ _, by simp, Filter.Eventually.of_forall fun _ => ?_⟩
    simp
  | @insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h3 := h1.add h2
    have e1 : (fun x => ∑ i ∈ insert a t, f i x) = f a + (fun x => ∑ i ∈ t, f i x) := by
      funext x
      simp [Finset.sum_insert ha]
    have e2 : ((insert a t).card : ℝ) * K = K + (t.card : ℝ) * K := by
      rw [Finset.card_insert_of_notMem ha]
      push_cast
      ring
    rw [e1, e2]
    exact h3

private theorem price_sq_eq (j C : ℕ) : (Sides.price j C) ^ 2 = Sides.price j (2 * C) := by
  unfold Sides.price
  rw [← pow_mul]
  congr 1
  ring

private theorem stage_mono {r u W : ℝ} {d d' : ℕ} (h : Sides.Stage r d u W) (hd : d ≤ d') :
    Sides.Stage r d' u W := by
  rcases h with ⟨h1, h2⟩ | ⟨i, hi, hu, hW⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨i, hi.trans hd, hu, hW⟩

private theorem abs_overlap_le (n : ℕ) (σ τ : Fin n → Bool) :
    |QuantitativePaper.overlap n σ τ| ≤ 1 := by
  unfold QuantitativePaper.overlap
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / n)]
  have hsum : |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i : Fin n, |Paper.spinSign (σ i) * Paper.spinSign (τ i)| = 1 := by
      intro i
      rw [abs_mul, Paper.abs_spinSign, Paper.abs_spinSign, mul_one]
    simp [this]
  calc 1 / (n:ℝ) * |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)|
      ≤ 1 / (n:ℝ) * n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

private theorem measurable_side_avg (D : SKUpper.Trial) {O : Type} (S : Heat.Spine O)
    (G : Heat.Spine.SideOutcome D.N S → ℝ) :
    Measurable (fun ω : Path.Point D => ∫ z, G z ∂S.trialSideKernel D ω) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hm : Measurable (fun ω => ∫ z, G z ∂S.trialSideKernel D ω) :=
    (StronglyMeasurable.integral_kernel (κ := S.trialSideKernel D)
      (measurable_of_finite G).stronglyMeasurable).measurable
  exact hm.comp (Path.measurable_sample D)

open SKSharp.Low in
private theorem word_major {P : Parameters} (X : Sample P) {ι : Type} (t : Finset ι)
    (a : Bool) (j : ℕ) (u : ℝ) (v W : ι → ℝ) (K c : ℝ) (hc : 0 ≤ c)
    (hU : SKSharp.Moving.Majorant X.χ (X.unary a u) K)
    (hO : ∀ i ∈ t, SKSharp.Moving.Majorant X.χ (X.oneCharge a j u (v i) (W i)) K)
    (Fx : ℝ → Path.Point X.D → ℝ) (G : ℝ → ι → Path.Point X.D → ℝ)
    (hF0 : ∀ x ∈ X.region, ∀ ω, 0 ≤ Fx x ω)
    (hFb : ∀ x ∈ X.region, ∀ ω, Fx x ω ≤ c * (1 + ∑ i ∈ t, G x i ω))
    (hZ0 : ∀ x ∈ X.region, 0 ≤ᵐ[Path.law X.D] fun ω => X.thermalForm a (translatedMark u x) ω)
    (hZ : ∀ x ∈ X.region, Integrable (fun ω => X.thermalForm a (translatedMark u x) ω) (Path.law X.D))
    (hGZ : ∀ x ∈ X.region, ∀ i ∈ t,
      Integrable (fun ω => G x i ω * X.thermalForm a (translatedMark u x) ω) (Path.law X.D))
    (htr : ∀ x ∈ X.region, ∀ i ∈ t,
      ∫ ω, G x i ω * X.thermalForm a (translatedMark u x) ω ∂Path.law X.D
        = X.oneCharge a j u (v i) (W i) x) :
    SKSharp.Moving.Majorant X.χ
      (fun x => ∫ ω, Fx x ω * X.thermalForm a (translatedMark u x) ω ∂Path.law X.D)
      (c * (K + (t.card : ℝ) * K)) := by
  have hL : ∀ x ∈ X.region, (∫ ω, Fx x ω * X.thermalForm a (translatedMark u x) ω ∂Path.law X.D)
      ≤ c * (X.unary a u x + ∑ i ∈ t, X.oneCharge a j u (v i) (W i) x) := by
    intro x hx
    have h1 := integral_side_bound (μ := Path.law X.D) t c (Fx x)
      (fun ω => X.thermalForm a (translatedMark u x) ω) (fun i ω => G x i ω)
      (hF0 x hx) (hZ0 x hx) (hZ x hx) (hGZ x hx) (hFb x hx)
    have h2 : ∑ i ∈ t, (∫ ω, G x i ω * X.thermalForm a (translatedMark u x) ω ∂Path.law X.D)
        = ∑ i ∈ t, X.oneCharge a j u (v i) (W i) x :=
      Finset.sum_congr rfl fun i hi => htr x hx i hi
    rw [h2] at h1
    exact h1
  have hsum := majorant_finset_sum t (fun i => X.oneCharge a j u (v i) (W i)) K hO
  have hsc := (hU.add hsum).scale hc
  refine hsc.mono ?_
  have hae : ∀ᵐ x ∂X.χ, x ∈ X.region :=
    ae_restrict_mem (LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
  filter_upwards [hae] with x hx
  exact hL x hx

private theorem price_mono_index {d d' C : ℕ} (h : d ≤ d') : Sides.price d C ≤ Sides.price d' C := by
  unfold Sides.price
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

private theorem one_le_price (d C : ℕ) : 1 ≤ Sides.price d C := by
  unfold Sides.price
  exact one_le_pow₀ (by norm_num)

private theorem env_pow_bound {t Pj m : ℝ} (k : ℕ) (hk : k ≤ 2) (hP : 1 ≤ Pj) (hm : 1 ≤ m)
    (ht : |t| ≤ Pj * m) : |t| ^ k ≤ Pj ^ 2 * m ^ 2 := by
  have hQ : 1 ≤ Pj * m := by nlinarith
  calc |t| ^ k ≤ (Pj * m) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht k
    _ ≤ (Pj * m) ^ 2 := pow_le_pow_right₀ hQ hk
    _ = Pj ^ 2 * m ^ 2 := by ring

open SKSharp.Low in
private theorem pathwise_side {P : Parameters} (X : Sample P) (Cm j : ℕ) (hM : X.Moments Cm)
    (s : History.Word) (hsj : depth s ≤ j) (hj : j ≤ X.d) (e : Bool) (x : ℝ) (hx : x ∈ X.region)
    (k : ℕ) (hk : k ≤ 2) (ω : Path.Point X.D) :
    |jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z| ^ k) ω|
        ≤ (Sides.price j (2 * Cm) * 2 ^ (4 * (j + 1))) *
          (1 + ∑ i : Fin s.length,
            jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω) ∧
    (jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z| ^ k) ω) ^ 2
        ≤ (Sides.price j (2 * Cm) ^ 2 * 2 ^ (4 * (j + 1))) *
          (1 + ∑ i : Fin s.length,
            jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω) := by
  have hlen : s.length ≤ j + 1 := by
    unfold depth at hsj
    omega
  have hB : 0 ≤ Sides.price j (2 * Cm) := zero_le_one.trans (one_le_price _ _)
  have hn : 2 * 2 * (Finset.univ : Finset (Fin s.length)).card ≤ 4 * (j + 1) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  let S := comb (jointPast (X.times s e x).1)
  have henv : ∀ z : Heat.Spine.SideOutcome X.D.N S,
      |(|X.test s x (fun o => readSideName X.D S z (.inl o))| ^ k)| ≤
        Sides.price j (2 * Cm) * ∏ i ∈ (Finset.univ : Finset (Fin s.length)),
          (1 + |X.charge s i x (fun o => readSideName X.D S z (.inl o))|) ^ 2 := by
    intro z
    have hE := hM.envelope s (hsj.trans hj) x hx (fun o => readSideName X.D S z (.inl o))
    have hpos : 0 ≤ ∏ i : Fin s.length, (1 + |X.charge s i x (fun o => readSideName X.D S z (.inl o))|) :=
      Finset.prod_nonneg fun i _ => by positivity
    have h1 := hE.trans (mul_le_mul_of_nonneg_right (price_mono_index hsj) hpos)
    have hm : (1:ℝ) ≤ ∏ i : Fin s.length, (1 + |X.charge s i x (fun o => readSideName X.D S z (.inl o))|) := by
      calc (1:ℝ) = ∏ i : Fin s.length, (1:ℝ) := by simp
        _ ≤ ∏ i : Fin s.length, (1 + |X.charge s i x (fun o => readSideName X.D S z (.inl o))|) := by
          gcongr with i _
          linarith [abs_nonneg (X.charge s i x (fun o => readSideName X.D S z (.inl o)))]
    have h2 := env_pow_bound (t := X.test s x (fun o => readSideName X.D S z (.inl o))) k hk
      (one_le_price _ _) hm h1
    rw [price_sq_eq, ← Finset.prod_pow] at h2
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact h2
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin s.length)),
      (∫ y, |X.charge s i x (fun o => readSideName X.D S y (.inl o))| ^ (4 * (j + 1)) ∂S.trialSideKernel X.D ω)
        ≤ jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω :=
    fun i _ => le_rfl
  obtain ⟨h1, h2⟩ := rawSpine_word_average X.D S ω
    (fun z => |X.test s x (fun o => readSideName X.D S z (.inl o))| ^ k)
    (fun i z => X.charge s i x (fun o => readSideName X.D S z (.inl o)))
    (s := Finset.univ) (n := 4 * (j + 1)) (d := 2) (B := Sides.price j (2 * Cm))
    (g := fun i => jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω)
    hB hn henv hg
  have hH : jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z| ^ k) ω
      = ∫ y, |X.test s x (fun o => readSideName X.D S y (.inl o))| ^ k ∂S.trialSideKernel X.D ω := rfl
  rw [hH]
  exact ⟨h1, h2⟩

private theorem stage_width_pos {r u W : ℝ} {d : ℕ} (h : Sides.Stage r d u W) (hr : 0 < r) :
    0 < W := by
  rcases h with ⟨_, rfl⟩ | ⟨i, _, _, rfl⟩
  · exact hr
  · unfold LowerFork.width
    exact mul_pos hr (by positivity)

open SKSharp.Low in
private theorem abs_charge_le {P : Parameters} (X : Sample P) (s : History.Word)
    (i : Fin s.length) (x : ℝ) (hW : 0 < X.widths s i) (w : JointName s.length → Configuration X.D.N) :
    |X.charge s i x w| ≤ (1 + |expectedSelfOverlap X.D (X.past s x i)|) / X.widths s i := by
  unfold Sample.charge
  rw [abs_div, abs_of_pos hW]
  apply div_le_div_of_nonneg_right _ hW.le
  have h := abs_overlap_le X.D.N (w (some i, false)) (w (some i, true))
  have h2 := abs_sub (QuantitativePaper.overlap X.D.N (w (some i, false)) (w (some i, true)))
    (expectedSelfOverlap X.D (X.past s x i))
  linarith

open SKSharp.Low in
private theorem side_avg_norm_le {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool)
    (x : ℝ) (i : Fin s.length) (n : ℕ) (C : ℝ)
    (hcharge : ∀ w, |X.charge s i x w| ≤ C) (ω : Path.Point X.D) :
    ‖jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ n) ω‖ ≤ C ^ n := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hcharge (fun _ => fun _ => false))
  let _ := forestOutcomeSingleton (S := Configuration X.D.N) (comb (jointPast (X.times s e x).1)).sideShape
  have hmk := (comb (jointPast (X.times s e x).1)).trialSideKernel_markov X.D
  have hprob : IsProbabilityMeasure ((comb (jointPast (X.times s e x).1)).trialSideKernel X.D ω) :=
    IsMarkovKernel.isProbabilityMeasure (κ := (comb (jointPast (X.times s e x).1)).trialSideKernel X.D) ω
  unfold jointSideAverage
  dsimp only
  have hint := norm_integral_le_of_norm_le_const
    (μ := (comb (jointPast (X.times s e x).1)).trialSideKernel X.D ω) (C := C ^ n)
    (f := fun y => |X.charge s i x (fun o => readSideName X.D (comb (jointPast (X.times s e x).1)) y (.inl o))| ^ n)
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcharge _) n)
  simpa using hint

open SKSharp.Low in
private theorem side_integrable {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool)
    (x : ℝ) (i : Fin s.length) (n : ℕ) (C : ℝ) (hcharge : ∀ w, |X.charge s i x w| ≤ C)
    (Z : Path.Point X.D → ℝ) (hZ : Integrable Z (Path.law X.D)) :
    Integrable (fun ω => jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ n) ω * Z ω)
      (Path.law X.D) := by
  have hmeas : AEStronglyMeasurable
      (fun ω => jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ n) ω)
      (Path.law X.D) := by
    have := (comb (jointPast (X.times s e x).1)).trialSideKernel_markov X.D
    exact (measurable_side_avg X.D (comb (jointPast (X.times s e x).1))
      (fun y => |X.charge s i x (fun o => readSideName X.D (comb (jointPast (X.times s e x).1)) y (.inl o))| ^ n)).aestronglyMeasurable
  exact hZ.bdd_mul hmeas (Filter.Eventually.of_forall fun ω => side_avg_norm_le X s e x i n C hcharge ω)

open SKSharp.Low in
private theorem sample_thermal {P : Parameters} (X : Sample P) (Cm Cp : ℕ)
    (hM : X.Moments Cm) (hCh : X.Charts)
    (hPair : ∀ j, j ≤ X.d → ∀ u w, Sides.Stage X.r j u w → ∀ a : Bool,
      SKSharp.Moving.Majorant X.χ (X.unary a u) (Sides.price j Cp * X.r ^ 3) ∧
      ∀ v W, Sides.Stage X.r j v W →
        SKSharp.Moving.Majorant X.χ (X.oneCharge a j u v W) (Sides.price j Cp * X.r ^ 3))
    (hTr : ∀ s : History.Word, depth s ≤ X.d → ∀ e : Bool, ∀ j, j ≤ X.d → ∀ u w,
      Sides.Stage X.r j u w → depth s ≤ j → ∀ (a : Bool) (i : Fin s.length), ∀ x ∈ X.region,
      (∫ ω, jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω *
        X.thermalForm a (translatedMark u x) ω ∂Path.law X.D) =
        X.oneCharge a j u (X.offsets s i) (X.widths s i) x) :
    X.Thermal (2 * Cm + 2 * Cm + 4 + (1 + 4) + Cp) := by
  unfold Sample.Thermal
  intro s hs e j hj u w hu hsj k hk
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have ht : 0 < X.D.ρ := X.ht.1
  have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
  have hlen : s.length ≤ j + 1 := by
    unfold depth at hsj
    omega
  have hstage : ∀ i : Fin s.length, Sides.Stage X.r j (X.offsets s i) (X.widths s i) :=
    fun i => stage_mono ((hCh.stages s hs).1 i) hsj
  have hW : ∀ i : Fin s.length, 0 < X.widths s i := fun i => stage_width_pos (hstage i) hr
  have hK0 : 0 ≤ Sides.price j Cp * X.r ^ 3 :=
    mul_nonneg (zero_le_one.trans (one_le_price _ _)) (pow_nonneg hr.le 3)
  have hZint : ∀ (a : Bool) (x : ℝ),
      Integrable (fun ω => X.thermalForm a (translatedMark u x) ω) (Path.law X.D) := by
    intro a x
    cases a
    · exact (Energy.V_memLp_top X.D hN ht _).integrable le_top
    · exact (Energy.covarianceForm_mean_memLp_top X.D hN ht _).integrable le_top
  have hZ0 : ∀ (a : Bool) (x : ℝ),
      0 ≤ᵐ[Path.law X.D] fun ω => X.thermalForm a (translatedMark u x) ω := by
    intro a x
    cases a
    · exact Filter.Eventually.of_forall fun ω => Energy.V_nonneg X.D _ ω
    · exact (Energy.covarianceForm_longitudinal X.D hN ht _).2.1
  have hcharge : ∀ x ∈ X.region, ∀ i : Fin s.length, ∀ w,
      |X.charge s i x w| ≤ (1 + |expectedSelfOverlap X.D (X.past s x i)|) / X.widths s i :=
    fun x _ i w => abs_charge_le X s i x (hW i) w
  have hGZ : ∀ (a : Bool), ∀ x ∈ X.region, ∀ i ∈ (Finset.univ : Finset (Fin s.length)),
      Integrable (fun ω => jointSideAverage X.D (X.times s e x)
        (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω * X.thermalForm a (translatedMark u x) ω)
        (Path.law X.D) :=
    fun a x hx i _ => side_integrable X s e x i (4 * (j + 1)) _ (hcharge x hx i) _ (hZint a x)
  have htr : ∀ (a : Bool), ∀ x ∈ X.region, ∀ i ∈ (Finset.univ : Finset (Fin s.length)),
      ∫ ω, jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω *
        X.thermalForm a (translatedMark u x) ω ∂Path.law X.D
        = X.oneCharge a j u (X.offsets s i) (X.widths s i) x :=
    fun a x hx i _ => hTr s hs e j hj u w hu hsj a i x hx
  have hcard : ((Finset.univ : Finset (Fin s.length)).card : ℝ) = (s.length : ℝ) := by simp
  have key := wordPrice_stage_rate (d := j) (m := 4 * (j + 1)) (c := s.length) (J := 4)
    (I := Cp) (B := 2 * Cm) (W := X.r ^ 3) (pow_nonneg hr.le 3) le_rfl (by omega)
  have hBB : Sides.price j (2 * Cm) ≤ Sides.price j (2 * Cm) ^ 2 := by
    nlinarith [one_le_price j (2 * Cm)]
  have hX0 : 0 ≤ Sides.price j Cp * X.r ^ 3 + (Finset.univ : Finset (Fin s.length)).card *
      (Sides.price j Cp * X.r ^ 3) :=
    add_nonneg hK0 (mul_nonneg (Nat.cast_nonneg _) hK0)
  have hfin2 : Sides.price j (2 * Cm) ^ 2 * 2 ^ (4 * (j + 1)) *
      (Sides.price j Cp * X.r ^ 3 + (Finset.univ : Finset (Fin s.length)).card *
        (Sides.price j Cp * X.r ^ 3))
      ≤ Sides.price j (2 * Cm + 2 * Cm + 4 + (1 + 4) + Cp) * X.r ^ 3 := by
    rw [hcard]
    calc _ = Sides.price j (2 * Cm) ^ 2 * 2 ^ (4 * (j + 1)) *
          ((1 + (s.length : ℝ)) * (Sides.price j Cp * X.r ^ 3)) := by ring
      _ ≤ _ := key
  have hc1 : Sides.price j (2 * Cm) * 2 ^ (4 * (j + 1)) ≤ Sides.price j (2 * Cm) ^ 2 * 2 ^ (4 * (j + 1)) :=
    mul_le_mul_of_nonneg_right hBB (by positivity)
  have hfin1 : Sides.price j (2 * Cm) * 2 ^ (4 * (j + 1)) *
      (Sides.price j Cp * X.r ^ 3 + (Finset.univ : Finset (Fin s.length)).card *
        (Sides.price j Cp * X.r ^ 3))
      ≤ Sides.price j (2 * Cm + 2 * Cm + 4 + (1 + 4) + Cp) * X.r ^ 3 :=
    (mul_le_mul_of_nonneg_right hc1 hX0).trans hfin2
  have hc1' : 0 ≤ Sides.price j (2 * Cm) * 2 ^ (4 * (j + 1)) :=
    mul_nonneg (zero_le_one.trans (one_le_price _ _)) (by positivity)
  have hc2' : 0 ≤ Sides.price j (2 * Cm) ^ 2 * 2 ^ (4 * (j + 1)) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (word_major X (Finset.univ : Finset (Fin s.length)) true j u (fun i => X.offsets s i)
      (fun i => X.widths s i) _ _ hc1'
      (hPair j hj u w hu true).1
      (fun i _ => (hPair j hj u w hu true).2 _ _ (hstage i))
      (fun x ω => |jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z| ^ k) ω|)
      (fun x i ω => jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω)
      (fun x _ ω => abs_nonneg _)
      (fun x hx ω => (pathwise_side X Cm j hM s hsj hj e x hx k hk ω).1)
      (fun x hx => hZ0 true x) (fun x hx => hZint true x)
      (fun x hx i hi => hGZ true x hx i hi) (fun x hx i hi => htr true x hx i hi)).enlarge hfin1
  · exact (word_major X (Finset.univ : Finset (Fin s.length)) true j u (fun i => X.offsets s i)
      (fun i => X.widths s i) _ _ hc2'
      (hPair j hj u w hu true).1
      (fun i _ => (hPair j hj u w hu true).2 _ _ (hstage i))
      (fun x ω => jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z| ^ k) ω ^ 2)
      (fun x i ω => jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω)
      (fun x _ ω => sq_nonneg _)
      (fun x hx ω => (pathwise_side X Cm j hM s hsj hj e x hx k hk ω).2)
      (fun x hx => hZ0 true x) (fun x hx => hZint true x)
      (fun x hx i hi => hGZ true x hx i hi) (fun x hx i hi => htr true x hx i hi)).enlarge hfin2
  · exact (word_major X (Finset.univ : Finset (Fin s.length)) false j u (fun i => X.offsets s i)
      (fun i => X.widths s i) _ _ hc1'
      (hPair j hj u w hu false).1
      (fun i _ => (hPair j hj u w hu false).2 _ _ (hstage i))
      (fun x ω => |jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z| ^ k) ω|)
      (fun x i ω => jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω)
      (fun x _ ω => abs_nonneg _)
      (fun x hx ω => (pathwise_side X Cm j hM s hsj hj e x hx k hk ω).1)
      (fun x hx => hZ0 false x) (fun x hx => hZint false x)
      (fun x hx i hi => hGZ false x hx i hi) (fun x hx i hi => htr false x hx i hi)).enlarge hfin1
  · exact (word_major X (Finset.univ : Finset (Fin s.length)) false j u (fun i => X.offsets s i)
      (fun i => X.widths s i) _ _ hc2'
      (hPair j hj u w hu false).1
      (fun i _ => (hPair j hj u w hu false).2 _ _ (hstage i))
      (fun x ω => jointSideAverage X.D (X.times s e x) (fun z => |X.test s x z| ^ k) ω ^ 2)
      (fun x i ω => jointSideAverage X.D (X.times s e x) (fun z => |X.charge s i x z| ^ (4 * (j + 1))) ω)
      (fun x _ ω => sq_nonneg _)
      (fun x hx ω => (pathwise_side X Cm j hM s hsj hj e x hx k hk ω).2)
      (fun x hx => hZ0 false x) (fun x hx => hZint false x)
      (fun x hx i hi => hGZ false x hx i hi) (fun x hx i hi => htr false x hx i hi)).enlarge hfin2

public theorem CombineThermal : SKSharp.Low.CombineThermalStatement := by
  unfold SKSharp.Low.CombineThermalStatement
  intro sh geo charts mom pair trace
  unfold SKSharp.Low.ThermalStatement SKSharp.Low.Uniform
  intro P
  obtain ⟨Cm, hMom⟩ := mom P
  obtain ⟨Cp, hPair⟩ := pair geo P
  have hCh := charts P
  have hTr := trace sh geo charts P
  refine ⟨2 * Cm + 2 * Cm + 4 + (1 + 4) + Cp, ?_⟩
  unfold SKSharp.Low.Along at hMom hPair hCh hTr ⊢
  filter_upwards [hMom, hPair, hCh, hTr] with b hMb hPb hCb hTb
  filter_upwards [hMb, hPb, hCb, hTb] with n hMn hPn hCn hTn
  intro X hbX hnX
  exact sample_thermal X Cm Cp (hMn X hbX hnX) (hCn X hbX hnX) (hPn X hbX hnX) (hTn X hbX hnX)

end SKSharp.Lower.Proofs
