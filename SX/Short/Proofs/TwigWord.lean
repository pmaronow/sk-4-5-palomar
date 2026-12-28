module
public import SX.Short.Statements.TwigShift
public import EnergyThermalStageGrowth

namespace SKSharp.Short.Proofs

open MeasureTheory Filter ProbabilityTheory
open SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Path SKSharp.Twig
open SKSharp.UpperFlank
open scoped Classical

private theorem prod_one_add_sq_le (n N : ℕ) (hn : 2*n ≤ N) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (∏ i, (1 + a i)) ^ 2 ≤ (2:ℝ)^(2*n) * (1 + ∑ i, a i ^ N) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst n
    simp
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    let u : Fin n → ℝ := fun i => max 1 (a i)
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ u hne
    have hu1 : ∀ i, 1 ≤ u i := fun i => le_max_left _ _
    have hua : ∀ i, a i ≤ u i := fun i => le_max_right _ _
    have hprod : ∏ i, (1 + a i) ≤ ∏ i, (2 * u i) :=
      Finset.prod_le_prod₀ (fun i _ => by linarith [ha i])
        (fun i _ => by linarith [hu1 i, hua i])
    have hscale : ∏ i, (2 * u i) = (2:ℝ)^n * ∏ i, u i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmax : ∏ i, u i ≤ u j ^ n := by
      calc ∏ i, u i ≤ ∏ _i : Fin n, u j :=
            Finset.prod_le_prod₀ (fun i _ => by linarith [hu1 i])
              (fun i _ => hj i (Finset.mem_univ i))
        _ = u j ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbound : ∏ i, (1 + a i) ≤ (2:ℝ)^n * u j ^ n := by
      calc ∏ i, (1 + a i) ≤ ∏ i, (2 * u i) := hprod
        _ = (2:ℝ)^n * ∏ i, u i := hscale
        _ ≤ (2:ℝ)^n * u j ^ n := mul_le_mul_of_nonneg_left hmax (by positivity)
    have hpow : u j ^ N ≤ 1 + a j ^ N := by
      have hujeq : u j = max 1 (a j) := rfl
      rcases le_total 1 (a j) with h | h
      · rw [hujeq, max_eq_right h]
        nlinarith [pow_nonneg (ha j) N]
      · rw [hujeq, max_eq_left h, one_pow]
        nlinarith [pow_nonneg (ha j) N]
    have hsum : 1 + a j ^ N ≤ 1 + ∑ i, a i ^ N := by
      have h := Finset.single_le_sum (f := fun i => a i ^ N)
        (fun i _ => pow_nonneg (ha i) N) (Finset.mem_univ j)
      linarith
    have hpow' : u j ^ (2*n) ≤ 1 + ∑ i, a i ^ N := by
      exact (pow_le_pow_right₀ (hu1 j) hn).trans (hpow.trans hsum)
    have hnonneg : 0 ≤ ∏ i, (1 + a i) :=
      Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (ha i)
    calc (∏ i, (1 + a i)) ^ 2 ≤ ((2:ℝ)^n * u j ^ n) ^ 2 :=
          pow_le_pow_left₀ hnonneg hbound 2
      _ = (2:ℝ)^(2*n) * u j^(2*n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
      _ ≤ (2:ℝ)^(2*n) * (1 + ∑ i, a i ^ N) :=
          mul_le_mul_of_nonneg_left hpow' (by positivity)

private theorem kernel_outer_integrable {D : Trial} {l : ℕ}
    (K : Kernel (Path.Point D) (Record D l)) [IsMarkovKernel K]
    (F : Record D l → ℝ) :
    Integrable (fun ω => ∫ y, F y ∂K ω) (Path.law D) := by
  obtain ⟨C, hC⟩ := Finite.exists_le (fun y : Record D l => ‖F y‖)
  have hC0 : 0 ≤ C := by
    let y : Record D l := (fun _ => fun _ => false, fun _ => fun _ => false)
    exact (norm_nonneg (F y)).trans (hC y)
  have hmeas : Measurable (fun q : Path.Point D × Record D l => F q.2) :=
    (measurable_of_finite F).comp measurable_snd
  have hsm : StronglyMeasurable (fun ω => ∫ y, F y ∂K ω) :=
    StronglyMeasurable.integral_kernel_prod_right' hmeas.stronglyMeasurable
  refine Integrable.of_bound hsm.aestronglyMeasurable C ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le_const (μ := K ω) (C := C)
    (Filter.Eventually.of_forall fun y => hC y)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hb
  exact hb

private theorem integrated_mono {D : Trial} {l : ℕ}
    (K : Kernel (Path.Point D) (Record D l)) [IsMarkovKernel K]
    (F G : Record D l → ℝ) (hFG : ∀ y, F y ≤ G y) :
    integrated K (fun _ y => F y) ≤ integrated K (fun _ y => G y) := by
  have hF := kernel_outer_integrable K F
  have hG := kernel_outer_integrable K G
  exact integral_mono hF hG (fun ω =>
    integral_mono Integrable.of_finite Integrable.of_finite (fun y => hFG y))

private theorem integrated_add {D : Trial} {l : ℕ}
    (K : Kernel (Path.Point D) (Record D l)) [IsMarkovKernel K]
    (F G : Record D l → ℝ) :
    integrated K (fun _ y => F y + G y) =
      integrated K (fun _ y => F y) + integrated K (fun _ y => G y) := by
  have hF := kernel_outer_integrable K F
  have hG := kernel_outer_integrable K G
  change (∫ ω, ∫ y, F y + G y ∂K ω ∂Path.law D) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    integral_add Integrable.of_finite Integrable.of_finite)]
  rw [integral_add hF hG]

private theorem integrated_const_mul {D : Trial} {l : ℕ}
    (K : Kernel (Path.Point D) (Record D l)) (c : ℝ) (F : Record D l → ℝ) :
    integrated K (fun _ y => c * F y) = c * integrated K (fun _ y => F y) := by
  change (∫ ω, ∫ y, c * F y ∂K ω ∂Path.law D) = _
  rw [← integral_const_mul]
  apply integral_congr_ae (Filter.Eventually.of_forall fun ω => integral_const_mul c _)

private theorem integrated_one {D : Trial} {l : ℕ}
    (K : Kernel (Path.Point D) (Record D l)) [IsMarkovKernel K] :
    integrated K (fun _ _ => (1:ℝ)) = 1 := by
  change (∫ ω, ∫ y, (1:ℝ) ∂K ω ∂(physicalLaw D).completion) = 1
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => by
    rw [integral_const, probReal_univ, one_smul]), integral_const, probReal_univ, one_smul]

private theorem integrated_sum {D : Trial} {l : ℕ}
    (K : Kernel (Path.Point D) (Record D l)) [IsMarkovKernel K]
    (F : Fin l → Record D l → ℝ) :
    integrated K (fun _ y => ∑ i, F i y) =
      ∑ i, integrated K (fun _ y => F i y) := by
  have hF : ∀ i, Integrable (fun ω => ∫ y, F i y ∂K ω) (Path.law D) :=
    fun i => kernel_outer_integrable K (F i)
  change (∫ ω, ∫ y, ∑ i, F i y ∂K ω ∂Path.law D) = _
  calc
    _ = ∫ ω, ∑ i, ∫ y, F i y ∂K ω ∂Path.law D := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      rw [integral_finsetSum Finset.univ (fun i _ => Integrable.of_finite)]
    _ = ∑ i, ∫ ω, ∫ y, F i y ∂K ω ∂Path.law D :=
      integral_finsetSum Finset.univ (fun i _ => hF i)

private theorem ae_of_map_le_local {Z : Type} [MeasurableSpace Z]
    (χ : Measure Z) (η : Measure Level) {g : Z → Level} (hg : Measurable g)
    (hle : χ.map g ≤ η) {Q : Level → Prop} (hQ : ∀ᵐ q ∂η, Q q) :
    ∀ᵐ z ∂χ, Q (g z) :=
  ae_of_ae_map hg.aemeasurable (Filter.Eventually.filter_mono (ae_mono hle) hQ)

private theorem replica_scale_general (D : Trial) (q : Level) {W : ℝ}
    (hW : 0 < W) (M : ℕ) :
    replicaMoment D q W M = (W⁻¹)^M * replicaMoment D q 1 M := by
  unfold replicaMoment
  calc
    (∫ z, |(overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q) / W|^M ∂replicaLaw D q)
        = ∫ z, (W⁻¹)^M * |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q|^M
            ∂replicaLaw D q := by
          apply integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          rw [abs_div, abs_of_pos hW, div_pow, div_eq_mul_inv, ← inv_pow]
          ring
    _ = (W⁻¹)^M * ∫ z,
          |overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D q|^M ∂replicaLaw D q := by
          rw [integral_const_mul]
    _ = (W⁻¹)^M * replicaMoment D q 1 M := by
          simp [replicaMoment]

private theorem normalized_pruned {D : Trial} {l : ℕ}
    (K : Weight D l) (τ : Fin l → Level) (i : Fin l) {W : ℝ} (hW : 0 < W) (M : ℕ)
    (hP : integrated K (fun _ y => |Y D τ i y|^M) =
      replicaMoment D (τ i) 1 M) :
    integrated K (fun _ y => (|Y D τ i y| / W)^M) =
      replicaMoment D (τ i) W M := by
  have hfun : (fun (_ : Path.Point D) (y : Record D l) =>
      (|Y D τ i y| / W)^M) =
      fun (_ : Path.Point D) (y : Record D l) => (W⁻¹)^M * |Y D τ i y|^M := by
    funext ω y
    rw [div_pow, div_eq_mul_inv, ← inv_pow]
    ring
  rw [hfun, integrated_const_mul, hP]
  exact (replica_scale_general D (τ i) hW M).symm

private theorem word_integrated_bound {f : Fixed} (b : Band f)
    {Z : Type} [MeasurableSpace Z] {a : ℕ} (s : Shift b Z a)
    (hTrim : Trim b) (hPruned : Pruned b) (hReady : Ready s)
    (A : ℕ)
    (hA : (momentConstant f.top f.C * ((2*s.l:ℕ):ℝ)^7)^(2*s.l) ≤
      Sides.price s.m A) :
    WordBound s (A+9) := by
  have hlpos : 1 ≤ s.l := by
    have h := s.e.slot.isLt
    omega
  have hMpos : 1 ≤ 2*s.l := by omega
  have hMdepth : 2*s.l ≤ 20*(b.d+2) := by
    have hm := s.hm
    have hl := s.hl
    omega
  obtain ⟨-, -, -, -, -, hτ, -⟩ := hReady
  have hAt : ∀ i : Fin s.l, ∀ᵐ z ∂s.χ,
      replicaMoment b.D (s.τ z i) b.W (2*s.l) ≤
        (momentConstant f.top f.C * ((2*s.l:ℕ):ℝ)^7)^(2*s.l) := by
    intro i
    have hTrimQ : ∀ᵐ q ∂b.η,
        replicaMoment b.D q b.W (2*s.l) ≤
          (momentConstant f.top f.C * ((2*s.l:ℕ):ℝ)^7)^(2*s.l) := by
      filter_upwards [hTrim] with q hq
      exact hq (2*s.l) (by omega) hMdepth
    exact ae_of_map_le_local s.χ b.η (hτ i).1 (hτ i).2 hTrimQ
  have hAtAll : ∀ᵐ z ∂s.χ, ∀ i : Fin s.l,
      replicaMoment b.D (s.τ z i) b.W (2*s.l) ≤
        (momentConstant f.top f.C * ((2*s.l:ℕ):ℝ)^7)^(2*s.l) := by
    rw [ae_all_iff]
    exact hAt
  unfold WordBound
  filter_upwards [hAtAll] with z hAz
  intro K hK
  let M := 2*s.l
  let F : Fin s.l → Record b.D s.l → ℝ := fun i y =>
    (|Y b.D (s.τ z) i y| / b.W)^M
  let c : ℝ := (2:ℝ)^(2*s.l)
  have hW : 0 < b.W := by
    have hDpos : 0 < b.D.N := by rw [b.hN]; omega
    have hr : 0 < b.r := radius_pos hDpos
    have hA0 : 0 < b.A := (by norm_num : (0:ℝ) < 16).trans_le b.geometry.1
    show 0 < UpperFlank.width b.r b.A
    unfold UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hA0 _)
  have hPr := hPruned s.l s.e (s.τ z) K hK M hMpos
  have hNorm : ∀ i : Fin s.l,
      integrated K (fun _ y => F i y) = replicaMoment b.D (s.τ z i) b.W M := by
    intro i
    dsimp [F, M]
    exact normalized_pruned K (s.τ z) i hW (2*s.l) (hPr.1 i)
  have hpoint : ∀ y, Word b (s.τ z) y^2 ≤
      c * (1 + ∑ i, F i y) := by
    intro y
    dsimp [F, c]
    simpa [Word] using prod_one_add_sq_le s.l (2*s.l) (by omega)
      (fun i => |Y b.D (s.τ z) i y| / b.W)
      (fun i => div_nonneg (abs_nonneg _) hW.le)
  have hmono := @integrated_mono b.D s.l K hK.1
    (fun y => Word b (s.τ z) y^2) (fun y => c * (1 + ∑ i, F i y)) hpoint
  have hUpperEq : integrated K (fun _ y => c * (1 + ∑ i, F i y)) =
      c * (1 + ∑ i, integrated K (fun _ y => F i y)) := by
    rw [integrated_const_mul, @integrated_add b.D s.l K hK.1,
      @integrated_one b.D s.l K hK.1, @integrated_sum b.D s.l K hK.1]
  have hsum : ∑ i : Fin s.l, integrated K (fun _ y => F i y) ≤
      (s.l:ℝ) * Sides.price s.m A := by
    calc ∑ i, integrated K (fun _ y => F i y) ≤ ∑ _i : Fin s.l, Sides.price s.m A :=
          Finset.sum_le_sum fun i _ => (hNorm i).symm ▸ (hAz i).trans hA
      _ = (s.l:ℝ) * Sides.price s.m A := by simp [Finset.sum_const, nsmul_eq_mul]
  have hPrice1 : 1 ≤ Sides.price s.m A := by
    unfold Sides.price
    exact one_le_pow₀ (by norm_num)
  have hBracket : 1 + ∑ i : Fin s.l, integrated K (fun _ y => F i y) ≤
      (1+(s.l:ℝ)) * Sides.price s.m A := by
    nlinarith [hsum, hPrice1]
  have hCoeffSmall : Sides.Small s.m 4 c := by
    have hm1 : 1 ≤ s.m+1 := by omega
    have hsquare : s.m+1 ≤ (s.m+1)*(s.m+1) := by
      calc s.m+1 = (s.m+1)*1 := by simp
        _ ≤ (s.m+1)*(s.m+1) := Nat.mul_le_mul_left _ hm1
    have hsquare' : s.m+1 ≤ (s.m+1)^2 := by rw [pow_two]; exact hsquare
    have hl' : s.l ≤ 2*(s.m+1) := by
      have hl := s.hl
      omega
    have hexp : 2*s.l ≤ 4*(s.m+1)^2 := by
      calc 2*s.l ≤ 4*(s.m+1) := by omega
        _ ≤ 4*(s.m+1)^2 := Nat.mul_le_mul_left 4 hsquare'
    refine ⟨by positivity, ?_⟩
    change (2:ℝ)^(2*s.l) ≤ (2:ℝ)^(4*(s.m+1)^2)
    exact pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hexp)
  have hlNat : s.l ≤ 4*(s.m+1) := by
    have hl := s.hl
    omega
  have hOneL : Sides.Small s.m 5 (1+(s.l:ℝ)) := by
    simpa using (Sides.Small.unit s.m).add (Sides.Small.of_nat hlNat)
  have hFactorSmall := hOneL.mul (Sides.Small.paid s.m A)
  have hUpperSmall : Sides.Small s.m (A+9) (c*((1+(s.l:ℝ))*Sides.price s.m A)) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hCoeffSmall.mul hFactorSmall
  have hFinal : integrated K (fun _ y => Word b (s.τ z) y^2) ≤ Sides.price s.m (A+9) := by
    calc integrated K (fun _ y => Word b (s.τ z) y^2)
        ≤ integrated K (fun _ y => c * (1 + ∑ i, F i y)) := hmono
      _ = c * (1 + ∑ i, integrated K (fun _ y => F i y)) := hUpperEq
      _ ≤ c * ((1+(s.l:ℝ))*Sides.price s.m A) :=
        mul_le_mul_of_nonneg_left hBracket (by positivity)
      _ ≤ Sides.price s.m (A+9) := hUpperSmall.2
  simpa [rate, Sides.price] using hFinal

public theorem TwigWord : SKSharp.Twig.WordStatement := by
  intro f
  let H := momentConstant f.top f.C
  have hH : 0 ≤ H := (momentConstant_pos f.top f.C).le
  obtain ⟨A, hA⟩ := SKSharp.Energy.StageSmall.moment_order (J := 4) hH
  refine ⟨A+9, ?_⟩
  intro b Z _ a s hTrim hPruned hReady
  have hM : 2*s.l ≤ 4*(s.m+1) := by
    calc 2*s.l ≤ 2*(s.m+2) := Nat.mul_le_mul_left 2 s.hl
      _ ≤ 4*(s.m+1) := by omega
  have hPrice : (momentConstant f.top f.C * ((2*s.l:ℕ):ℝ)^7)^(2*s.l) ≤
      Sides.price s.m A := by
    have hh := hA s.m (2*s.l) hM
    change (momentConstant f.top f.C * ((2*s.l:ℕ):ℝ)^7)^(2*s.l) ≤ _
    exact hh.2
  exact word_integrated_bound b s hTrim hPruned hReady A hPrice

end SKSharp.Short.Proofs
