module
public import SX.Short.Statements.TiesLaw

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

private theorem clip_continuous_aux (H : ℝ) : Continuous (SKUpper.clip H) := by
  unfold SKUpper.clip
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem expSelf_measurable_aux (D : Trial) :
    Measurable (expectedSelfOverlap D) :=
  (QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)).measurable

private theorem expSelf_bounds_aux (D : Trial) (q : Level) :
    0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
  QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q

private theorem overlap_abs_aux (n : ℕ) (σ τ : Configuration n) : |overlap n σ τ| ≤ 1 := by
  have hs : |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)| ≤ (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul, Paper.abs_spinSign, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [overlap, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  rw [div_mul_eq_mul_div, one_mul]
  exact div_self_le_one _

private theorem centered_measurable_aux (D : Trial) (hρ : 0 < D.ρ) (H : ℝ)
    (σ τ : Configuration D.N) :
    Measurable (fun q : Level => UpperFlank.centeredPairClipAt D H q σ τ) := by
  unfold UpperFlank.centeredPairClipAt
  exact ((clip_continuous_aux H).measurable.comp
    (measurable_const.sub (expSelf_measurable_aux D))).sub
      (UpperFlank.clipMeanAt_measurable D hρ H)

private theorem mixed_measurable_aux (D : Trial) (hρ : 0 < D.ρ) (H W : ℝ)
    {u : Level × Level → Level} (hu : Measurable u) (w : SKSharp.JointName 2 → Configuration D.N) :
    Measurable (fun z : Level × Level => SKSharp.shortTieMixed D H W z.2 (u z) w) := by
  unfold SKSharp.shortTieMixed SKSharp.shortTieChild SKSharp.shortTieClip
  exact (((centered_measurable_aux D hρ H _ _).comp measurable_snd).mul
    (measurable_const.sub ((expSelf_measurable_aux D).comp hu))).div_const _

private theorem meas_vec1_aux {α : Type*} [MeasurableSpace α] {a : α → Level}
    (ha : Measurable a) : Measurable (fun z => ![a z]) := by
  refine Measurable.of_eval (fun i => ?_)
  fin_cases i
  exact ha

private theorem meas_vec2_aux {α : Type*} [MeasurableSpace α] {a b : α → Level}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun z => ![a z, b z]) := by
  refine Measurable.of_eval (fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb

private theorem mixed_bound_core_aux {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (c o e : ℝ)
    (hc : |c| ≤ 2 * H) (ho : |o| ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    |c * (o - e) / (H * W)| ≤ 4 / W := by
  have hHW : 0 < H * W := mul_pos hH hW
  have hW0 : W ≠ 0 := hW.ne'
  have h2 : |o - e| ≤ 2 := by
    have ho' := abs_le.mp ho
    exact abs_le.mpr ⟨by linarith [ho'.1], by linarith [ho'.2]⟩
  have hm := mul_le_mul hc h2 (abs_nonneg _) (by linarith)
  have hk : 4 / W * (H * W) = 4 * H := by field_simp
  rw [abs_div, abs_mul, abs_of_pos hHW, div_le_iff₀ hHW, hk]
  linarith

private theorem mixed_bound_aux (D : Trial) {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (q u : Level)
    (w : SKSharp.JointName 2 → Configuration D.N) :
    |SKSharp.shortTieMixed D H W q u w| ≤ 4 / W := by
  unfold SKSharp.shortTieMixed SKSharp.shortTieChild SKSharp.shortTieClip
  exact mixed_bound_core_aux hH hW _ _ _ (UpperFlank.centeredPairClipAt_bound D hH.le _ _ _)
    (overlap_abs_aux _ _ _) (expSelf_bounds_aux D u).1 (expSelf_bounds_aux D u).2

private theorem mixed_ignores_aux (D : Trial) (H W : ℝ) (q u : Level) :
    SKSharp.shortTieIgnores D (SKSharp.shortTieMixed D H W q u) := by
  unfold SKSharp.shortTieIgnores IgnoresMovingPair
  intro w w' hw
  have key : ∀ (x : Fin 2) (b : Bool), w (some x, b) = w' (some x, b) :=
    fun x b => hw _ (by simp) (by simp)
  simp [SKSharp.shortTieMixed, SKSharp.shortTieChild, SKSharp.shortTieClip,
    SKSharp.shortTieEarlier, key]

private theorem dom1_aux (D : Trial) {a : Level} (ha : a ∈ Ioo (0:Level) 1 ∩ freeSupport D) :
    (![a], a) ∈ jointDomain D 1 (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := ha
  simp [jointDomain, List.ofFn_succ, h1.1, h1.2, h2]

private theorem dom2_aux (D : Trial) {a b : Level} (hab : a ≤ b)
    (ha : a ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hb : b ∈ Ioo (0:Level) 1 ∩ freeSupport D) :
    (![a, b], b) ∈ jointDomain D 2 (· ≤ ·) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp [jointDomain, List.ofFn_succ, hab, ha1.1, ha1.2, ha2, hb1.1, hb1.2, hb2]

private theorem linear_input_aux (d : SKSharp.ShortTieData) {H : ℝ} (hH : 0 < H)
    (χ : Measure (Level × Level)) (hS : ∀ᵐ z ∂χ, z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D) :
    SKSharp.ShortTieBorelInput d.D χ (SKSharp.shortTieLinearInput d.D H) := by
  unfold SKSharp.ShortTieBorelInput
  refine ⟨?_, 2, by norm_num, ?_⟩
  · unfold SKSharp.shortTieLinearInput
    refine Measurable.prodMk (Measurable.prodMk (meas_vec1_aux measurable_snd) measurable_snd) ?_
    refine measurable_pi_iff.2 (fun G0 => ?_)
    exact ((centered_measurable_aux d.D d.ht.1 H _ _).comp measurable_snd).div_const H
  · filter_upwards [hS] with z hz
    refine ⟨dom1_aux d.D hz, ?_, ?_⟩
    · show SKSharp.shortTieIgnores d.D (fun w => SKSharp.shortTieClip d.D H z.2 w / H)
      unfold SKSharp.shortTieIgnores IgnoresMovingPair
      intro w w' hw
      simp only [SKSharp.shortTieClip]
      rw [hw (some 0, false) (by simp) (by simp), hw (some 0, true) (by simp) (by simp)]
    · intro w
      show |SKSharp.shortTieClip d.D H z.2 w / H| ≤ 2
      unfold SKSharp.shortTieClip
      rw [abs_div, abs_of_pos hH, div_le_iff₀ hH]
      linarith [UpperFlank.centeredPairClipAt_bound d.D hH.le z.2
        (w (some 0, false)) (w (some 0, true))]

private theorem mixed_input_aux (d : SKSharp.ShortTieData) {H W : ℝ} (hH : 0 < H) (hW : 0 < W)
    (χ : Measure (Level × Level)) {u : Level × Level → Level} (hu : Measurable u)
    (hS : ∀ᵐ z ∂χ, z.2 ≤ u z ∧ z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      u z ∈ Ioo (0:Level) 1 ∩ freeSupport d.D) :
    SKSharp.ShortTieBorelInput d.D χ (SKSharp.shortTieMixedInput d.D H W u) := by
  unfold SKSharp.ShortTieBorelInput
  refine ⟨?_, 4 / W, div_nonneg (by norm_num) hW.le, ?_⟩
  · unfold SKSharp.shortTieMixedInput
    refine Measurable.prodMk (Measurable.prodMk (meas_vec2_aux measurable_snd hu) hu) ?_
    exact measurable_pi_iff.2 (fun w => mixed_measurable_aux d.D d.ht.1 H W hu w)
  · filter_upwards [hS] with z hz
    obtain ⟨hle, h2, h1⟩ := hz
    exact ⟨dom2_aux d.D hle h2 h1, mixed_ignores_aux d.D H W z.2 (u z),
      fun w => mixed_bound_aux d.D hH hW z.2 (u z) w⟩

public theorem ShortTieBorel : SKSharp.ShortTieBorelStatement := by
  unfold SKSharp.ShortTieBorelStatement
  intro d H W hH hW χ hae
  refine ⟨linear_input_aux d hH χ ?_, mixed_input_aux d hH hW χ measurable_snd ?_,
    mixed_input_aux d hH hW χ measurable_fst ?_⟩
  · filter_upwards [hae] with z hz
    exact hz.1
  · filter_upwards [hae] with z hz
    exact ⟨le_rfl, hz.1, hz.1⟩
  · filter_upwards [hae] with z hz
    exact ⟨hz.2.2.le, hz.1, hz.2.1⟩

end SKSharp.Short.Proofs
