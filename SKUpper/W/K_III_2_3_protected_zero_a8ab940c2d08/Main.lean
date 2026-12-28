module
public import SKUpper.Definitions.Tree
public import SKUpper.Marked.ContinuationDensityConvergence
public import SKUpper.Assemblies.III.ActiveRowSiteTransfer
import SKUpper.Marked.Potential
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import FourPapersCommon.FiniteProductInterchange

noncomputable section

set_option maxHeartbeats 1200000

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal NNReal Topology

namespace SKUpper.W.K_III_2_3_protected_zero_a8ab940c2d08

private theorem interpolation_mono {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (fun x => if x ∈ A then f x else
      f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) / (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))) (Icc (0 : ℝ) 1) := by
  classical
  let l := fun x => sSup (A ∩ Iic x)
  let r := fun x => sInf (A ∩ Ici x)
  let E := fun x => if x ∈ A then f x else f (l x) + (x - l x) / (r x - l x) * (f (r x) - f (l x))
  have hl (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsGreatest (A ∩ Iic x) (l x) :=
    (hA.inter_right isClosed_Iic).isGreatest_sSup ⟨0, h₀, hx.1⟩
  have hr (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : IsLeast (A ∩ Ici x) (r x) :=
    (hA.inter_right isClosed_Ici).isLeast_sInf ⟨1, h₁, hx.2⟩
  have hspan (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : f (l x) ≤ E x ∧ E x ≤ f (r x) := by
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    by_cases hxA : x ∈ A
    · simpa only [E, ite_eq_left hxA] using
        And.intro (hf hleft.1 hxA hleft.2) (hf hxA hright.1 hright.2)
    · have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
      have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
      have hratio : (x - l x) / (r x - l x) ≤ 1 :=
        div_le_one_of_le₀ (sub_le_sub_right hright.2 _) hden
      simp only [E, ite_eq_right hxA]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (sub_nonneg.mpr hleft.2) hden) hf')
      · have hh := mul_le_mul_of_nonneg_right hratio hf'
        linarith
  change MonotoneOn E (Icc 0 1)
  intro x hx y hy hxy
  by_cases h : ∃ a ∈ A, a ∈ Icc x y
  · obtain ⟨a, ha, haxy⟩ := h
    have hxle : r x ≤ a := (hr x hx).2 ⟨ha, haxy.1⟩
    have hyle : a ≤ l y := (hl y hy).2 ⟨ha, haxy.2⟩
    exact (hspan x hx).2.trans ((hf (hr x hx).1.1 (hl y hy).1.1 (hxle.trans hyle)).trans
      (hspan y hy).1)
  · have hxA : x ∉ A := fun h' => h ⟨x, h', le_rfl, hxy⟩
    have hyA : y ∉ A := fun h' => h ⟨y, h', hxy, le_rfl⟩
    have hL : A ∩ Iic x = A ∩ Iic y := by
      refine le_antisymm (fun a ha => ⟨ha.1, ha.2.trans hxy⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, h', ha.2⟩)⟩
    have hR : A ∩ Ici y = A ∩ Ici x := by
      refine le_antisymm (fun a ha => ⟨ha.1, hxy.trans ha.2⟩) ?_
      exact fun a ha => ⟨ha.1, le_of_not_ge (fun h' => h ⟨a, ha.1, ha.2, h'⟩)⟩
    have hl' : l x = l y := congrArg sSup hL
    have hr' : r y = r x := congrArg sInf hR
    have hleft := (hl x hx).1
    have hright := (hr x hx).1
    have hden : 0 ≤ r x - l x := sub_nonneg.mpr (hleft.2.trans hright.2)
    have hf' := sub_nonneg.mpr (hf hleft.1 hright.1 (hleft.2.trans hright.2))
    simp only [E, ite_eq_right hxA, ite_eq_right hyA, ← hl', hr']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hden) hf')

private theorem clock_mono (D : Trial) (hρ : 0 < D.ρ) (ζ : SourceParameters) :
    ∀ i, Monotone ((twoProbeRow D ζ).clock i) := by
  have hm : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hb := QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have hanchor : MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy
    · rfl
    have hx₁ : x ≠ 1 := ne_of_lt (hxy.trans_le hy.2)
    have hy₀ : y ≠ 0 := ne_of_gt (hx.1.trans_lt hxy)
    by_cases h₀ : x = 0 <;> by_cases h₁ : y = 1
    · simp [anchorMean, h₀, h₁]
    · simpa [anchorMean, h₀, h₁, hy₀, expectedSelfOverlap] using (hb (projIcc 0 1 zero_le_one y)).1
    · simpa [anchorMean, h₀, h₁, hx₁, expectedSelfOverlap] using (hb (projIcc 0 1 zero_le_one x)).2
    · simpa only [anchorMean, ite_eq_right hx₁, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hy₀] using
        hm (monotone_projIcc (show (0 : ℝ) ≤ 1 by norm_num) hxy.le)
  have hclosed : IsClosed (clockAnchors D) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hext : Monotone (extendedMean D) :=
    fun q r hqr => interpolation_mono (isCompact_Icc.of_isClosed_subset hclosed hsub)
      (by simp [clockAnchors]) (by simp [clockAnchors]) (hanchor.mono hsub) q.property r.property hqr
  have hs : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) hρ.le
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  have hv : 0 ≤ incidentVariance D := by
    unfold incidentVariance oldTime
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
      (sub_nonneg.mpr hN)) (Nat.cast_nonneg _)
  intro i a b hab
  simp only [twoProbeRow]
  apply add_le_add (mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ (b : ℝ) from hab) hs)
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (hext hab) (mul_nonneg (sub_nonneg.mpr (ζ 0).2.2) hv)
  · exact mul_le_mul_of_nonneg_left (hext hab) (mul_nonneg (sub_nonneg.mpr (ζ 1).2.2) hv)

private theorem schedule_posTime {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private def heat {m : ℕ} (R : CascadeRow m) (a b : Level) (c : ℝ)
    (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  Real.log (∫ w, Real.exp (c * F (edgeField R a x w b)) ∂vectorBrownianMeasure m) / c

private theorem measurable_heat {m : ℕ} (R : CascadeRow m) (a b : Level) (c : ℝ)
    {F : (Fin m → ℝ) → ℝ} (hF : Measurable F) : Measurable (heat R a b c F) :=
  (Real.measurable_log.comp ((measurable_const.mul
    (hF.comp (measurable_edgeField_fixed R a b))).exp.stronglyMeasurable.integral_prod_right'.measurable)).div_const _

private theorem heat_integrable {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (g : Couplings m) {a b : Level} (hab : a ≤ b) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {F : (Fin m → ℝ) → ℝ} (hF : Measurable F) (hB : ∀ y, F y ≤ rowAnnealedTail R g b y)
    (x : Fin m → ℝ) :
    Integrable (fun w => Real.exp (c * F (edgeField R a x w b))) (vectorBrownianMeasure m) := by
  apply (rowAnnealed_brownian_tail R hc g a b hab x).1.mono'
    (measurable_const.mul (hF.comp ((measurable_edgeField_fixed R a b).comp
      (measurable_const.prodMk measurable_id)))).exp.aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (hB _) hc₀).trans
    (mul_le_of_le_one_left (rowAnnealedTail_nonneg R hc g b _) hc₁)

private theorem heat_le_annealed {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (g : Couplings m) {a b : Level} (hab : a ≤ b) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {F : (Fin m → ℝ) → ℝ} (hB : ∀ y, F y ≤ rowAnnealedTail R g b y) (x : Fin m → ℝ) :
    heat R a b c F x ≤ rowAnnealedTail R g a x := by
  let V := fun w => rowAnnealedTail R g b (edgeField R a x w b)
  have hV : Measurable V := by
    unfold V rowAnnealedTail
    apply Measurable.add _ measurable_const
    apply Real.measurable_log.comp
    apply measurable_const.add
    apply Finset.measurable_sum
    intro σ _
    exact ((measurable_rowEnergy R σ).comp (measurable_const.prodMk
      ((measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)))).exp
  have he := rowAnnealed_brownian_tail R hc g a b hab x
  simpa only [heat, ite_eq_right hc₀.ne'] using
    comparison_annealed_step (P := vectorBrownianMeasure m) (fun w => F (edgeField R a x w b))
      V c _ ⟨hc₀.le, hc₁⟩ (rowAnnealedTail_nonneg R hc g a x) (fun w => hB _) hV
      (fun w => rowAnnealedTail_nonneg R hc g b _) he.1 he.2

private theorem exp_heat {m : ℕ} {R : CascadeRow m} {a b : Level} {c : ℝ}
    {F : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hc : c ≠ 0)
    (hI : Integrable (fun w => Real.exp (c * F (edgeField R a x w b))) (vectorBrownianMeasure m)) :
    Real.exp (c * heat R a b c F x) = ∫ w, Real.exp (c * F (edgeField R a x w b))
      ∂vectorBrownianMeasure m := by
  rw [heat, mul_div_cancel₀ _ hc, Real.exp_log (integral_exp_pos hI)]

private theorem heat_mono {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (g : Couplings m) {a b : Level} (hab : a ≤ b) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {F G : (Fin m → ℝ) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFG : ∀ y, F y ≤ G y) (hB : ∀ y, G y ≤ rowAnnealedTail R g b y) (x : Fin m → ℝ) :
    heat R a b c F x ≤ heat R a b c G x := by
  apply le_of_mul_le_mul_left _ hc₀
  apply Real.exp_le_exp.mp
  rw [exp_heat hc₀.ne' (heat_integrable R hc g hab hc₀.le hc₁ hF (fun y => (hFG y).trans (hB y)) x),
    exp_heat hc₀.ne' (heat_integrable R hc g hab hc₀.le hc₁ hG hB x)]
  exact integral_mono (heat_integrable R hc g hab hc₀.le hc₁ hF (fun y => (hFG y).trans (hB y)) x)
    (heat_integrable R hc g hab hc₀.le hc₁ hG hB x)
    (fun w => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hFG _) hc₀.le))

private theorem heat_mass_mono {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (g : Couplings m) {a b : Level} (hab : a ≤ b) {c d : ℝ} (hc₀ : 0 < c) (hcd : c ≤ d)
    (hd₁ : d ≤ 1) {F : (Fin m → ℝ) → ℝ} (hF : Measurable F) (hB : ∀ y, F y ≤ rowAnnealedTail R g b y)
    (x : Fin m → ℝ) : heat R a b c F x ≤ heat R a b d F x := by
  have hd₀ := hc₀.trans_le hcd
  let E (w : VectorBrownianSample m) := Real.exp (d * F (edgeField R a x w b))
  have hpow (t : ℝ) : Real.exp (d * t) ^ (c / d) = Real.exp (c * t) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have hi := heat_integrable R hc g hab hd₀.le hd₁ hF hB x
  have hj := heat_integrable R hc g hab hc₀.le (hcd.trans hd₁) hF hB x
  have hr₀ : 0 ≤ c / d := div_nonneg hc₀.le hd₀.le
  have hp : Integrable (fun w => E w ^ (c / d)) (vectorBrownianMeasure m) := by
    simpa only [E, hpow] using hj
  have hJ := (Real.concaveOn_rpow hr₀ ((div_le_one hd₀).mpr hcd)).le_map_integral
    (Real.continuous_rpow_const hr₀).continuousOn isClosed_Ici
    (Eventually.of_forall (fun w => (Real.exp_pos (d * F (edgeField R a x w b))).le)) hi hp
  change (∫ w, Real.exp (d * F (edgeField R a x w b)) ^ (c / d) ∂vectorBrownianMeasure m) ≤
    (∫ w, Real.exp (d * F (edgeField R a x w b)) ∂vectorBrownianMeasure m) ^ (c / d) at hJ
  simp_rw [hpow] at hJ
  rw [← exp_heat hc₀.ne' hj, ← exp_heat hd₀.ne' hi, hpow] at hJ
  exact le_of_mul_le_mul_left (Real.exp_le_exp.mp hJ) hc₀

private theorem lintegral_edge_split {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    (x : Fin m → ℝ) (F : (Fin m → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F (edgeField R a x w c) ∂vectorBrownianMeasure m) =
      ∫⁻ w, ∫⁻ v, F (edgeField R b (edgeField R a x w b) v c)
        ∂vectorBrownianMeasure m ∂vectorBrownianMeasure m := by
  let r : Fin m → ℝ≥0 := fun i => (R.clock i b - R.clock i a).toNNReal
  let t : Fin m → ℝ≥0 := fun i => (R.clock i c - R.clock i a).toNNReal
  have hrt : r ≤ t := fun i => Real.toNNReal_le_toNNReal (sub_le_sub_right (hc i hbc) _)
  have hj (i : Fin m) : t i - r i = (R.clock i c - R.clock i b).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (hrt i)]
    simp only [r, t, Real.coe_toNNReal _ (sub_nonneg.mpr (hc i (hab.trans hbc))),
      Real.coe_toNNReal _ (sub_nonneg.mpr (hc i hab)), Real.coe_toNNReal _ (sub_nonneg.mpr (hc i hbc))]
    ring
  let H (z : (Fin m → ℝ≥0 → ℝ) × (Fin m → ℝ)) :=
    F (fun i => x i + z.1 i (r i) + z.2 i)
  have hH : Measurable H := hF.comp (Measurable.of_eval fun i => by
    change Measurable (fun z : (Fin m → ℝ≥0 → ℝ) × (Fin m → ℝ) =>
      x i + z.1 i (r i) + z.2 i)
    fun_prop)
  have hleft (w : VectorBrownianSample m) :
      F (edgeField R a x w c) = H (retimedBrownianPast r w, retimedBrownianIncrement r t w) := by
    congr 1
    ext i
    simp only [edgeField, retimedBrownianPast, min_self, retimedBrownianIncrement, r, t]
    ring
  simp_rw [hleft]
  rw [lintegral_retimedBrownian_step r t hrt H hH, lintegral_map _
    (measurable_retimedBrownianPast r)]
  · refine lintegral_congr fun w => lintegral_congr fun v => ?_
    dsimp only [H, retimedBrownianPast, retimedBrownianFresh]
    simp only [min_self, hj]
    rfl
  · exact (hH.comp (measurable_fst.prodMk ((measurable_retimedBrownianFresh r t).comp
      measurable_snd))).lintegral_prod_right'

private theorem heat_split {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (g : Couplings m) {a b c : Level} (hab : a ≤ b) (hbc : b ≤ c)
    {mass : ℝ} (hm : 0 < mass) (hm₁ : mass ≤ 1)
    {F : (Fin m → ℝ) → ℝ} (hF : Measurable F) (hB : ∀ y, F y ≤ rowAnnealedTail R g c y)
    (x : Fin m → ℝ) :
    heat R a b mass (heat R b c mass F) x = heat R a c mass F x := by
  have iF (y : Fin m → ℝ) := heat_integrable R hc g hbc hm.le hm₁ hF hB y
  have iG := heat_integrable R hc g hab hm.le hm₁ (measurable_heat R b c mass hF)
    (heat_le_annealed R hc g hbc hm hm₁ hB) x
  apply (mul_right_inj' hm.ne').mp
  apply Real.exp_injective
  rw [exp_heat hm.ne' iG, exp_heat hm.ne' (heat_integrable R hc g (hab.trans hbc) hm.le hm₁ hF hB x)]
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
    (integral_nonneg fun _ => (Real.exp_pos _).le)).mp
  rw [ofReal_integral_eq_lintegral_ofReal iG (.of_forall fun _ => (Real.exp_pos _).le),
    ofReal_integral_eq_lintegral_ofReal (heat_integrable R hc g (hab.trans hbc) hm.le hm₁ hF hB x)
      (.of_forall fun _ => (Real.exp_pos _).le)]
  rw [lintegral_edge_split R hc hab hbc x (fun y => ENNReal.ofReal (Real.exp (mass * F y)))
    (measurable_const.mul hF).exp.ennreal_ofReal]
  apply lintegral_congr
  intro w
  rw [exp_heat hm.ne' (iF _), ofReal_integral_eq_lintegral_ofReal (iF _)
    (.of_forall fun _ => (Real.exp_pos _).le)]

private theorem mass_pos {m : ℕ} (R : CascadeRow m) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (a : Level) : 0 < Paper.parisiCDF R.μ a :=
  hs.trans_le (scalarFloor_cdf_lower hμ a.property.1)

private theorem marked_step {m : ℕ} (R : CascadeRow m) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (q : ℕ → Level) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q (j + 1) x =
      heat R (q (j + 1)) (q j) (Paper.parisiCDF R.μ (q (j + 1))) (markedGridPotential R g q j) x := by
  rw [markedGridPotential, ite_eq_right (mass_pos R hs hμ _).ne']
  rfl

private theorem marked_refine_double {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (q Q : ℕ → Level) (hQ : Antitone Q) (hQ₀ : Q 0 = 1)
    (he : ∀ i, Q (2 * i) = q i) (j : ℕ) (x : Fin m → ℝ) :
    markedGridPotential R g q j x ≤ markedGridPotential R g Q (2 * j) x := by
  have hq : Antitone q := fun i j hij => he j ▸ he i ▸ hQ (Nat.mul_le_mul_left 2 hij)
  have hq₀ : q 0 = 1 := (he 0).symm.trans hQ₀
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    let a := Q (2*j+2)
    let b := Q (2*j+1)
    let c := Q (2*j)
    let u := Paper.parisiCDF R.μ a
    let v := Paper.parisiCDF R.μ b
    let F := markedGridPotential R g q j
    let G := markedGridPotential R g Q (2*j)
    have hab : a ≤ b := hQ (by omega)
    have hbc : b ≤ c := hQ (by omega)
    have hu : 0 < u := mass_pos R hs hμ a
    have huv : u ≤ v := Paper.parisiCDF_monotone R.μ hab
    have hv : 0 < v := hu.trans_le huv
    have hv₁ : v ≤ 1 := Paper.parisiCDF_le_one _ _
    have hu₁ := huv.trans hv₁
    have hF : Measurable F := measurable_markedGridPotential R g q j
    have hG : Measurable G := measurable_markedGridPotential R g Q (2*j)
    have hBG := markedGridPotential_le_rowAnnealedTail R hc g Q hQ hQ₀ (2*j)
    have hBF (y) : F y ≤ rowAnnealedTail R g c y := (ih y).trans (hBG y)
    rw [marked_step R hs hμ g q j x, ← he (j+1), ← he j,
      show 2*(j+1) = (2*j+1)+1 by omega, marked_step R hs hμ g Q (2*j+1) x]
    have hinner : markedGridPotential R g Q (2*j+1) = heat R b c v G :=
      funext (marked_step R hs hμ g Q (2*j))
    rw [hinner]
    change heat R a c u F x ≤ heat R a b u (heat R b c v G) x
    rw [← heat_split R hc g hab hbc hu hu₁ hF hBF]
    exact heat_mono R hc g hab hu hu₁ (measurable_heat R b c u hF) (measurable_heat R b c v hG)
      (fun y => (heat_mass_mono R hc g hbc hu huv hv₁ hF hBF y).trans
        (heat_mono R hc g hbc hv hv₁ hF hG ih hBG y))
      (heat_le_annealed R hc g hbc hv hv₁ hBG) x

private theorem grid_marked {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (n j : ℕ) (x : Fin m → ℝ) :
    gridPotential R g a n j x = markedGridPotential R g (rowGridLevel a n) j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    simp only [gridPotential, markedGridPotential, rowGridLevel, ih]
    rfl

private theorem grid_antitone (a : Level) (n : ℕ) : Antitone (rowGridLevel a n) := by
  intro i j hij
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem grid_end (a : Level) {n : ℕ} (hn : n ≠ 0) : rowGridLevel a n n = a := by
  unfold rowGridLevel
  rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn), sub_sub_cancel]
  exact projIcc_val _ a

private theorem grid_double (a : Level) (n i : ℕ) :
    rowGridLevel a (2*n) (2*i) = rowGridLevel a n i := by
  unfold rowGridLevel
  congr 1
  push_cast
  rw [mul_left_comm (1 - (a : ℝ)), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem row_limit {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    Tendsto (fun k : ℕ => gridPotential R g a (2^k) (2^k) x) atTop (𝓝 (rowPotential R g a x)) := by
  let U (k : ℕ) := gridPotential R g a (2^k) (2^k) x
  have hu : Monotone U := monotone_nat_of_le_succ fun k => by
    simpa only [U, grid_marked, pow_succ', Nat.cast_ofNat] using
      marked_refine_double R hc hs hμ g (rowGridLevel a (2^k)) (rowGridLevel a (2*2^k))
        (grid_antitone _ _) (by simp [rowGridLevel]) (grid_double a (2^k)) (2^k) x
  have hB : BddAbove (range U) := ⟨rowAnnealedTail R g a x, by
    rintro _ ⟨k, rfl⟩
    change gridPotential R g a _ _ x ≤ _
    have e := gridPotential_le_rowAnnealedTail R hc g a (2^k) (2^k) x
    rwa [grid_end a (pow_ne_zero _ (by norm_num))] at e⟩
  have hl := tendsto_atTop_ciSup hu hB
  change Tendsto U atTop (𝓝 (limUnder atTop U))
  rw [hl.limUnder_eq]
  exact hl

private def coordinateSplit (n k : ℕ) (X : Type*) [MeasurableSpace X] :
    (Fin (n + k) → X) ≃ᵐ (Fin n → X) × (Fin k → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+k) => X) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => X))

@[simp] private theorem coordinateSplit_fst {n k : ℕ} {X : Type*} [MeasurableSpace X]
    (x : Fin (n+k) → X) (i : Fin n) : (coordinateSplit n k X x).1 i = x (Fin.castAdd k i) := rfl

@[simp] private theorem coordinateSplit_snd {n k : ℕ} {X : Type*} [MeasurableSpace X]
    (x : Fin (n+k) → X) (i : Fin k) : (coordinateSplit n k X x).2 i = x (Fin.natAdd n i) := rfl

private theorem wiener_split (n k : ℕ) :
    MeasurePreserving (coordinateSplit n k Paper.BrownianSample) (vectorBrownianMeasure (n+k))
      ((vectorBrownianMeasure n).prod (vectorBrownianMeasure k)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => Paper.canonicalBrownianMeasure)).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin (n+k) => Paper.canonicalBrownianMeasure)
      finSumFinEquiv).symm (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+k) => Paper.BrownianSample)
        finSumFinEquiv))

private def oldEmbedding {n k : ℕ} (e : Edge n) : Edge (n+k) :=
  ⟨(Fin.castAdd k e.1.1, Fin.castAdd k e.1.2), e.2⟩

private def oldRow {n k : ℕ} (R : CascadeRow (n+k)) : CascadeRow n where
  μ := R.μ
  s := R.s
  bondVar e := R.bondVar (oldEmbedding e)
  bondShift e := R.bondShift (oldEmbedding e)
  clock i := R.clock (Fin.castAdd k i)

private def probeRow {n k : ℕ} (R : CascadeRow (n+k)) : CascadeRow k where
  μ := R.μ
  s := R.s
  bondVar := fun _ => 0
  bondShift := fun _ => 0
  clock i := R.clock (Fin.natAdd n i)

private def oldCouplings {n k : ℕ} (g : Couplings (n+k)) : Couplings n :=
  fun e => g (oldEmbedding e)

private theorem energy_split {n k : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (g : Couplings (n+k)) (x : Fin (n+k) → ℝ) (σ : Configuration (n+k)) :
    rowEnergy R g x σ =
      rowEnergy (oldRow R) (oldCouplings g) (coordinateSplit n k ℝ x).1 (coordinateSplit n k Bool σ).1 +
      rowEnergy (probeRow R) 0 (coordinateSplit n k ℝ x).2 (coordinateSplit n k Bool σ).2 := by
  let f (e : Edge (n+k)) := (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
    Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)
  let S := Finset.univ.filter (fun e : Edge (n+k) => e.1.2.val < n)
  have hsum : ∑ e, f e = ∑ e : Edge n, f (oldEmbedding e) := by
    calc
      _ = ∑ e ∈ S, f e := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro e _ he
        have h := hzero e (by simpa [S] using he)
        simp [f, h.1, h.2]
      _ = _ := by
        symm
        apply Finset.sum_bij (fun e _ => oldEmbedding e)
        · intro e _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1.2.isLt⟩
        · intro e _ e' _ h
          apply Subtype.ext
          exact Prod.ext (Fin.ext (congrArg (fun z : Edge (n+k) => z.1.1.val) h))
            (Fin.ext (congrArg (fun z : Edge (n+k) => z.1.2.val) h))
        · intro e he
          have h₂ := (Finset.mem_filter.mp he).2
          have h₁ : e.1.1.val < e.1.2.val := e.2
          let e' : Edge n := ⟨(⟨e.1.1.val, h₁.trans h₂⟩, ⟨e.1.2.val, h₂⟩), h₁⟩
          exact ⟨e', Finset.mem_univ _, Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))⟩
        · intro e _
          rfl
  simp only [rowEnergy, oldRow, probeRow, coordinateSplit_fst, coordinateSplit_snd, Fin.sum_univ_add,
    Real.sqrt_zero, zero_mul, add_zero, Finset.sum_const_zero]
  change _ + ∑ e, f e = (_ + ∑ e : Edge n, f (oldEmbedding e)) + _
  rw [hsum]
  ring

private theorem partition_split {n k : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (g : Couplings (n+k)) (x : Fin (n+k) → ℝ) :
    (∑ σ, Real.exp (rowEnergy R g x σ)) =
      (∑ σ, Real.exp (rowEnergy (oldRow R) (oldCouplings g) (coordinateSplit n k ℝ x).1 σ)) *
      (∑ σ, Real.exp (rowEnergy (probeRow R) 0 (coordinateSplit n k ℝ x).2 σ)) := by
  simp_rw [energy_split R hzero, Real.exp_add]
  rw [← (coordinateSplit n k Bool).toEquiv.symm.sum_comp
    (fun σ => Real.exp (rowEnergy (oldRow R) (oldCouplings g) (coordinateSplit n k ℝ x).1
        (coordinateSplit n k Bool σ).1) *
      Real.exp (rowEnergy (probeRow R) 0 (coordinateSplit n k ℝ x).2 (coordinateSplit n k Bool σ).2))]
  simp only [MeasurableEquiv.coe_toEquiv_symm, MeasurableEquiv.apply_symm_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum ..).symm)

private theorem edge_split {n k : ℕ} (R : CascadeRow (n+k)) (a b : Level)
    (x : Fin (n+k) → ℝ) (w : VectorBrownianSample (n+k)) :
    coordinateSplit n k ℝ (edgeField R a x w b) =
      (edgeField (oldRow R) a (coordinateSplit n k ℝ x).1 (coordinateSplit n k _ w).1 b,
       edgeField (probeRow R) a (coordinateSplit n k ℝ x).2 (coordinateSplit n k _ w).2 b) := rfl

private theorem marked_split {n k : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings (n+k)) (q : ℕ → Level) (hq : Antitone q) (h₀ : q 0 = 1)
    (j : ℕ) (x : Fin (n+k) → ℝ) :
    markedGridPotential R g q j x =
      markedGridPotential (oldRow R) (oldCouplings g) q j (coordinateSplit n k ℝ x).1 +
      markedGridPotential (probeRow R) 0 q j (coordinateSplit n k ℝ x).2 := by
  induction j generalizing x with
  | zero =>
    simp only [markedGridPotential, partition_split R hzero]
    rw [Real.log_mul (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))
      (ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty))]
  | succ j ih =>
    let a := q (j+1)
    let b := q j
    let c := Paper.parisiCDF R.μ a
    have hc₀ := mass_pos R hs hμ a
    have hc₁ := Paper.parisiCDF_le_one R.μ a
    have hab : a ≤ b := hq (Nat.le_succ j)
    let F := markedGridPotential (oldRow R) (oldCouplings g) q j
    let G := markedGridPotential (probeRow R) 0 q j
    let x₁ := (coordinateSplit n k ℝ x).1
    let x₂ := (coordinateSplit n k ℝ x).2
    let f (w : VectorBrownianSample n) := Real.exp (c * F (edgeField (oldRow R) a x₁ w b))
    let h (w : VectorBrownianSample k) := Real.exp (c * G (edgeField (probeRow R) a x₂ w b))
    have hc₁' (i : Fin n) : Monotone ((oldRow R).clock i) := hc _
    have hc₂' (i : Fin k) : Monotone ((probeRow R).clock i) := hc _
    have hf : Integrable f (vectorBrownianMeasure n) :=
      heat_integrable (oldRow R) hc₁' (oldCouplings g) hab hc₀.le hc₁
        (measurable_markedGridPotential _ _ _ _) (markedGridPotential_le_rowAnnealedTail _ hc₁' _ _ hq h₀ _) x₁
    have hh : Integrable h (vectorBrownianMeasure k) :=
      heat_integrable (probeRow R) hc₂' 0 hab hc₀.le hc₁
        (measurable_markedGridPotential _ _ _ _) (markedGridPotential_le_rowAnnealedTail _ hc₂' _ _ hq h₀ _) x₂
    rw [marked_step R hs hμ, marked_step (oldRow R) hs hμ, marked_step (probeRow R) hs hμ]
    unfold heat
    simp_rw [ih, edge_split, mul_add, Real.exp_add]
    change Real.log (∫ w, (fun z => f z.1 * h z.2) (coordinateSplit n k _ w)
        ∂vectorBrownianMeasure (n+k)) / c =
      Real.log (∫ w, f w ∂vectorBrownianMeasure n) / c +
      Real.log (∫ w, h w ∂vectorBrownianMeasure k) / c
    rw [(wiener_split n k).integral_comp
      (coordinateSplit n k Paper.BrownianSample).measurableEmbedding (fun z => f z.1 * h z.2),
      integral_prod_mul, Real.log_mul (integral_exp_pos hf).ne' (integral_exp_pos hh).ne', add_div]

private theorem potential_split {n k : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings (n+k)) (a : Level) (x : Fin (n+k) → ℝ) :
    rowPotential R g a x =
      rowPotential (oldRow R) (oldCouplings g) a (coordinateSplit n k ℝ x).1 +
      rowPotential (probeRow R) 0 a (coordinateSplit n k ℝ x).2 := by
  apply tendsto_nhds_unique (row_limit R hc hs hμ g a x)
  apply ((row_limit (oldRow R) (fun i => hc _) hs hμ (oldCouplings g) a _).add
    (row_limit (probeRow R) (fun i => hc _) hs hμ 0 a _)).congr'
  apply Eventually.of_forall
  intro l
  simp only [grid_marked]
  exact (marked_split R hzero hc hs hμ g _ (grid_antitone _ _) (by simp [rowGridLevel]) _ x).symm

private theorem marked_lower {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (q : ℕ → Level) (hq : Antitone q) (h₀ : q 0 = 1)
    (j : ℕ) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ markedGridPotential R g q j x := by
  induction j generalizing x with
  | zero =>
    let σ : Configuration m := fun i => decide (0 ≤ x i)
    have hf : 0 ≤ ∑ i, x i * Paper.spinSign (σ i) := by
      apply Finset.sum_nonneg
      intro i _
      by_cases h : 0 ≤ x i
      · simp [σ, h, Paper.spinSign]
      · simp [σ, h, Paper.spinSign, (lt_of_not_ge h).le]
    have hb : -rowBondAbsSum R g ≤
        ∑ e : Edge m, (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
          Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) := by
      rw [rowBondAbsSum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro e _
      simpa only [abs_mul, Paper.abs_spinSign, mul_one] using
        neg_abs_le ((Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
          Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2))
    rw [markedGridPotential, ← Real.log_exp (-rowBondAbsSum R g)]
    exact Real.log_le_log (Real.exp_pos _) ((Real.exp_le_exp.mpr (by
      unfold rowEnergy
      linarith)).trans (Finset.single_le_sum (f := fun τ => Real.exp (rowEnergy R g x τ))
        (fun τ _ => (Real.exp_pos _).le) (Finset.mem_univ σ)))
  | succ j ih =>
    let a := q (j+1)
    let b := q j
    let c := Paper.parisiCDF R.μ a
    let U := markedGridPotential R g q j
    have hm := mass_pos R hs hμ a
    have hi := heat_integrable R hc g (hq (Nat.le_succ j)) hm.le (Paper.parisiCDF_le_one _ _)
      (measurable_markedGridPotential R g q j)
      (markedGridPotential_le_rowAnnealedTail R hc g q hq h₀ j) x
    rw [marked_step R hs hμ, heat]
    apply (le_div_iff₀ hm).2
    rw [mul_comm, ← Real.log_exp (c * -rowBondAbsSum R g)]
    apply Real.log_le_log (Real.exp_pos _)
    calc
      _ = ∫ _w, Real.exp (c * -rowBondAbsSum R g) ∂vectorBrownianMeasure m := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi
        (fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ih _) hm.le))

private theorem potential_bounds {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    -rowBondAbsSum R g ≤ rowPotential R g a x ∧ rowPotential R g a x ≤ rowAnnealedTail R g a x := by
  have h := row_limit R hc hs hμ g a x
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds h
    exact Eventually.of_forall fun j => by
      change -rowBondAbsSum R g ≤ gridPotential R g a _ _ x
      rw [grid_marked]
      exact marked_lower R hc hs hμ g _ (grid_antitone _ _) (by simp [rowGridLevel]) _ x
  · apply le_of_tendsto h
    exact Eventually.of_forall fun j => by
      have e := gridPotential_le_rowAnnealedTail R hc g a (2^j) (2^j) x
      rwa [grid_end a (pow_ne_zero _ (by norm_num))] at e

private theorem integrable_path {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Monotone (R.clock i))
    (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s) (g : Couplings m)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    IntegrableOn (fun q => rowPotential R g q (edgeField R a x w q)) (Ioo a b)
      (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
  let X (q : Level) := edgeField R a x w q
  have hX : Measurable X := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add ((Paper.continuous_canonicalBrownian (w i)).measurable.comp
      (((hc i).measurable.sub_const _).real_toNNReal))
  have hm : Measurable (fun q => rowPotential R g q (X q)) :=
    (Marked.measurable_rowPotential R (fun i => (hc i).measurable)).comp
      (measurable_const.prodMk (measurable_id.prodMk hX))
  have hcoord (i : Fin m) : ∃ M, ∀ q : Level, ‖X q i‖ ≤ M := by
    let f (u : ℝ≥0) := x i + Paper.canonicalBrownian u (w i)
    have hf : Continuous f := continuous_const.add (Paper.continuous_canonicalBrownian (w i))
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0))
      (b := (R.clock i 1 - R.clock i a).toNNReal)).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun q => hM _ ⟨zero_le, Real.toNNReal_le_toNNReal
      (sub_le_sub_right (hc i q.property.2) _)⟩⟩
  choose M hM using hcoord
  let S := univ.pi (fun i : Fin m => Icc (-M i) (M i))
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hxS (q : Level) : X q ∈ S := fun i _ => abs_le.mp (hM i q)
  have hC : Continuous (rowAnnealedTail R g 0) := by
    have hterm (σ : Configuration m) : Continuous (fun y => Real.exp (rowEnergy R g y σ)) :=
      Real.continuous_exp.comp (by unfold rowEnergy; fun_prop)
    unfold rowAnnealedTail
    have hp (y : Fin m → ℝ) : 1 + (∑ σ : Configuration m, Real.exp (rowEnergy R g y σ)) ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))
    exact ((continuous_const.add (continuous_finsetSum _ fun σ _ => hterm σ)).log hp).add continuous_const
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hC.continuousOn
  refine Integrable.of_bound hm.aestronglyMeasurable (max (rowBondAbsSum R g) B)
    (.of_forall fun q => ?_)
  obtain ⟨hlo, hup⟩ := potential_bounds R hc hs hμ g q (X q)
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨(neg_le_neg (le_max_left _ _)).trans hlo, hup.trans ?_⟩
  have hh : rowAnnealedTail R g q (X q) ≤ rowAnnealedTail R g 0 (X q) := by
    unfold rowAnnealedTail
    gcongr with i
    exact hc i q.property.1
  exact hh.trans ((le_abs_self _).trans ((hB _ (hxS q)).trans (le_max_right _ _)))

private theorem edge_density_split {n k : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings (n+k)) (a b : Level) (x : Fin (n+k) → ℝ) (w : VectorBrownianSample (n+k)) :
    rowEdgeDensity R (g,a,b,x) w =
      rowEdgeDensity (oldRow R) (oldCouplings g,a,b,(coordinateSplit n k ℝ x).1)
        (coordinateSplit n k _ w).1 *
      rowEdgeDensity (probeRow R) (0,a,b,(coordinateSplit n k ℝ x).2)
        (coordinateSplit n k _ w).2 := by
  let r := oldRow R
  let t := probeRow R
  let x₁ := (coordinateSplit n k ℝ x).1
  let x₂ := (coordinateSplit n k ℝ x).2
  let w₁ := (coordinateSplit n k Paper.BrownianSample w).1
  let w₂ := (coordinateSplit n k Paper.BrownianSample w).2
  by_cases hab : a = b
  · simp [rowEdgeDensity, hab]
  simp only [rowEdgeDensity, ite_eq_right hab]
  simp_rw [potential_split R hzero hc hs hμ g, edge_split]
  have h₁ := integrable_path r (fun i => hc _) hs hμ (oldCouplings g) a b x₁ w₁
  have h₂ := integrable_path t (fun i => hc _) hs hμ 0 a b x₂ w₂
  dsimp only [r, t, x₁, x₂, w₁, w₂] at h₁ h₂
  change Integrable _ ((QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)) at h₁ h₂
  rw [integral_add h₁ h₂, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [show (oldRow R).μ = R.μ from rfl, show (probeRow R).μ = R.μ from rfl,
    show (oldRow R).s = R.s from rfl, show (probeRow R).s = R.s from rfl]
  ring

private theorem gibbs_density_split {n k : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (g : Couplings (n+k)) (x : Fin (n+k) → ℝ) (σ : Configuration (n+k)) :
    gibbsDensity R (g,x) σ =
      gibbsDensity (oldRow R) (oldCouplings g,(coordinateSplit n k ℝ x).1) (coordinateSplit n k Bool σ).1 *
      gibbsDensity (probeRow R) (0,(coordinateSplit n k ℝ x).2) (coordinateSplit n k Bool σ).2 := by
  unfold gibbsDensity
  dsimp only
  rw [energy_split R hzero, Real.exp_add, partition_split R hzero, mul_div_mul_comm,
    ENNReal.ofReal_mul (by positivity)]

open FiniteTerminalGenealogy

private abbrev RowRecords (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :=
  Records (VectorBrownianSample m) (Configuration m) T

private instance reference_finite (m : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    IsFiniteMeasure (referenceContinuation m T) := by
  induction T with
  | leaf =>
    change IsFiniteMeasure (Measure.count : Measure (Configuration m))
    infer_instance
  | fork T U hT hU =>
    let := hT
    let := hU
    rw [referenceContinuation]
    infer_instance
  | advance T hT =>
    let := hT
    rw [referenceContinuation]
    infer_instance

private def continuationDensity {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (z : RowEntrance m) :
    Records (VectorBrownianSample m) (Configuration m) T → ℝ≥0∞ :=
  match T with
  | .leaf => gibbsDensity R z
  | .fork S T => fun y => continuationDensity R q S z y.1 * continuationDensity R q T z y.2
  | @FiniteTerminalGenealogy.advance d T => fun y =>
    rowEdgeDensity R (z.1,q (d+1),q d,z.2) y.1 *
      continuationDensity R q T (advanceRowEntrance R (q (d+1)) (q d) (z,y.1)) y.2
termination_by structural T

private theorem continuationDensity_finite {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (z : RowEntrance m)
    (y : Records (VectorBrownianSample m) (Configuration m) T) :
    continuationDensity R q T z y ≠ ⊤ := by
  induction T generalizing z with
  | leaf => exact ENNReal.ofReal_ne_top
  | fork S T hS hT =>
    rw [continuationDensity]
    exact ENNReal.mul_ne_top (hS _ _) (hT _ _)
  | advance T hT =>
    rw [continuationDensity]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hT _ _)

private theorem measurable_continuationDensity {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hclock : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j) :
    Measurable (Function.uncurry (continuationDensity R q T)) := by
  induction T with
  | leaf =>
    apply measurable_from_prod_countable_left
    intro σ
    change Measurable (fun z : RowEntrance m => gibbsDensity R z σ)
    unfold gibbsDensity
    exact ((measurable_rowEnergy R σ).exp.div
      (Finset.measurable_sum _ fun τ _ => (measurable_rowEnergy R τ).exp)).ennreal_ofReal
  | fork S T hS hT =>
    simp only [continuationDensity]
    exact (hS.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (hT.comp (measurable_fst.prodMk measurable_snd.snd))
  | @advance d T hT =>
    have hE := measurable_rowEdgeDensity R hclock (Marked.measurable_rowPotential R hclock)
    simp only [continuationDensity]
    exact (hE.comp ((measurable_fst.fst.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_fst.snd))).prodMk measurable_snd.fst)).mul
      (hT.comp (((measurable_advanceRowEntrance R (q (d+1)) (q d)).comp
        (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd))

private theorem bind_density {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [SigmaFinite P] [IsFiniteMeasure Q]
    (f : A → ℝ≥0∞) (g : A × B → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hF : ∀ x, f x ≠ ⊤) (hG : ∀ y, g y ≠ ⊤) :
    (P.withDensity f).bind (fun a => (Q.withDensity (fun b => g (a,b))).map (Prod.mk a)) =
      (P.prod Q).withDensity (fun y => f y.1 * g y) := by
  let κ := (Kernel.const A Q).withDensity (Function.curry g)
  have hg' : Measurable (Function.uncurry (Function.curry g)) := hg
  have : IsSFiniteKernel κ :=
    Kernel.isSFiniteKernel_withDensity_of_isFiniteKernel _ (fun a b => hG (a,b))
  have : SigmaFinite (P.withDensity f) := SigmaFinite.withDensity_of_ne_top' hF
  have he (a : A) : κ a = Q.withDensity (fun b => g (a,b)) :=
    Kernel.withDensity_apply _ hg' a
  have hbind :
      (P.withDensity f).bind (fun a => (Q.withDensity (fun b => g (a,b))).map (Prod.mk a)) =
        (P.withDensity f).bind (fun a => (κ a).map (Prod.mk a)) :=
    congrArg (Measure.bind (P.withDensity f)) (funext fun a =>
      congrArg (Measure.map (Prod.mk a)) (he a).symm)
  refine hbind.trans ((measure_compProd_eq_bind_record (P.withDensity f) κ).symm.trans ?_)
  apply Measure.ext_of_lintegral
  intro u hu
  have hpair : Measurable (fun y : A × B => f y.1 * g y) :=
    (hf.comp measurable_fst).mul hg
  rw [Measure.lintegral_compProd hu, lintegral_withDensity_eq_lintegral_mul (P.prod Q) hpair hu]
  let U (z : A × B) := g z * u z
  have hU : Measurable U := hg.mul hu
  have h (a : A) : (∫⁻ b, u (a,b) ∂κ a) = ∫⁻ b, U (a,b) ∂Q := by
    rw [he]
    have h₁ : Measurable (fun b : B => g (a,b)) := hg.comp measurable_prodMk_left
    have h₂ : Measurable (fun b : B => u (a,b)) := hu.comp measurable_prodMk_left
    exact lintegral_withDensity_eq_lintegral_mul _ h₁ h₂
  simp_rw [h]
  have hI : Measurable (fun a : A => ∫⁻ b, U (a,b) ∂Q) := hU.lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hI]
  change (∫⁻ a, f a * (∫⁻ b, U (a,b) ∂Q) ∂P) =
    ∫⁻ z, (f z.1 * g z) * u z ∂P.prod Q
  have hterm : Measurable (fun z : A × B => (f z.1 * g z) * u z) := hpair.mul hu
  rw [lintegral_prod _ hterm.aemeasurable]
  apply lintegral_congr
  intro a
  have hm : Measurable (fun b : B => U (a,b)) := hU.comp measurable_prodMk_left
  rw [← lintegral_const_mul _ hm]
  exact lintegral_congr fun b => (mul_assoc _ _ _).symm

private theorem continuation_withDensity {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hclock : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j) (z : RowEntrance m) :
    treeContinuation R z.1 q T z.2 =
      (referenceContinuation m T).withDensity (continuationDensity R q T z) := by
  induction T generalizing z with
  | leaf => rfl
  | fork S T hS hT =>
    rw [treeContinuation, hS, hT, referenceContinuation, continuationDensity]
    exact prod_withDensity ((measurable_continuationDensity R q hclock S).comp measurable_prodMk_left)
      ((measurable_continuationDensity R q hclock T).comp measurable_prodMk_left)
  | @advance d T hT =>
    rw [treeContinuation, referenceContinuation, continuationDensity]
    have he (w : VectorBrownianSample m) :
        treeContinuation R z.1 q T (edgeField R (q (d+1)) z.2 w (q d)) =
          (referenceContinuation m T).withDensity (continuationDensity R q T
            (advanceRowEntrance R (q (d+1)) (q d) (z,w))) :=
      hT (advanceRowEntrance R (q (d+1)) (q d) (z,w))
    simp_rw [he]
    let f := rowEdgeDensity R (z.1,q (d+1),q d,z.2)
    have hf₀ : Measurable (fun w : VectorBrownianSample m => ((z.1,q (d+1),q d,z.2),w)) :=
      measurable_const.prodMk measurable_id
    have hf : Measurable f :=
      (measurable_rowEdgeDensity R hclock (Marked.measurable_rowPotential R hclock)).comp hf₀
    let g := fun y : VectorBrownianSample m × Records (VectorBrownianSample m) (Configuration m) T =>
      continuationDensity R q T (advanceRowEntrance R (q (d+1)) (q d) (z,y.1)) y.2
    have hg : Measurable g := (measurable_continuationDensity R q hclock T).comp
      (((measurable_advanceRowEntrance R (q (d+1)) (q d)).comp
        (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    exact bind_density (vectorBrownianMeasure m) (referenceContinuation m T) f g hf hg
      (fun _ => ENNReal.ofReal_ne_top) (fun y =>
        continuationDensity_finite R q T (advanceRowEntrance R (q (d+1)) (q d) (z,y.1)) y.2)

private def rootDensity {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (R.s * rowPotential R g 0 0) / rootNormalizer R)

private theorem measurable_rootDensity {m : ℕ} (R : CascadeRow m) (hc : ∀ i, Measurable (R.clock i)) :
    Measurable (rootDensity R) := by
  have hz : Measurable (fun g : Couplings m => (g, (0 : Level), (0 : Fin m → ℝ))) :=
    measurable_id.prodMk (measurable_const.prodMk measurable_const)
  have hU := (Marked.measurable_rowPotential R hc).comp hz
  unfold rootDensity
  exact ((measurable_const.mul hU).exp.div_const _).ennreal_ofReal

private theorem raw_withDensity {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hc : ∀ i, Measurable (R.clock i)) (T : FiniteTerminalGenealogy j) :
    rawLaw R q T = ((couplingLaw m).prod (referenceContinuation m T)).withDensity
      (fun y => rootDensity R y.1 * continuationDensity R q T (y.1,0) y.2) := by
  let P : Measure (Couplings m) := couplingLaw m
  let Q : Measure (RowRecords m T) := referenceContinuation m T
  let d (y : Couplings m × RowRecords m T) := continuationDensity R q T (y.1,0) y.2
  have harg : Measurable (fun y : Couplings m × RowRecords m T =>
      ((y.1,(0 : Fin m → ℝ)),y.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hd : Measurable d := (measurable_continuationDensity R q hc T).comp harg
  have hfin (y : Couplings m × RowRecords m T) : d y ≠ ⊤ :=
    continuationDensity_finite R q T (y.1,0) y.2
  have hmap (g : Couplings m) : (treeContinuation R g q T 0).map (Prod.mk g) =
      (Q.withDensity (fun y => d (g,y))).map (Prod.mk g) :=
    congrArg (Measure.map (Prod.mk g)) (continuation_withDensity R q hc T (g,0))
  have he : rawLaw R q T =
      (rowRoot R).bind (fun g => (Q.withDensity (fun y => d (g,y))).map (Prod.mk g)) :=
    congrArg (Measure.bind (rowRoot R)) (funext hmap)
  exact he.trans (bind_density P Q (rootDensity R) d (measurable_rootDensity R hc) hd
    (fun _ => ENNReal.ofReal_ne_top) hfin)

private def interchange {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : (A × B) × (C × D) ≃ᵐ (A × C) × (B × D) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun z : (A × B) × (C × D) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : (A × C) × (B × D) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
    fun_prop

private def recordSplit (n k : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    RowRecords (n+k) T ≃ᵐ RowRecords n T × RowRecords k T :=
  match T with
  | .leaf => coordinateSplit n k Bool
  | .fork S T => ((recordSplit n k S).prodCongr (recordSplit n k T)).trans interchange
  | .advance T => ((coordinateSplit n k Paper.BrownianSample).prodCongr (recordSplit n k T)).trans interchange
termination_by structural T

private theorem count_split (n k : ℕ) :
    MeasurePreserving (coordinateSplit n k Bool) Measure.count (Measure.count.prod Measure.count) := by
  refine ⟨(coordinateSplit n k Bool).measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (coordinateSplit n k Bool).measurable, lintegral_count,
    lintegral_prod _ hf.aemeasurable]
  simp only [lintegral_count, tsum_fintype]
  simpa only [MeasurableEquiv.coe_toEquiv, Fintype.sum_prod_type] using
    (coordinateSplit n k Bool).toEquiv.sum_comp f

private theorem reference_split (n k : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    MeasurePreserving (recordSplit n k T) (referenceContinuation (n+k) T)
      ((referenceContinuation n T).prod (referenceContinuation k T)) := by
  induction T with
  | leaf => exact count_split n k
  | fork S T hS hT =>
    rw [recordSplit, referenceContinuation, referenceContinuation, referenceContinuation]
    exact (measurePreserving_product_interchange (referenceContinuation n S) (referenceContinuation k S)
      (referenceContinuation n T) (referenceContinuation k T)).comp (hS.prod hT)
  | advance T hT =>
    rw [recordSplit, referenceContinuation, referenceContinuation, referenceContinuation]
    exact (measurePreserving_product_interchange (vectorBrownianMeasure n) (vectorBrownianMeasure k)
      (referenceContinuation n T) (referenceContinuation k T)).comp ((wiener_split n k).prod hT)

private theorem continuation_density_split {n k j : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (g : Couplings (n+k)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j)
    (x : Fin (n+k) → ℝ) (y : RowRecords (n+k) T) :
    continuationDensity R q T (g,x) y =
      continuationDensity (oldRow R) q T (oldCouplings g,(coordinateSplit n k ℝ x).1)
        (recordSplit n k T y).1 *
      continuationDensity (probeRow R) q T (0,(coordinateSplit n k ℝ x).2)
        (recordSplit n k T y).2 := by
  induction T generalizing x with
  | leaf => exact gibbs_density_split R hzero g x y
  | fork S T hS hT =>
    let y₁ := recordSplit n k S y.1
    let y₂ := recordSplit n k T y.2
    let z₁ := (oldCouplings g, (coordinateSplit n k ℝ x).1)
    let z₂ : RowEntrance k := (0, (coordinateSplit n k ℝ x).2)
    change continuationDensity R q S (g,x) y.1 * continuationDensity R q T (g,x) y.2 =
      (continuationDensity (oldRow R) q S z₁ y₁.1 * continuationDensity (oldRow R) q T z₁ y₂.1) *
      (continuationDensity (probeRow R) q S z₂ y₁.2 * continuationDensity (probeRow R) q T z₂ y₂.2)
    rw [hS, hT]
    ac_rfl
  | @advance d T hT =>
    let a := q (d+1)
    let b := q d
    let w₁ := (coordinateSplit n k Paper.BrownianSample y.1).1
    let w₂ := (coordinateSplit n k Paper.BrownianSample y.1).2
    let y' := recordSplit n k T y.2
    let x₁ := (coordinateSplit n k ℝ x).1
    let x₂ := (coordinateSplit n k ℝ x).2
    change rowEdgeDensity R (g,a,b,x) y.1 *
        continuationDensity R q T (g,edgeField R a x y.1 b) y.2 =
      (rowEdgeDensity (oldRow R) (oldCouplings g,a,b,x₁) w₁ *
        continuationDensity (oldRow R) q T (oldCouplings g,edgeField (oldRow R) a x₁ w₁ b) y'.1) *
      (rowEdgeDensity (probeRow R) (0,a,b,x₂) w₂ *
        continuationDensity (probeRow R) q T (0,edgeField (probeRow R) a x₂ w₂ b) y'.2)
    rw [edge_density_split R hzero hc hs hμ, hT, edge_split]
    ac_rfl

private def rawSplit (n k : ℕ) {j : ℕ} (T : FiniteTerminalGenealogy j) :
    Couplings (n+k) × RowRecords (n+k) T ≃ᵐ
      (Couplings (n+k) × RowRecords n T) × RowRecords k T :=
  ((MeasurableEquiv.refl _).prodCongr (recordSplit n k T)).trans MeasurableEquiv.prodAssoc.symm

private theorem map_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} (e : A ≃ᵐ B) (hp : MeasurePreserving e P Q)
    (f : B → ℝ≥0∞) (hf : Measurable f) :
    (P.withDensity (f ∘ e)).map e = Q.withDensity f := by
  apply Measure.ext_of_lintegral
  intro u hu
  rw [lintegral_map hu e.measurable]
  change (∫⁻ a, (u ∘ e) a ∂P.withDensity (f ∘ e)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hf.comp e.measurable)
    (hu.comp e.measurable), lintegral_withDensity_eq_lintegral_mul _ hf hu]
  exact hp.lintegral_comp (hf.mul hu)

private theorem raw_product {n k j : ℕ} (R : CascadeRow (n+k))
    (hzero : ∀ e : Edge (n+k), n ≤ e.1.2.val → R.bondVar e = 0 ∧ R.bondShift e = 0)
    (hc : ∀ i, Monotone (R.clock i)) (hs : 0 < R.s) (hμ : R.μ ∈ scalarFloor R.s)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :
    ∃ (P : Measure (Couplings (n+k) × RowRecords n T)) (Q : Measure (RowRecords k T)),
      SFinite P ∧ SFinite Q ∧ (rawLaw R q T).map (rawSplit n k T) = P.prod Q := by
  let P := (couplingLaw (n+k)).prod (referenceContinuation n T)
  let Q := referenceContinuation k T
  let f (z : Couplings (n+k) × RowRecords n T) :=
    rootDensity R z.1 * continuationDensity (oldRow R) q T (oldCouplings z.1,0) z.2
  let h (y : RowRecords k T) := continuationDensity (probeRow R) q T (0,0) y
  have hc' (i : Fin (n+k)) : Measurable (R.clock i) := (hc i).measurable
  have hgm : Measurable (oldCouplings : Couplings (n+k) → Couplings n) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hf : Measurable f := ((measurable_rootDensity R hc').comp measurable_fst).mul
    ((measurable_continuationDensity (oldRow R) q (fun i => hc' _) T).comp
      (((hgm.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd))
  have hh : Measurable h := (measurable_continuationDensity (probeRow R) q (fun i => hc' _) T).comp
    (measurable_const.prodMk measurable_id)
  have : SigmaFinite (P.withDensity f) := SigmaFinite.withDensity_of_ne_top' fun z =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (continuationDensity_finite (oldRow R) q T (oldCouplings z.1,0) z.2)
  have : SigmaFinite (Q.withDensity h) := SigmaFinite.withDensity_of_ne_top' fun z =>
    continuationDensity_finite (probeRow R) q T (0,0) z
  refine ⟨P.withDensity f, Q.withDensity h, inferInstance, inferInstance, ?_⟩
  have hp : MeasurePreserving (rawSplit n k T)
      ((couplingLaw (n+k)).prod (referenceContinuation (n+k) T)) (P.prod Q) :=
    ((measurePreserving_prodAssoc (couplingLaw (n+k)) (referenceContinuation n T) Q).symm
      MeasurableEquiv.prodAssoc).comp ((MeasurePreserving.id _).prod (reference_split n k T))
  let F (y : (Couplings (n+k) × RowRecords n T) × RowRecords k T) := f y.1 * h y.2
  have hm : Measurable F := (hf.comp measurable_fst).mul (hh.comp measurable_snd)
  have hd (z : Couplings (n+k) × RowRecords (n+k) T) :
      rootDensity R z.1 * continuationDensity R q T (z.1,0) z.2 =
        (F ∘ rawSplit n k T) z := by
    rw [continuation_density_split R hzero hc hs hμ]
    exact (mul_assoc _ _ _).symm
  have hr := raw_withDensity R q hc' T
  have he := funext hd
  rw [he] at hr
  calc
    _ = _ := congrArg (fun μ => μ.map (rawSplit n k T)) hr
    _ = (P.prod Q).withDensity F := map_density (rawSplit n k T) hp F hm
    _ = _ := (prod_withDensity (μ := P) (ν := Q) hf hh).symm

private theorem covariance_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [SFinite P] [SFinite Q] [IsProbabilityMeasure (P.prod Q)]
    (f : A → ℝ) (g : B → ℝ) :
    (∫ z, g z.2 * f z.1 ∂P.prod Q) -
      (∫ z, g z.2 ∂P.prod Q) * (∫ z, f z.1 ∂P.prod Q) = 0 := by
  have hmass : P.real univ * Q.real univ = 1 := by
    rw [← measureReal_prod_prod, univ_prod_univ, probReal_univ]
  simp_rw [mul_comm (g _) (f _)]
  rw [integral_prod_mul, integral_fun_fst, integral_fun_snd]
  simp only [smul_eq_mul]
  linear_combination -(∫ a, f a ∂P) * (∫ b, g b ∂Q) * hmass

public theorem main : SKUpper.RawNormalizationStatement → SKUpper.RowPotentialJointContinuityStatement →
    SKUpper.ActiveProtectedZeroEndpointStatement := by
  intro normal _ D K trial domain p q hpq
  let n := D.N - 1
  let R := twoProbeRow D (fun _ => 0)
  let sch := protectedSchedule p q
  let ν := rawLaw R sch protectedTree
  let G := activeProtectedOriginal p q hpq.2.2
  have hν : IsProbabilityMeasure ν :=
    (normal D K trial domain.2.1 domain.2.2 (fun _ => 0)).2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hz (e : Edge (n+2)) (he : n ≤ e.1.2.val) : R.bondVar e = 0 ∧ R.bondShift e = 0 := by
    have he' : ¬ e.1.2.val < n := not_lt.mpr he
    have he'' : ¬ e.1.2.val < D.N - 1 := he'
    simp [R, twoProbeRow, he'']
  have hc : ∀ i, Monotone (R.clock i) := clock_mono D (schedule_posTime domain) _
  obtain ⟨P,Q,hP,hQ,hmap⟩ :=
    raw_product (n := n) (k := 2) R hz hc D.floorRange.1 D.profile.property sch protectedTree
  let := hP
  let := hQ
  let e := rawSplit n 2 protectedTree
  have hp : MeasurePreserving e ν (P.prod Q) := ⟨e.measurable, hmap⟩
  have : IsProbabilityMeasure (P.prod Q) := by
    rw [← hp.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).2 hν
  let f (z : Couplings (n+2) × RowRecords n protectedTree) :=
    let σ := spins protectedTree z.2
    clip (endpointWidth D.N)
      (QuantitativePaper.overlap n σ.2.1 σ.2.2 - expectedSelfOverlap D q) - clipMean D q
  let g (z : RowRecords 2 protectedTree) :=
    let σ := spins protectedTree z
    Paper.spinSign (σ.1.1 0) * Paper.spinSign (σ.1.2 0)
  have hface : sourceFace 0 0 = (fun _ => 0) := by
    funext i
    fin_cases i <;> simp [sourceFace, sourceParameter]
  rw [activePureRow, activeRowValue, hface]
  change (∫ z, g (e z).2 * f (e z).1 ∂ν) - (∫ z, g (e z).2 ∂ν) * (∫ z, f (e z).1 ∂ν) = 0
  rw [hp.integral_comp' (fun z => g z.2 * f z.1), hp.integral_comp' (fun z => g z.2),
    hp.integral_comp' (fun z => f z.1)]
  exact covariance_prod P Q f g

end SKUpper.W.K_III_2_3_protected_zero_a8ab940c2d08
