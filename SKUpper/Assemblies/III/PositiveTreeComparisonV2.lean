module
public import SKUpper.Assemblies.III.CompensatedSourceV2

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal

namespace SKUpper
open FourPapersCommon QuantitativePaper

private theorem sourceAxis_self (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  simp [sourceAxis, sourceParameter]

private theorem sourceAxis_update (ζ : SourceParameters) (color : Fin 2) (x : Level) :
    sourceAxis ζ color (x : ℝ) = Function.update ζ color x := by
  simp [sourceAxis, sourceParameter]

private theorem exp_comparison_increasing {f d : ℝ → ℝ} {C : ℝ}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (d t) (Icc 0 1) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, d t ≤ C * f t)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    f y ≤ Real.exp (C * (y - x)) * f x := by
  let g := fun t => Real.exp (-C * t) * f t
  let g' := fun t => Real.exp (-C * t) * (d t - C * f t)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    have he := ((hasDerivAt_id t).const_mul (-C)).exp.hasDerivWithinAt (s := Icc 0 1)
    convert he.fun_mul (hderiv t ht) using 1
    · simp only [g, id_eq]
    · simp only [g', id_eq, mul_one]
      ring
  have hm : AntitoneOn g (Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).mono interior_subset)
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hbound t (interior_subset ht))))
  have hh := mul_le_mul_of_nonneg_left (hm hx hy hxy) (Real.exp_pos (C * y)).le
  change Real.exp (C * y) * (Real.exp (-C * y) * f y) ≤
    Real.exp (C * y) * (Real.exp (-C * x) * f x) at hh
  rw [← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add] at hh
  simpa only [show C * y + -C * y = 0 by ring,
    show C * y + -C * x = C * (y - x) by ring, Real.exp_zero, one_mul] using hh

private theorem exp_comparison_closed {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, HasDerivWithinAt f d (Icc 0 1) t ∧ |d| ≤ C * f t)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    f x ≤ Real.exp C * f y := by
  let d := fun t => derivWithin f (Icc 0 1) t
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (d t) (Icc 0 1) t ∧ |d t| ≤ C * f t := by
    obtain ⟨a, ha, hab⟩ := hderiv t ht
    simpa only [d, ha.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] using And.intro ha hab
  rcases le_total y x with h | h
  · apply (exp_comparison_increasing (fun t ht => (hd t ht).1)
      (fun t ht => (le_abs_self _).trans (hd t ht).2) hy hx h).trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hx.2, hy.1]))
      (hnonneg y hy)
  · let reflect := fun t : ℝ => 1 - t
    have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : reflect t ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (f ∘ reflect) (-d (reflect t)) (Icc 0 1) t := by
      have hlin : HasDerivAt reflect (-1) t := by
        simpa [reflect] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      simpa only [mul_neg_one] using ((hd (reflect t) (hr t ht)).1.comp t
        hlin.hasDerivWithinAt (fun z hz => hr z hz))
    have hc := exp_comparison_increasing hder
      (fun t ht => (neg_le_abs _).trans (hd (reflect t) (hr t ht)).2)
      (hr y hy) (hr x hx) (show reflect y ≤ reflect x by dsimp [reflect]; linarith)
    change f (1 - (1 - x)) ≤ Real.exp (C * (1 - x - (1 - y))) * f (1 - (1 - y)) at hc
    simp only [sub_sub_cancel] at hc
    apply hc.trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hy.2, hx.1]))
      (hnonneg y hy)

private theorem positiveTreeComparison_of_axisDerivativeBound
    (hderiv : ∀ (β : ℝ), 1 < β → ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 < C ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        D.β = β → sourceTestDomain D K tag →
      ∀ (H : HistoryTree k) (P : SourceTest D k), (∀ σ, 0 ≤ P σ) →
      ∀ (ζ : SourceParameters) (color : Fin 2), ∃ d : ℝ,
        HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
          d (Icc 0 1) (ζ color : ℝ) ∧ |d| ≤ C * originalTestValue D ζ H.original P) :
    CompensatedSourcePositiveTreeComparisonStatement := by
  intro β hβ k hk
  obtain ⟨C, hC, haxis⟩ := hderiv β hβ k hk
  refine ⟨C, hC, ?_⟩
  intro D K tag hD hdomain H P hP
  let F := fun ζ => originalTestValue D ζ H.original P
  have hn (ζ : SourceParameters) : 0 ≤ F ζ := integral_nonneg (fun _ => hP _)
  have hd := haxis D K tag hD hdomain H P hP
  have hc (ζ : SourceParameters) (color : Fin 2) (x y : Level) :
      F (sourceAxis ζ color x) ≤ Real.exp C * F (sourceAxis ζ color y) := by
    apply exp_comparison_closed (f := fun t => F (sourceAxis ζ color t)) hC.le
      (fun t _ => hn _) _ x.property y.property
    intro t ht
    let z := sourceAxis ζ color t
    have hzt : z color = (⟨t, ht⟩ : Level) := by
      simpa only [z, sourceAxis_update ζ color (⟨t, ht⟩ : Level)] using
        Function.update_self color (⟨t, ht⟩ : Level) ζ
    have hz (u : ℝ) : sourceAxis z color u = sourceAxis ζ color u := by
      simp [z, sourceAxis, Function.update_idem]
    obtain ⟨d, hd', hb⟩ := hd z color
    refine ⟨d, ?_, hb⟩
    simpa only [hz, hzt] using hd'
  refine ⟨hd, hc, ?_⟩
  intro ζ η
  let z := sourceAxis ζ 0 (η 0 : ℝ)
  have he : sourceAxis z 1 (η 1 : ℝ) = η := by
    rw [sourceAxis_update, show z = Function.update ζ 0 (η 0) from sourceAxis_update ..]
    funext color
    fin_cases color <;> simp [Function.update]
  change F ζ ≤ Real.exp (2 * C) * F η
  have h0 : F ζ ≤ Real.exp C * F z := by
    simpa only [sourceAxis_self] using hc ζ 0 (ζ 0) (η 0)
  have h1 : F z ≤ Real.exp C * F η := by
    simpa only [sourceAxis_self, he] using hc z 1 (z 1) (η 1)
  calc
    F ζ ≤ Real.exp C * F z := h0
    _ ≤ Real.exp C * (Real.exp C * F η) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (2 * C) * F η := by rw [← mul_assoc, ← Real.exp_add, two_mul]

private theorem sourceTestDomain_positiveTime {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private theorem monotoneOn_gapInterpolation {A : Set ℝ} {f : ℝ → ℝ}
    (hA : IsCompact A) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (hf : MonotoneOn f A) :
    MonotoneOn (fun x => if x ∈ A then f x else
      f (sSup (A ∩ Iic x)) + (x - sSup (A ∩ Iic x)) / (sInf (A ∩ Ici x) - sSup (A ∩ Iic x)) *
        (f (sInf (A ∩ Ici x)) - f (sSup (A ∩ Iic x)))) (Icc (0 : ℝ) 1) := by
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

private theorem anchorMean_monotoneOn (D : Trial) (hρ : 0 < D.ρ) :
    MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hmem (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy
  · rfl
  have hx₁ : x ≠ 1 := ne_of_lt (hxy.trans_le hy.2)
  have hy₀ : y ≠ 0 := ne_of_gt (hx.1.trans_lt hxy)
  by_cases h₀ : x = 0 <;> by_cases h₁ : y = 1
  · simp [anchorMean, h₀, h₁]
  · simp [anchorMean, h₀, h₁, hy₀, (hmem _).1]
  · simp [anchorMean, h₀, h₁, hx₁, (hmem _).2]
  · simpa only [anchorMean, ite_eq_right hx₁, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right hy₀] using
      hmono (monotone_projIcc (show (0 : ℝ) ≤ 1 by norm_num) hxy.le)

private theorem extendedMean_monotone (D : Trial) (hρ : 0 < D.ρ) : Monotone (extendedMean D) := by
  have hclosed : IsClosed (clockAnchors D) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hm := monotoneOn_gapInterpolation hcompact (by simp [clockAnchors]) (by simp [clockAnchors])
    ((anchorMean_monotoneOn D hρ).mono hsub)
  exact fun q r hqr => hm q.property r.property hqr

private theorem extendedMean_endpoints (D : Trial) : extendedMean D 0 = 0 ∧ extendedMean D 1 = 1 := by
  constructor <;> simp [extendedMean, clockAnchors, anchorMean]

private theorem extendedMean_increment {D : Trial} (hρ : 0 < D.ρ) {a b : Level} (hab : a ≤ b) :
    extendedMean D b - extendedMean D a ∈ Icc (0 : ℝ) 1 := by
  have hm := extendedMean_monotone D hρ
  have ha := hm (show 0 ≤ a from a.property.1)
  have hb := hm (show b ≤ 1 from b.property.2)
  rw [(extendedMean_endpoints D).1] at ha
  rw [(extendedMean_endpoints D).2] at hb
  exact ⟨sub_nonneg.mpr (hm hab), (sub_le_self _ ha).trans hb⟩

private theorem incidentVariance_bounds (D : Trial) : 0 ≤ incidentVariance D ∧ incidentVariance D ≤ D.β^2 := by
  have hN : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have htime : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hv : 0 ≤ D.β^2 * oldTime D := mul_nonneg (sq_nonneg _) htime
  have hfrac : ((D.N : ℝ) - 1) / (D.N : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  constructor
  · unfold incidentVariance
    exact div_nonneg (mul_nonneg hv (by linarith)) (by linarith)
  · rw [incidentVariance, mul_div_assoc]
    calc
      _ ≤ D.β^2 * oldTime D * 1 := mul_le_mul_of_nonneg_left hfrac hv
      _ ≤ D.β^2 := by simpa only [mul_one] using
        mul_le_of_le_one_right (sq_nonneg D.β) (oldTimeBound D)

private theorem twoProbeRow_probeClock (D : Trial) (ζ : SourceParameters) (color : Fin 2) (q : Level) :
    (twoProbeRow D ζ).clock (probeSite D color) q =
      fieldSpeed D.β D.ρ * (q : ℝ) + (1 - (ζ color : ℝ)) * incidentVariance D * extendedMean D q := by
  fin_cases color <;> simp [twoProbeRow, probeSite]

private theorem twoProbeRow_incidentBondVar (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin (D.N - 1)) :
    (twoProbeRow D ζ).bondVar (sourceEdge D color i) = (ζ color : ℝ) * incidentVariance D / (D.N - 1 : ℕ) := by
  fin_cases color <;> simp [twoProbeRow, sourceEdge, i.isLt]

private theorem twoProbeRow_incidentBudget (D : Trial) (hn : 2 ≤ D.N) (ζ : SourceParameters)
    (color : Fin 2) :
    ∑ i : Fin (D.N - 1), (twoProbeRow D ζ).bondVar (sourceEdge D color i) =
      (ζ color : ℝ) * incidentVariance D := by
  have hp : ((D.N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show D.N - 1 ≠ 0 by omega)
  simp_rw [twoProbeRow_incidentBondVar]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem twoProbeRow_clockIncrement {D : Trial} (hρ : 0 < D.ρ) (ζ : SourceParameters)
    (color : Fin 2) {a b : Level} (hab : a ≤ b) :
    (twoProbeRow D ζ).clock (probeSite D color) b - (twoProbeRow D ζ).clock (probeSite D color) a =
      fieldSpeed D.β D.ρ * ((b : ℝ) - a) + (1 - (ζ color : ℝ)) * incidentVariance D *
        (extendedMean D b - extendedMean D a) ∧
    (1 - (ζ color : ℝ)) * incidentVariance D * (extendedMean D b - extendedMean D a) ∈ Icc (0 : ℝ) (D.β^2) := by
  refine ⟨?_, ?_⟩
  · rw [twoProbeRow_probeClock, twoProbeRow_probeClock]
    ring
  · have hζ := (ζ color).property
    have hinc := extendedMean_increment hρ hab
    obtain ⟨hvar₀, hvar₁⟩ := incidentVariance_bounds D
    have hnonneg := sub_nonneg.mpr hζ.2
    refine ⟨mul_nonneg (mul_nonneg hnonneg hvar₀) hinc.1, ?_⟩
    refine (mul_le_of_le_one_right (mul_nonneg hnonneg hvar₀) hinc.2).trans ?_
    exact (mul_le_of_le_one_left hvar₀ (sub_le_self _ hζ.1)).trans hvar₁

private theorem edgeField_endpoint_law {m : ℕ} (R : CascadeRow m) (a b : Level) (x : Fin m → ℝ) :
    (vectorBrownianMeasure m).map (fun w => edgeField R a x w b) =
      Measure.pi (fun i => gaussianReal (x i) (R.clock i b - R.clock i a).toNNReal) := by
  let t := fun i => (R.clock i b - R.clock i a).toNNReal
  let F := fun (i : Fin m) (w : Paper.BrownianSample) => x i + Paper.canonicalBrownian (t i) w
  have h (i : Fin m) : HasLaw (F i) (gaussianReal (x i) (t i)) Paper.canonicalBrownianMeasure := by
    simpa only [F, zero_add] using
      gaussianReal_const_add (Paper.isBrownianReal_canonicalBrownian.hasLaw_eval (t i)) (x i)
  change (Measure.pi (fun _ : Fin m => Paper.canonicalBrownianMeasure)).map
    (fun w i => F i (w i)) = Measure.pi (fun i => gaussianReal (x i) (t i))
  rw [Measure.pi_map_pi (fun i => (h i).aemeasurable)]
  exact congrArg Measure.pi (funext fun i => (h i).map_eq)

private theorem gridPotential_measurable_field {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (K j : ℕ) : Measurable (gridPotential R g a K j) := by
  induction j with
  | zero =>
    simp only [gridPotential, rowEnergy]
    fun_prop
  | succ j ih =>
    let cut := fun i : ℕ => projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - (a : ℝ)) * i / K)
    have hm : Measurable (fun z : (Fin m → ℝ) × VectorBrownianSample m =>
        edgeField R (cut (j + 1)) z.1 z.2 (cut j)) := by
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply i).comp measurable_fst).add
        ((Paper.measurable_canonicalBrownian _).comp ((measurable_pi_apply i).comp measurable_snd))
    have hu := ih.comp hm
    change Measurable (fun x => gridPotential R g a K (j + 1) x)
    simp only [gridPotential]
    split
    · exact hu.stronglyMeasurable.integral_prod_right'.measurable
    · exact (hu.const_mul _).exp.stronglyMeasurable.integral_prod_right'.measurable.log.div_const _

private theorem gridPotential_gaussian_step {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (K j : ℕ) (x : Fin m → ℝ) :
    let cut := fun i : ℕ => projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - (a : ℝ)) * i / K)
    let l := cut (j + 1)
    let r := cut j
    let s := Paper.parisiCDF R.μ l
    let μ := Measure.pi (fun i => gaussianReal (x i) (R.clock i r - R.clock i l).toNNReal)
    let u := gridPotential R g a K j
    gridPotential R g a K (j + 1) x =
      if s = 0 then ∫ y, u y ∂μ else Real.log (∫ y, Real.exp (s * u y) ∂μ) / s := by
  dsimp only
  let cut := fun i : ℕ => projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - (a : ℝ)) * i / K)
  let f := fun w => edgeField R (cut (j + 1)) x w (cut j)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (Paper.measurable_canonicalBrownian _ |>.comp (measurable_pi_apply i)).const_add _
  have hg := gridPotential_measurable_field R g a K j
  have hμ := edgeField_endpoint_law R (cut (j + 1)) (cut j) x
  rw [gridPotential]
  split_ifs
  · rw [← hμ, integral_map hf.aemeasurable hg.aestronglyMeasurable]
  · rw [← hμ, integral_map hf.aemeasurable ((hg.const_mul _).exp.aestronglyMeasurable)]

private theorem overlap_abs_le_one (n : ℕ) (σ τ : Configuration n) : |overlap n σ τ| ≤ 1 := by
  have hs : |∑ i, Paper.spinSign (σ i) * Paper.spinSign (τ i)| ≤ (n : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul, Paper.abs_spinSign, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [overlap, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  rw [div_mul_eq_mul_div, one_mul]
  exact div_self_le_one _

private theorem abs_integral_le_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M * μ.real univ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
    (μ := μ) (f := f) (C := M) (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hf x)

private theorem addressRankMeasure_finite (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    IsFiniteMeasure (addressRankMeasure D T) := by
  let _ : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
  let m := fun i : Fin (v + 1) =>
    ENNReal.ofReal (((outgoingCount T i : ℝ) - 1) * cdf D (T.level i)) •
      (Measure.dirac (.inl i) : Measure (AddressChoice v))
  let _ : ∀ i, IsFiniteMeasure (m i) := fun i =>
    (Measure.dirac (Sum.inl i) : Measure (AddressChoice v)).smul_finite ENNReal.ofReal_ne_top
  change IsFiniteMeasure (∑ i : Fin (v + 1), (m i +
    ((freeRanks D.s).restrict {w | legalAddress T (i, freeQuantile D w)}).map (fun w => .inr (i, w))))
  infer_instance

private theorem freeRanks_mass (D : Trial) : (freeRanks D.s).real univ ≤ 1 := by
  have hs := D.floorRange
  rw [freeRanks, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by linarith [hs.2] : 0 ≤ 1 - D.s)]
  linarith [hs.1]

private theorem sum_fiber_card_mul {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → Prop) [DecidablePred p] (c : B → ℝ) :
    (∑ b : B, ((Finset.univ.filter (fun a => p a ∧ f a = b)).card : ℝ) * c b) =
      ∑ a : A, if p a then c (f a) else 0 := by
  calc
    _ = ∑ b : B, (∑ a : A, if p a ∧ f a = b then c b else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : p a
      · simp [h]
      · simp [h]

private theorem addressRankMeasure_mass (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    (addressRankMeasure D T).real univ = (k : ℝ) - D.s := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let c := fun i => cdf D (T.level i)
  let l := fun i => if i = 0 then D.s else c (T.parent i)
  have hfree : (freeRanks D.s).map (freeQuantile D) = ν :=
    QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hq : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hCDF (q : Level) : ν.real (Iic q) = cdf D q - D.s := by
    change ((freeMeasure D) {t : Level | (t : ℝ) ≤ (q : ℝ)}).toReal = cdf D q - D.s
    rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_cdf _ _ _ hs D.profile.property q.property]
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (scalarFloor_cdf_lower D.profile.property q.property.1))
  have hdeg (i : Fin (v + 1)) : 1 ≤ outgoingCount T i := by
    by_cases hi : T.level i = 1
    · obtain ⟨a, ha⟩ := T.occupied i hi
      have ha' : a ∈ Finset.univ.filter (fun a => T.terminal a = i) := by simp [ha]
      have hcard := Finset.card_pos.mpr ⟨a, ha'⟩
      unfold outgoingCount
      omega
    · obtain ⟨j, hj, hp⟩ := T.continues i (lt_of_le_of_ne le_top hi)
      have hj' : j ∈ Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i) := by simp [hj, hp]
      have hcard := Finset.card_pos.mpr ⟨j, hj'⟩
      unfold outgoingCount
      omega
  let μ := fun i : Fin (v + 1) =>
    ENNReal.ofReal (((outgoingCount T i : ℝ) - 1) * c i) •
      (Measure.dirac (.inl i) : Measure (AddressChoice v)) +
    ((freeRanks D.s).restrict {w | legalAddress T (i, freeQuantile D w)}).map (fun w => .inr (i, w))
  have hμφ (i : Fin (v + 1)) : μ i univ =
      ENNReal.ofReal (((outgoingCount T i : ℝ) - 1) * c i) + ν {q | legalAddress T (i, q)} := by
    have hmap : Measurable (fun w : ℝ => (Sum.inr (i, w) : AddressChoice v)) :=
      measurable_inr.comp (measurable_const.prodMk measurable_id)
    have hlegal : MeasurableSet {q : Level | legalAddress T (i, q)} := by
      change MeasurableSet ({T.level i} ∪ Ioo (T.level (T.parent i)) (T.level i))
      exact (measurableSet_singleton _).union measurableSet_Ioo
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
      (mem_univ _), mul_one, Measure.map_apply hmap MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    rw [← hfree, Measure.map_apply hq hlegal]
    rfl
  have hqmass (i : Fin (v + 1)) : ν.real {q | legalAddress T (i, q)} = c i - l i := by
    by_cases hi : i = 0
    · subst i
      have he : {q : Level | legalAddress T (0, q)} = Iic (0 : Level) := by
        ext q
        change (q = T.level 0 ∨ q ∈ Ioo (T.level (T.parent 0)) (T.level 0)) ↔ q ≤ 0
        rw [T.rootParent, T.rootLevel]
        simp only [Ioo_self, notMem_empty, or_false]
        exact ⟨le_of_eq, fun h => le_antisymm h bot_le⟩
      rw [he, hCDF]
      simp [l, c, T.rootLevel]
    · have hparent := (T.parentEarlier i hi).2
      have he : {q : Level | legalAddress T (i, q)} = Iic (T.level i) \ Iic (T.level (T.parent i)) := by
        ext q
        change (q = T.level i ∨ q ∈ Ioo (T.level (T.parent i)) (T.level i)) ↔
          (q ≤ T.level i ∧ ¬q ≤ T.level (T.parent i))
        rw [not_le]
        constructor
        · rintro (rfl | h')
          · exact ⟨le_rfl, hparent⟩
          · exact ⟨h'.2.le, h'.1⟩
        · intro h'
          rcases h'.1.eq_or_lt with h' | h''
          · exact Or.inl h'
          · exact Or.inr ⟨h'.2, h''⟩
      rw [he, measureReal_sdiff (Iic_subset_Iic.mpr hparent.le) measurableSet_Iic, hCDF, hCDF]
      simp only [c, l, ite_eq_right hi]
      ring
  have hμφ_fin (i : Fin (v + 1)) : μ i univ ≠ ∞ := by
    rw [hμφ]
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, measure_lt_top ν _⟩).ne
  have hlocal (i : Fin (v + 1)) : (μ i univ).toReal = (outgoingCount T i : ℝ) * c i - l i := by
    have hdeg' : (1 : ℝ) ≤ outgoingCount T i := by exact_mod_cast hdeg i
    have hn : 0 ≤ c i := Paper.parisiCDF_nonneg _ _
    rw [hμφ, ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top ν _),
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hdeg') hn), ← measureReal_def, hqmass]
    ring
  let r := ∑ i : Fin (v + 1), if i ≠ 0 then c (T.parent i) else 0
  have hcut : (∑ i, l i) = D.s + r := by
    have he (i : Fin (v + 1)) : l i = (if i = 0 then D.s else 0) +
        (if i ≠ 0 then c (T.parent i) else 0) := by
      by_cases hi : i = 0 <;> simp [l, hi]
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, r]
  have hone (a : Fin k) : c (T.terminal a) = 1 := by
    change cdf D (T.level (T.terminal a) : ℝ) = 1
    rw [T.ends a]
    have hu : {t : Level | (t : ℝ) ≤ ((1 : Level) : ℝ)} = univ := by
      ext t
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact t.property.2
    simp only [cdf, Paper.parisiCDF, hu, measure_univ, ENNReal.toReal_one]
  have hsum : (∑ i, (outgoingCount T i : ℝ) * c i) = r + k := by
    simp only [outgoingCount, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have hp : (∑ i, ((Finset.univ.filter (fun j => j ≠ 0 ∧ T.parent j = i)).card : ℝ) * c i) = r :=
      sum_fiber_card_mul T.parent (fun i => i ≠ 0) c
    rw [hp]
    congr 1
    have he (i : Fin (v + 1)) : (Finset.univ.filter (fun a => T.terminal a = i)) =
        Finset.univ.filter (fun a => True ∧ T.terminal a = i) := by simp
    simp_rw [he]
    rw [sum_fiber_card_mul T.terminal (fun _ => True) c]
    simp [hone]
  change ((∑ i, μ i) univ).toReal = (k : ℝ) - D.s
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum (fun i _ => hμφ_fin i)]
  simp only [hlocal, Finset.sum_sub_distrib, hsum, hcut]
  ring

private theorem rankedSourceEvaluation_abs_le {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : RankedSourceTests v k) {M : ℝ} (hM : 0 ≤ M)
    (hω : (addressRankMeasure D T).real univ ≤ k)
    (hOO : ∀ i j, |F.oldPair i j| ≤ M) (hOF : ∀ i a, |F.oldFresh i a| ≤ M)
    (hFF : ∀ a b, |F.separate a b| ≤ M) (hCF : ∀ a, |F.same a| ≤ M)
    (hFU : ∀ a w, |F.branch a w| ≤ M) (hR : ∀ w, |F.independent w| ≤ M) :
    |rankedSourceEvaluation D T F| ≤ (4 * (k : ℝ)^2 + 2 * k + 1) * M := by
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let L : ℝ := k
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let _ : IsFiniteMeasure ω := addressRankMeasure_finite D T
  let _ : IsFiniteMeasure ν := by dsimp only [ν, freeRanks]; infer_instance
  have sumBound {f : Fin k → ℝ} {A : ℝ} (hf : ∀ i, |f i| ≤ A) : |∑ i, f i| ≤ A * L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans_eq ?_)
    simp [L, mul_comm]
  have intBound {f : AddressChoice v → ℝ} {A : ℝ} (hA : 0 ≤ A) (hf : ∀ a, |f a| ≤ A) :
      |∫ a, f a ∂ω| ≤ A * L :=
    (abs_integral_le_mass ω hf).trans (mul_le_mul_of_nonneg_left hω hA)
  let oo := ∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j
  let ofr := ∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω
  let ff := ∫ a, (∫ b, F.separate a b ∂ω) ∂ω
  let cf := ∫ a, cdf D (choiceAddress D T a).2 * F.same a ∂ω
  let fu := ∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂ν) ∂ω
  let rr := ∫ w, F.independent w ∂ν
  have bOO : |oo| ≤ M * L * L := sumBound fun i => sumBound fun j => by
    split_ifs with hij
    · simpa only [abs_zero] using hM
    · exact hOO i j
  have bOF : |ofr| ≤ M * L * L := sumBound fun i => intBound hM (hOF i)
  have bFF : |ff| ≤ M * L * L := intBound (mul_nonneg hM hL) fun a => intBound hM (hFF a)
  have bCF : |cf| ≤ M * L := intBound hM fun a => by
    have hn : 0 ≤ cdf D (choiceAddress D T a).2 := Paper.parisiCDF_nonneg _ _
    rw [abs_mul, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left (hCF a) hn).trans
      (mul_le_of_le_one_left hM (Paper.parisiCDF_le_one _ _))
  have bFU : |fu| ≤ M * L := intBound hM fun a => by
    apply (abs_integral_le_mass (ν.restrict {w | (choiceAddress D T a).2 < freeQuantile D w}) (hFU a)).trans
    rw [measureReal_restrict_apply_univ]
    have hmass := (measureReal_mono (subset_univ {w | (choiceAddress D T a).2 < freeQuantile D w})
      (μ := ν)).trans (freeRanks_mass D)
    exact mul_le_of_le_one_right hM hmass
  have bR : |D.s * rr| ≤ M := by
    have hb : |rr| ≤ M := (abs_integral_le_mass ν hR).trans (mul_le_of_le_one_right hM (freeRanks_mass D))
    rw [abs_mul, abs_of_pos D.floorRange.1]
    refine (mul_le_mul_of_nonneg_left hb D.floorRange.1.le).trans ?_
    exact mul_le_of_le_one_left hM (D.floorRange.2.trans (by norm_num))
  have ht := abs_sub oo (2 * ofr)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht
  change |oo - 2 * ofr + ff + cf + fu + D.s * rr| ≤ (4 * L^2 + 2 * L + 1) * M
  linarith only [ht, abs_add_le (oo - 2 * ofr) ff, abs_add_le (oo - 2 * ofr + ff) cf,
    abs_add_le (oo - 2 * ofr + ff + cf) fu, abs_add_le (oo - 2 * ofr + ff + cf + fu) (D.s * rr),
    bOO, bOF, bFF, bCF, bFU, bR]

private theorem graftValue_abs_le {k : ℕ} (D : Trial) (hρ : 0 < D.ρ) (ζ : SourceParameters)
    (color : Fin 2) (A : Graft k) (P : SourceTest D k) (hP : ∀ σ, 0 ≤ P σ)
    (hprob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) A.level A.tree)) :
    |graftValue D ζ color A P| ≤ 2 * ∫ y,
      P (fun i => spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (A.original i) y.2)
        ∂rawLaw (twoProbeRow D ζ) A.level A.tree := by
  let m := (D.N - 1) + 2
  let μ := rawLaw (twoProbeRow D ζ) A.level A.tree
  let _ : IsProbabilityMeasure μ := hprob
  let σ := fun a (z : Couplings m × FiniteTerminalGenealogy.Records (VectorBrownianSample m)
      (Configuration m) A.tree) => spinAt a z.2
  let f := fun y => P (fun i => σ (A.original i) y)
  have hf : Measurable f := (measurable_of_finite P).comp (Measurable.of_eval fun i =>
    (measurable_observationLeafSpin A.tree (A.original i)).comp measurable_snd)
  have hi : Integrable f μ := by
    apply (integrable_const (∑ σ, |P σ|)).mono' hf.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun s _ => abs_nonneg (P s)) (Finset.mem_univ _)
  rw [← integral_const_mul]
  unfold graftValue
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul 2)
  refine Filter.Eventually.of_forall fun y => ?_
  let q := meetLevel A.level A.first A.second
  have hq₀ : 0 ≤ extendedMean D q := by
    rw [← (extendedMean_endpoints D).1]
    exact extendedMean_monotone D hρ q.property.1
  have hq₁ : extendedMean D q ≤ 1 := by
    rw [← (extendedMean_endpoints D).2]
    exact extendedMean_monotone D hρ q.property.2
  have ho := (abs_sub _ (extendedMean D q)).trans
    (add_le_add (overlap_abs_le_one (D.N - 1)
      (fun i => σ A.first y ⟨i.val, by omega⟩) (fun i => σ A.second y ⟨i.val, by omega⟩))
      (show |extendedMean D q| ≤ 1 by rwa [abs_of_nonneg hq₀]))
  change ‖(f y * (Paper.spinSign (σ A.first y (probeSite D color)) *
    Paper.spinSign (σ A.second y (probeSite D color)))) * _‖ ≤ 2 * f y
  have hfn : 0 ≤ f y := hP _
  simp only [Real.norm_eq_abs, abs_mul, Paper.abs_spinSign, mul_one, abs_of_nonneg hfn]
  calc
    _ ≤ f y * (1 + 1) := mul_le_mul_of_nonneg_left ho hfn
    _ = 2 * f y := by ring

private theorem addressedGraft_meets {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (hterminal : SameOriginalTerminalStatement) (i j : Fin k) :
    meetLevel H.original.level (H.original.labels i) (H.original.labels j) =
      meetLevel (addressedGraft B).level ((addressedGraft B).original i) ((addressedGraft B).original j) := by
  have h1 := hterminal _ _ H.skeleton H.original ⟨H.contraction⟩ i j
  have h2 := hterminal _ _ B.after.skeleton B.after.original ⟨B.after.contraction⟩ (B.keep.spin i) (B.keep.spin j)
  have hi : legalAddress H.skeleton (H.skeleton.terminal i, 1) := Or.inl (H.skeleton.ends i).symm
  have hj : legalAddress H.skeleton (H.skeleton.terminal j, 1) := Or.inl (H.skeleton.ends j).symm
  have hit : B.keep.point (H.skeleton.terminal i, 1) = (B.after.skeleton.terminal (B.keep.spin i), 1) := by
    rw [← H.skeleton.ends i, B.keep.keep_vertex, B.keep.terminals, B.after.skeleton.ends, H.skeleton.ends i]
  have hjt : B.keep.point (H.skeleton.terminal j, 1) = (B.after.skeleton.terminal (B.keep.spin j), 1) := by
    rw [← H.skeleton.ends j, B.keep.keep_vertex, B.keep.terminals, B.after.skeleton.ends, H.skeleton.ends j]
  have h:= B.keep.ancestry _ _ hi hj
  rw [hit, hjt] at h
  exact h1.trans (h.symm.trans h2.symm)

private theorem integral_addressedGraft_original {k : ℕ} {H : HistoryTree k}
    (D : Trial) (ζ : SourceParameters) (P : SourceTest D k) (B : AddressedAppend H)
    (hk : 0 < k) (hrow : AdmissibleRow (twoProbeRow D ζ))
    (hterminal : SameOriginalTerminalStatement) (hmarginal : OriginalMarginalStatement) :
    (∫ y, P (fun i => spinAt (E := VectorBrownianSample ((D.N - 1) + 2))
      ((addressedGraft B).original i) y.2)
        ∂rawLaw (twoProbeRow D ζ) (addressedGraft B).level (addressedGraft B).tree) =
      originalTestValue D ζ H.original P := by
  let m := (D.N - 1) + 2
  let G := H.original
  let A := addressedGraft B
  let R := twoProbeRow D ζ
  let f := fun (y : Couplings m × FiniteTerminalGenealogy.Records (VectorBrownianSample m)
      (Configuration m) G.tree) i => spinAt (G.labels i) y.2
  let g := fun (y : Couplings m × FiniteTerminalGenealogy.Records (VectorBrownianSample m)
      (Configuration m) A.tree) i => spinAt (A.original i) y.2
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hg : Measurable g := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin A.tree (A.original i)).comp measurable_snd
  have hm : (rawLaw R G.level G.tree).map f = (rawLaw R A.level A.tree).map g :=
    hmarginal m k R hrow G A hk (addressedGraft_meets B hterminal)
  have hp : Measurable P := measurable_of_finite P
  change (∫ y, P (g y) ∂rawLaw R A.level A.tree) = ∫ y, P (f y) ∂rawLaw R G.level G.tree
  rw [← integral_map hg.aemeasurable hp.aestronglyMeasurable,
    ← integral_map hf.aemeasurable hp.aestronglyMeasurable, hm]

private theorem rankedSourceTests_evaluation_abs_le {k : ℕ} (D : Trial) (K : Constants D.β)
    (tag : TrialClass) (hdom : sourceTestDomain D K tag) (hk : 0 < k) (H : HistoryTree k)
    (P : SourceTest D k) (hP : ∀ σ, 0 ≤ P σ) (A : AddressedSource D H)
    (ζ : SourceParameters) (color : Fin 2)
    (hrow : AdmissibleRow (twoProbeRow D ζ)) (hnormalization : RawNormalizationStatement)
    (hterminal : SameOriginalTerminalStatement) (hmarginal : OriginalMarginalStatement) :
    |rankedSourceEvaluation D H.skeleton (rankedSourceTests D A ζ color P)| ≤
      (4 * (k : ℝ)^2 + 2 * k + 1) * (2 * originalTestValue D ζ H.original P) := by
  let V := originalTestValue D ζ H.original P
  have hV : 0 ≤ V := integral_nonneg (fun y => hP _)
  let F := rankedSourceTests D A ζ color P
  have hprob := (hnormalization D K tag hdom.2.1 hdom.2.2 ζ).2
  have hω : (addressRankMeasure D H.skeleton).real univ ≤ (k : ℝ) := by
    rw [addressRankMeasure_mass]
    exact sub_le_self _ D.floorRange.1.le
  have happ (B : AddressedAppend H) : |graftValue D ζ color (addressedGraft B) P| ≤ 2 * V := by
    have hA := B.after.original.schedule
    have h := graftValue_abs_le D (sourceTestDomain_positiveTime hdom) ζ color (addressedGraft B) P hP
      (hprob B.after.original.depth _ _ hA.2.1 hA.1 hA.2.2)
    rw [integral_addressedGraft_original D ζ P B hk hrow hterminal hmarginal] at h
    exact h
  have hind (w : ℝ) : |F.independent w| ≤ 2 * V := by
    let G := (A.independent w).original
    have hp : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) (pairGraft G).level (pairGraft G).tree) :=
      hprob G.depth _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
    have hb := graftValue_abs_le D (sourceTestDomain_positiveTime hdom) ζ color (pairGraft G)
      (fun _ => 1) (fun _ => zero_le_one) hp
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_def, hp.measure_univ, ENNReal.toReal_one] at hb
    change |V * graftValue D ζ color (pairGraft G) (fun _ => 1)| ≤ 2 * V
    rw [abs_mul, abs_of_nonneg hV, mul_comm 2 V]
    exact mul_le_mul_of_nonneg_left hb hV
  apply rankedSourceEvaluation_abs_le D H.skeleton F (mul_nonneg (by norm_num) hV) hω
    ?_ (fun i a => happ (A.oldFresh i a)) (fun a b => happ (A.separate a b))
    (fun a => happ (A.same a)) (fun a w => happ (A.branch a w)) hind
  intro i j
  by_cases hij : i ≠ j
  · simpa only [F, rankedSourceTests, dite_eq_left hij] using happ (A.oldPair i j hij)
  · simpa only [F, rankedSourceTests, dite_eq_right hij, abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hV

public theorem compensatedSourcePositiveTreeComparisonV2_of_deps
    (hlimit : RowLimitStatement) (hnormalization : RawNormalizationStatement)
    (hterminal : SameOriginalTerminalStatement) (hmarginal : OriginalMarginalStatement)
    (hchoices : SourceRealizationStatement)
    (hstream : CompensatedSourceIndependentNormalizerV2Statement) :
    CompensatedSourcePositiveTreeComparisonStatement := by
  apply positiveTreeComparison_of_axisDerivativeBound
  intro β hβ k hk
  let L : ℝ := 4 * (k : ℝ)^2 + 2 * k + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨β^2 * L, mul_pos (sq_pos_of_pos (zero_lt_one.trans hβ)) hL, ?_⟩
  intro D K tag hD hdom H P hP ζ color
  let V := originalTestValue D ζ H.original P
  have hV : 0 ≤ V := integral_nonneg (fun y => hP _)
  obtain ⟨A, hA⟩ := realizedSourceChoices_from_realization hchoices D K tag hdom
  have hrow := (hlimit.2 D K tag hdom.2.1 hdom.2.2).1 ζ
  let E := rankedSourceEvaluation D H.skeleton (rankedSourceTests D (A k H) ζ color P)
  have hd := ((hstream D K tag hdom k H hk A hA ζ color).1 P).2
  refine ⟨incidentVariance D / 2 * E, hd, ?_⟩
  have hb : |E| ≤ L * (2 * V) := rankedSourceTests_evaluation_abs_le D K tag hdom hk H P hP
    (A k H) ζ color hrow hnormalization hterminal hmarginal
  obtain ⟨hα₀, hα₁⟩ := incidentVariance_bounds D
  have hα : 0 ≤ incidentVariance D / 2 := div_nonneg hα₀ (by norm_num)
  rw [abs_mul, abs_of_nonneg hα]
  calc
    _ ≤ incidentVariance D / 2 * (L * (2 * V)) := mul_le_mul_of_nonneg_left hb hα
    _ = incidentVariance D * (L * V) := by ring
    _ ≤ β^2 * (L * V) := mul_le_mul_of_nonneg_right (hD ▸ hα₁) (mul_nonneg hL.le hV)
    _ = (β^2 * L) * V := (mul_assoc _ _ _).symm

end SKUpper
