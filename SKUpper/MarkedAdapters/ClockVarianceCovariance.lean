module
public import SKUpper.MarkedAdapters.CompensatingFieldHeatV3
public import SKUpper.Marked.ComparisonRootGrid
public import SKUpper.Marked.Potential
public import FourPapersCommon.FiniteObservationLeafGeometry
public import FourPapersCommon.WithinIntegralDerivative

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace SKUpper.Marked.ClockVarianceCovariance

open SKUpper FourPapersCommon QuantitativePaper

private theorem sourceAxis_at_base (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  unfold sourceAxis sourceParameter
  rw [projIcc_of_mem _ (ζ color).property, Function.update_eq_self]

private theorem clockRow_at_base (D : Trial) (ζ : SourceParameters) (color : Fin 2) :
    compensatingOnlyRow D ζ color (ζ color : ℝ) = twoProbeRow D ζ := by
  rw [compensatingOnlyRow, sourceAxis_at_base]

private theorem sourceDomain_posTime {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private theorem gapInterpolation_monotone {A : Set ℝ} {f : ℝ → ℝ}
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

private theorem extendedMean_monotone_here (D : Trial) (hρ : 0 < D.ρ) :
    Monotone (extendedMean D) := by
  classical
  have hmono : Monotone (expectedSelfOverlap D) :=
    QuantitativeFollowup.vectorMeanOverlap_monotone D.profile.val D.β (oldTime D) D.s
      D.positiveBeta.ne' (by unfold oldTime; linarith)
  have hmem (q : Level) : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) q
  have ham : MonotoneOn (anchorMean D) (Icc (0 : ℝ) 1) := by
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
  have hclosed : IsClosed (clockAnchors D) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨q, _, rfl⟩ | hx)
    · exact q.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hm := gapInterpolation_monotone hcompact (by simp [clockAnchors]) (by simp [clockAnchors])
    (ham.mono hsub)
  exact fun q r hqr => hm q.property r.property hqr

private theorem incidentVariance_nonneg_here (D : Trial) : 0 ≤ incidentVariance D := by
  have hsize : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  unfold incidentVariance oldTime
  positivity [sub_nonneg.mpr D.timeRange.2, sub_nonneg.mpr hsize]

private theorem clockRow_clock_sub (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (i : Fin ((D.N - 1) + 2)) (q : Level) :
    (compensatingOnlyRow D ζ color u).clock i q -
      (compensatingOnlyRow D ζ color v).clock i q =
    if i = probeSite D color then (v - u) * incidentVariance D * extendedMean D q else 0 := by
  have hpu : (sourceParameter u : ℝ) = u := by
    rw [sourceParameter, projIcc_of_mem _ hu]
  have hpv : (sourceParameter v : ℝ) = v := by
    rw [sourceParameter, projIcc_of_mem _ hv]
  have hprobe (c : Fin 2) (x : ℝ) :
      (compensatingOnlyRow D ζ color x).clock (probeSite D c) q =
        fieldSpeed D.β D.ρ * (q : ℝ) +
          (1 - (sourceAxis ζ color x c : ℝ)) * incidentVariance D * extendedMean D q := by
    fin_cases c <;> simp [compensatingOnlyRow, twoProbeRow, probeSite]
  have probe (c : Fin 2) :
      (compensatingOnlyRow D ζ color u).clock (probeSite D c) q -
        (compensatingOnlyRow D ζ color v).clock (probeSite D c) q =
      if probeSite D c = probeSite D color then (v - u) * incidentVariance D * extendedMean D q else 0 := by
    rw [hprobe, hprobe]
    by_cases h : c = color
    · subst c
      simp only [ite_true, sourceAxis, Function.update_self, hpu, hpv]
      ring
    · have hne : probeSite D c ≠ probeSite D color := by
        intro he
        have hval : D.N - 1 + c.val = D.N - 1 + color.val := congrArg Fin.val he
        exact h (Fin.ext (Nat.add_left_cancel hval))
      simp [sourceAxis, Function.update_of_ne h, hne]
  by_cases hi : (i : ℕ) < D.N - 1
  · have hneq : i ≠ probeSite D color := by
      intro he
      rw [he] at hi
      exact (show ¬ (D.N - 1 + (color : ℕ) < D.N - 1) by omega) hi
    simp [compensatingOnlyRow, twoProbeRow, hi, hneq]
  · by_cases h0 : (i : ℕ) = D.N - 1
    · have he : i = probeSite D 0 := Fin.ext (by simpa [probeSite] using h0)
      rw [he]
      exact probe 0
    · have he : i = probeSite D 1 := Fin.ext (by
        change i.val = D.N - 1 + 1
        have := i.isLt
        omega)
      rw [he]
      exact probe 1

private theorem clockRow_monotone (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (hm : Monotone (extendedMean D)) (u : ℝ) (i : Fin ((D.N - 1) + 2)) :
    Monotone ((compensatingOnlyRow D ζ color u).clock i) := by
  have hfield : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  have hvar := incidentVariance_nonneg_here D
  intro a b hab
  have hphys := mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ b from hab) hfield
  suffices ∀ r : Level, (1 - (r : ℝ)) * incidentVariance D * extendedMean D a ≤
      (1 - (r : ℝ)) * incidentVariance D * extendedMean D b by
    unfold compensatingOnlyRow twoProbeRow
    dsimp only
    split_ifs
    all_goals first | simpa using hphys | exact add_le_add hphys (this _)
  intro r
  exact mul_le_mul_of_nonneg_left (hm hab) (mul_nonneg (sub_nonneg.mpr r.2.2) hvar)

private theorem extendedMean_zero_here (D : Trial) : extendedMean D 0 = 0 := by
  simp [extendedMean, clockAnchors, anchorMean]

private theorem extendedMean_one_here (D : Trial) : extendedMean D 1 = 1 := by
  simp [extendedMean, clockAnchors, anchorMean]

private theorem clockRow_clock_zero (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (u : ℝ) (i : Fin ((D.N - 1) + 2)) :
    (compensatingOnlyRow D ζ color u).clock i 0 = 0 := by
  simp [compensatingOnlyRow, twoProbeRow, extendedMean_zero_here]

private theorem clockRow_clock_derivative (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin ((D.N - 1) + 2)) (q : Level) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun v => (compensatingOnlyRow D ζ color v).clock i q)
      (if i = probeSite D color then -incidentVariance D * extendedMean D q else 0)
      (Icc 0 1) u := by
  let d := if i = probeSite D color then -incidentVariance D * extendedMean D q else 0
  let b := (compensatingOnlyRow D ζ color u).clock i q
  have hd : HasDerivAt (fun v : ℝ => b + (v - u) * d) d u := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id u).sub_const u).mul_const d).const_add b
  refine hd.hasDerivWithinAt.congr_of_mem (fun v hv => ?_) hu
  have he := clockRow_clock_sub D ζ color hv hu i q
  change _ = b + (v - u) * d
  by_cases h : i = probeSite D color
  · rw [ite_eq_left h] at he
    simp only [d, ite_eq_left h, b]
    linear_combination he
  · rw [ite_eq_right h] at he
    simp only [d, ite_eq_right h, b, mul_zero, add_zero]
    exact sub_eq_zero.mp he

public theorem terminalCommonPath_hasDerivWithinAt (D : Trial) (ζ : SourceParameters)
    (color : Fin 2) {k : ℕ} (G : OriginalTree k) (i j : Fin k)
    (site : Fin ((D.N - 1) + 2)) (hm : Monotone (extendedMean D))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun v =>
      let c := (compensatingOnlyRow D ζ color v).clock site
      finiteCascadeCommonPathQuadratic (fun p => Real.sqrt (c (G.level p) - c (G.level (p + 1))))
        G.tree (observationLeafVertex G.tree (G.labels i)) (observationLeafVertex G.tree (G.labels j)))
      (if site = probeSite D color then
        -incidentVariance D * extendedMean D (meetLevel G.level (G.labels i) (G.labels j)) else 0)
      (Icc 0 1) u := by
  let q := meetLevel G.level (G.labels i) (G.labels j)
  refine (clockRow_clock_derivative D ζ color site q hu).congr_of_mem (fun v _ => ?_) hu
  let c := (compensatingOnlyRow D ζ color v).clock site
  let d := fun p => Real.sqrt (c (G.level p) - c (G.level (p + 1)))
  have hd (p : ℕ) : (d p)^2 = c (G.level p) - c (G.level (p + 1)) :=
    Real.sq_sqrt (sub_nonneg.mpr
      (clockRow_monotone D ζ color hm v site (G.schedule.1 (Nat.le_succ p))))
  change finiteCascadeCommonPathQuadratic d G.tree
    (observationLeafVertex G.tree (G.labels i)) (observationLeafVertex G.tree (G.labels j)) = c q
  rw [finiteCascadeCommonPathQuadratic_eq_clock d (c ∘ G.level) hd,
    observationLeaf_commonPathDepth]
  change c q - c (G.level G.depth) = c q
  rw [G.schedule.2.2, show c 0 = 0 from clockRow_clock_zero D ζ color v site, sub_zero]

private theorem clockRow_annealed_le (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (g : Couplings ((D.N - 1) + 2)) :
    rowAnnealedTail (compensatingOnlyRow D ζ color u) g 0 0 ≤
      rowAnnealedTail (compensatingOnlyRow D ζ color 0) g 0 0 := by
  have hvar := incidentVariance_nonneg_here D
  have hzero (i : Fin ((D.N - 1) + 2)) :
      (compensatingOnlyRow D ζ color u).clock i 0 =
      (compensatingOnlyRow D ζ color 0).clock i 0 := by
    apply sub_eq_zero.mp
    rw [clockRow_clock_sub D ζ color hu (by simp), extendedMean_zero_here, mul_zero, ite_self]
  have hone (i : Fin ((D.N - 1) + 2)) :
      (compensatingOnlyRow D ζ color u).clock i 1 ≤
      (compensatingOnlyRow D ζ color 0).clock i 1 := by
    apply sub_nonpos.mp
    rw [clockRow_clock_sub D ζ color hu (by simp), extendedMean_one_here, mul_one, zero_sub]
    split_ifs
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) hvar
    · exact le_rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sub_le_sub (hone i) (hzero i).ge)
  have henergy (σ : Configuration ((D.N - 1) + 2)) :
      rowEnergy (compensatingOnlyRow D ζ color u) g 0 σ =
        rowEnergy (compensatingOnlyRow D ζ color 0) g 0 σ := rfl
  simp only [rowAnnealedTail, henergy]
  exact add_le_add_right (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)) _

private theorem rootTilt_integrable (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (hm : Monotone (extendedMean D)) (u : ℝ) :
    Integrable (fun g => Real.exp (D.s * rowPotential (compensatingOnlyRow D ζ color u) g 0 0))
      (couplingLaw ((D.N - 1) + 2)) ∧
    0 < rootNormalizer (compensatingOnlyRow D ζ color u) := by
  let R := compensatingOnlyRow D ζ color u
  have hmon := clockRow_monotone D ζ color hm u
  have harg : Measurable (fun g : Couplings ((D.N - 1) + 2) =>
      (g, (0 : Level), (0 : Fin ((D.N - 1) + 2) → ℝ))) :=
    measurable_id.prodMk measurable_const
  have hpot := (Marked.measurable_rowPotential R (fun i => (hmon i).measurable)).comp harg
  exact rowRoot_integrable_of_grid_envelope R D.floorRange.1.le hpot _
    (rowAnnealed_root_integrable R hmon (D.floorRange.2.trans (by norm_num)))
    (gridPotential_root_annealed_bound R hmon)

set_option maxHeartbeats 1200000 in

public theorem rootNormalizer_hasDerivWithinAt_of_potential
    (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (hmono : Monotone (extendedMean D))
    (dU : ℝ → Couplings ((D.N - 1) + 2) → ℝ) (C : ℝ)
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ g,
      HasDerivWithinAt (fun v => rowPotential (compensatingOnlyRow D ζ color v) g 0 0)
        (dU u g) (Icc 0 1) u)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ g, ‖dU u g‖ ≤ C)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let R := fun v => compensatingOnlyRow D ζ color v
    HasDerivWithinAt (fun v => rootNormalizer (R v))
      (rootNormalizer (R u) * (D.s * ∫ g, dU u g ∂rowRoot (R u))) (Icc 0 1) u := by
  intro R
  let U := fun (v : ℝ) (g : Couplings ((D.N - 1) + 2)) => rowPotential (R v) g 0 0
  let E := fun v g => Real.exp (D.s * U v g)
  let dE := fun v g => E v g * (D.s * dU v g)
  let P := couplingLaw ((D.N - 1) + 2)
  have hm (v : ℝ) : Measurable (U v) := by
    have harg : Measurable (fun g : Couplings ((D.N - 1) + 2) =>
        (g, (0 : Level), (0 : Fin ((D.N - 1) + 2) → ℝ))) :=
      measurable_id.prodMk measurable_const
    exact (Marked.measurable_rowPotential (R v)
      (fun i => (clockRow_monotone D ζ color hmono v i).measurable)).comp harg
  have hd (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (g : Couplings ((D.N - 1) + 2)) :
      HasDerivWithinAt (fun x => E x g) (dE v g) (Icc 0 1) v :=
    ((hderiv v hv g).const_mul D.s).exp
  have hEm (v : ℝ) : Measurable (E v) := (measurable_const.mul (hm v)).exp
  have hdm (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : Measurable (dE v) := by
    let l := 𝓝[Icc (0 : ℝ) 1 \ {v}] v
    have : l.NeBot := by
      dsimp [l]
      rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
      exact uniqueDiffOn_Icc zero_lt_one v hv
    have hs (x : ℝ) :
        Measurable (fun g => slope (fun t => E t g) v x) := by
      simp only [slope_def_field]
      exact ((hEm x).sub (hEm v)).div_const _
    exact measurable_of_tendsto_metrizable' l hs <|
      tendsto_pi_nhds.mpr fun g => hasDerivWithinAt_iff_tendsto_slope.mp (hd v hv g)
  let B₀ := fun g => Real.exp (D.s * rowAnnealedTail (R 0) g 0 0)
  let B₁ := Real.exp (D.s * Classical.choice (inferInstance : Nonempty ℝ))
  let B := fun g => B₀ g + B₁
  have hB : Integrable B P :=
    (rowAnnealed_root_integrable (R 0) (clockRow_monotone D ζ color hmono 0)
      (D.floorRange.2.trans (by norm_num))).add (integrable_const _)
  have hE_le (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (g : Couplings ((D.N - 1) + 2)) :
      E v g ≤ B g := by
    have hcap := rowPotential_root_cap (R v) g (rowAnnealedTail (R 0) g 0 0) fun j =>
      (gridPotential_root_annealed_bound (R v) (clockRow_monotone D ζ color hmono v) g j).trans
        (clockRow_annealed_le D ζ color hv g)
    have hcap' := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcap D.floorRange.1.le)
    rcases le_total (rowAnnealedTail (R 0) g 0 0)
        (Classical.choice (inferInstance : Nonempty ℝ)) with h | h
    · rw [max_eq_right h] at hcap'
      exact hcap'.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [max_eq_left h] at hcap'
      exact hcap'.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hdiff := FourPapersCommon.hasDerivWithinAt_integral_of_uniform_derivative
    (P := P) E dE (fun g => B g * (D.s * C)) (Icc 0 1) (convex_Icc 0 1) u hu
    (fun v _ => (hEm v).aestronglyMeasurable) (rootTilt_integrable D ζ color hmono u).1
    (fun v hv => (hdm v hv).aestronglyMeasurable) (hB.mul_const _)
    (Eventually.of_forall fun g v hv => by
      rw [show dE v g = E v g * (D.s * dU v g) from rfl, norm_mul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg D.floorRange.1.le]
      exact mul_le_mul (hE_le v hv g)
        (mul_le_mul_of_nonneg_left (hbound v hv g) D.floorRange.1.le)
        (mul_nonneg D.floorRange.1.le (norm_nonneg _))
        (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    (Eventually.of_forall fun g v hv => hd v hv g)
  let Z := rootNormalizer (R u)
  have hZ : Z ≠ 0 := (rootTilt_integrable D ζ color hmono u).2.ne'
  refine hdiff.congr_deriv ?_
  change (∫ g, dE u g ∂P) = Z * (D.s * ∫ g, dU u g ∂rowRoot (R u))
  change _ = Z * (D.s * ∫ g, dU u g ∂P.tilted (fun z => D.s * U u z))
  rw [integral_tilted, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  change E u g * (D.s * dU u g) = Z * (D.s * ((E u g / Z) * dU u g))
  field_simp [hZ]

private def rootAtomTail {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) : ℝ :=
  Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) +
    (∑ i, (R.clock i 1 - R.clock i a)) / 2

private theorem exp_rootAtomTail {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level)
    (x : Fin m → ℝ) :
    Real.exp (rootAtomTail R g a x) =
      (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ)) *
      Real.exp ((∑ i, (R.clock i 1 - R.clock i a)) / 2) := by
  rw [rootAtomTail, Real.exp_add, Real.exp_log]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem rootAtomTail_step {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (hmono : ∀ i, Monotone (R.clock i)) {a b : Level} (hab : a ≤ b) (x : Fin m → ℝ) :
    (∫ w, Real.exp (rootAtomTail R g b (edgeField R a x w b)) ∂vectorBrownianMeasure m) =
      Real.exp (rootAtomTail R g a x) := by
  simp_rw [exp_rootAtomTail]
  have h := rowAnnealed_brownian_energy R hmono g a b hab x
  rw [integral_mul_const, integral_finsetSum _ (fun σ _ => (h σ).1)]
  simp_rw [(h _).2]
  rw [← Finset.sum_mul, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Finset.sum_sub_distrib]
  ring

private theorem rootAtomPotential_eq {m : ℕ} (R : CascadeRow m)
    (hmono : ∀ i, Monotone (R.clock i)) (hμ : (R.μ : Measure Level) = Measure.dirac 0)
    (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    rowPotential R g a x = rootAtomTail R g a x := by
  have hcdf (q : Level) : Paper.parisiCDF R.μ q = 1 := by
    rw [Paper.parisiCDF, hμ, Measure.dirac_apply_of_mem]
    · rfl
    · exact q.2.1
  have hgrid (k : ℕ) : Antitone (rowGridLevel a k) := by
    intro i j hij
    apply monotone_projIcc zero_le_one
    have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hij' (sub_nonneg.mpr a.2.2))
        (Nat.cast_nonneg k)) _
  have h (k j : ℕ) (y : Fin m → ℝ) :
      gridPotential R g a k j y = rootAtomTail R g (rowGridLevel a k j) y := by
    induction j generalizing y with
    | zero => simp [gridPotential, rootAtomTail, rowGridLevel]
    | succ j ih =>
      let l := rowGridLevel a k (j + 1)
      let r := rowGridLevel a k j
      change (if Paper.parisiCDF R.μ l = 0 then _ else Real.log (∫ w, Real.exp
        (Paper.parisiCDF R.μ l * gridPotential R g a k j (edgeField R l y w r))
          ∂vectorBrownianMeasure m) / Paper.parisiCDF R.μ l) = rootAtomTail R g l y
      simp only [hcdf, one_ne_zero, ite_false, one_mul, div_one, ih]
      rw [rootAtomTail_step R g hmono (hgrid k (Nat.le_succ j)), Real.log_exp]
  have hstep (j : ℕ) : gridPotential R g a (2^j) (2^j) x = rootAtomTail R g a x := by
    rw [h, rowGridLevel]
    have hn : ((2^j : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hn, sub_sub_cancel, projIcc_of_mem _ a.property]
  unfold rowPotential
  simp_rw [hstep]
  exact tendsto_const_nhds.limUnder_eq

public theorem rootNormalizer_hasDerivWithinAt_of_rootAtom
    (D : Trial) (hρ : 0 < D.ρ) (hμ : (D.profile.val : Measure Level) = Measure.dirac 0)
    (ζ : SourceParameters) (color : Fin 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let R := fun v => compensatingOnlyRow D ζ color v
    HasDerivWithinAt (fun v => rootNormalizer (R v))
      (rootNormalizer (R u) * (-(incidentVariance D / 2) * D.s)) (Icc 0 1) u := by
  intro R
  let α := incidentVariance D / 2
  have hm := extendedMean_monotone_here D hρ
  have hpot (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (g : Couplings ((D.N - 1) + 2)) :
      HasDerivWithinAt (fun w => rowPotential (R w) g 0 0) (-α) (Icc 0 1) v := by
    have he (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
        rowPotential (R w) g 0 0 = rowPotential (R v) g 0 0 + (v - w) * α := by
      rw [rootAtomPotential_eq (R w) (clockRow_monotone D ζ color hm w) hμ,
        rootAtomPotential_eq (R v) (clockRow_monotone D ζ color hm v) hμ]
      have henergy (σ : Configuration ((D.N - 1) + 2)) :
          rowEnergy (R w) g 0 σ = rowEnergy (R v) g 0 σ := rfl
      simp only [rootAtomTail, henergy, show ∀ y i, (R y).clock i 0 = 0 from
        clockRow_clock_zero D ζ color, sub_zero]
      have hsum :
          (∑ i, (R w).clock i 1) - (∑ i, (R v).clock i 1) =
            (v - w) * incidentVariance D := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [show ∀ i, (R w).clock i 1 - (R v).clock i 1 = _ from
          fun i => clockRow_clock_sub D ζ color hw hv i 1, extendedMean_one_here, mul_one]
        simp
      dsimp only [α]
      linarith
    have hd : HasDerivAt (fun w : ℝ => rowPotential (R v) g 0 0 + (v - w) * α) (-α) v :=
      by simpa only [id_eq, neg_one_mul] using
        (((hasDerivAt_id v).const_sub v).mul_const α).const_add (rowPotential (R v) g 0 0)
    exact hd.hasDerivWithinAt.congr_of_mem he hv
  have hd := rootNormalizer_hasDerivWithinAt_of_potential D ζ color hm
    (fun _ _ => -α) ‖-α‖ hpot (fun _ _ _ => le_rfl) hu
  have : IsProbabilityMeasure (rowRoot (R u)) :=
    rowRoot_probability (R u) (rootTilt_integrable D ζ color hm u).1
  refine hd.congr_deriv ?_
  rw [integral_const, probReal_univ, one_smul, mul_comm D.s]

@[expose] public def clockWithinEvaluation {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history) (ζ : SourceParameters) (color : Fin 2) : ℝ :=
  let F := sourcePairTest D color (fun q _ _ => extendedMean D q)
  let insert := fun B => (X.insert B F).value ζ
  rankedSourceEvaluation D X.history.skeleton {
    oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
    oldFresh := fun i b => insert (A.oldFresh i b)
    separate := fun b c => insert (A.separate b c)
    same := fun b => insert (A.same b)
    branch := fun b w => insert (A.branch b w)
    independent := fun _ => 0 }

@[expose] public def clockIndependentMean {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history) (ζ : SourceParameters) (color : Fin 2) : ℝ :=
  ∫ w, (rawIndependentTest D (A.independent w)
    (sourcePairTest D color (fun q _ _ => extendedMean D q))).value ζ ∂freeRanks D.s

private theorem sourceEvaluation_split {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history) (ζ : SourceParameters) (color : Fin 2) :
    sourceEvaluationFor X A (sourcePairTest D color (fun q _ _ => extendedMean D q))
      (fun factors => (factors.map (fun Y => Y.value ζ)).prod) =
    clockWithinEvaluation X A ζ color + X.value ζ * (D.s * clockIndependentMean X A ζ color) := by
  unfold sourceEvaluationFor clockWithinEvaluation clockIndependentMean rankedSourceEvaluation
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    integral_zero, mul_zero, add_zero, integral_const_mul]
  ring

set_option maxHeartbeats 900000 in

public theorem rawTreeHeat_of_potential_and_moment
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D) (A : AddressedSource D X.history)
    (dU : ℝ → Couplings ((D.N - 1) + 2) → ℝ) (C : ℝ)
    (hpot : ∀ u ∈ Icc (0 : ℝ) 1, ∀ g,
      HasDerivWithinAt (fun v => rowPotential (compensatingOnlyRow D ζ color v) g 0 0)
        (dU u g) (Icc 0 1) u)
    (hbound : ∀ u ∈ Icc (0 : ℝ) 1, ∀ g, ‖dU u g‖ ≤ C)
    (hpair : (∫ g, dU (ζ color) g ∂rowRoot (twoProbeRow D ζ)) =
      -(incidentVariance D / 2) * (1 - clockIndependentMean X A ζ color))
    (hmoment : HasDerivWithinAt
      (fun u => rootNormalizer (compensatingOnlyRow D ζ color u) *
        rowTestValue D (compensatingOnlyRow D ζ color u) X.history.original X.test)
      (rootNormalizer (twoProbeRow D ζ) * (-(incidentVariance D / 2)) *
        (D.s * X.value ζ + clockWithinEvaluation X A ζ color))
      (Icc 0 1) (ζ color : ℝ)) :
    HasDerivWithinAt (fun u => rowTestValue D (compensatingOnlyRow D ζ color u) X.history.original X.test)
      (-(incidentVariance D / 2) * sourceEvaluationFor X A
        (sourcePairTest D color (fun q _ _ => extendedMean D q))
        (fun factors => (factors.map (fun Y => Y.value ζ)).prod)) (Icc 0 1) (ζ color : ℝ) := by
  let R := fun u => compensatingOnlyRow D ζ color u
  let Z := fun u => rootNormalizer (R u)
  let V := fun u => rowTestValue D (R u) X.history.original X.test
  let b : ℝ := ζ color
  let α := incidentVariance D / 2
  let W := clockWithinEvaluation X A ζ color
  let I := clockIndependentMean X A ζ color
  have hmono := extendedMean_monotone_here D (sourceDomain_posTime domain)
  have hpos (u : ℝ) : Z u ≠ 0 := (rootTilt_integrable D ζ color hmono u).2.ne'
  have hrow : R b = twoProbeRow D ζ := clockRow_at_base D ζ color
  have hroot : rootNormalizer (twoProbeRow D ζ) = Z b := congrArg rootNormalizer hrow.symm
  have hvalue : V b = X.value ζ := by
    unfold V
    rw [hrow]
    rfl
  have hb : b ∈ Icc (0 : ℝ) 1 := (ζ color).property
  have hZ : HasDerivWithinAt Z (Z b * (D.s * (-α * (1 - I)))) (Icc 0 1) b := by
    have h := rootNormalizer_hasDerivWithinAt_of_potential D ζ color hmono dU C hpot hbound hb
    change HasDerivWithinAt Z (Z b * (D.s * ∫ g, dU b g ∂rowRoot (R b))) (Icc 0 1) b at h
    rw [hrow, hpair] at h
    exact h
  have hM : HasDerivWithinAt (fun u => Z u * V u)
      (Z b * (-α) * (D.s * V b + W)) (Icc 0 1) b := by
    simpa only [hroot, hvalue] using hmoment
  have hv := (hM.div hZ (hpos b)).congr_of_mem
    (fun u _ => (mul_div_cancel_left₀ (V u) (hpos u)).symm) hb
  rw [sourceEvaluation_split]
  refine hv.congr_deriv ?_
  change _ = -α * (W + X.value ζ * (D.s * I))
  rw [← hvalue]
  field_simp [hpos b]; ring

end SKUpper.Marked.ClockVarianceCovariance
