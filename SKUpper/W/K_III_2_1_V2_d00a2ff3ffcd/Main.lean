module
public import SKUpper.Statements.III.CompensatedSourceV2
public import SKUpper.Statements.I.OrdinaryContact
public import SKUpper.Statements.I.PenalizedSlope
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.III.ActiveRowCornersParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
namespace SKUpper

private theorem sourceJet_hasDerivWithinAt_of_repeated
    (hJet : CompensatedSourceRepeatedSourceJetStatement)
    (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (hDomain : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hFactors : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hMoves : moves.length < 4)
    (ζ : SourceParameters) (color : Fin 2) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt
      (fun t => sourceJet A (sourceAxis ζ color t) moves factors)
      (sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors)
      (Icc (0:ℝ) 1) x := by
  have h := hJet D K trial hDomain A hA factors hFactors moves ζ color hMoves
  obtain ⟨hw, hint, _⟩ := h
  have heq : ∀ t ∈ Icc (0:ℝ) 1,
      sourceJet A (sourceAxis ζ color t) moves factors =
        sourceJet A (sourceAxis ζ color 0) moves factors +
          ∫ u in (0:ℝ)..t, sourceJet A (sourceAxis ζ color u) (moves ++ [color]) factors := by
    intro t ht
    have hi : sourceJet A (sourceAxis ζ color t) moves factors -
        sourceJet A (sourceAxis ζ color 0) moves factors =
          ∫ u in (0:ℝ)..t, sourceJet A (sourceAxis ζ color u) (moves ++ [color]) factors :=
      hint 0 ⟨t, ht⟩ ht.1
    linarith
  have hFTC : HasDerivWithinAt
      (fun t => ∫ u in (0:ℝ)..t, sourceJet A (sourceAxis ζ color u) (moves ++ [color]) factors)
      (sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors) (Icc (0:ℝ) 1) x := by
    have hxFact : Fact (x ∈ Icc (0:ℝ) 1) := ⟨hx⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · exact (hw.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
    · exact hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    · exact hw.continuousWithinAt hx
  exact (hFTC.const_add (sourceJet A (sourceAxis ζ color 0) moves factors)).congr_of_mem
    (fun t ht => heq t ht) hx

private theorem contDiffOn_of_deriv_chain
    (f : ℕ → ℝ → ℝ) : ∀ n : ℕ,
      ContinuousOn (f n) (Icc (0:ℝ) 1) →
      (∀ k, k < n → ∀ x ∈ Icc (0:ℝ) 1,
        HasDerivWithinAt (f k) (f (k+1) x) (Icc (0:ℝ) 1) x) →
      ContDiffOn ℝ n (f 0) (Icc (0:ℝ) 1) := by
  intro n
  induction n generalizing f with
  | zero =>
      intro hcont _
      simpa only [Nat.cast_zero, contDiffOn_zero] using hcont
  | succ n ih =>
      intro hcont hderiv
      simp only [Nat.cast_add, Nat.cast_one] at *
      rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1))]
      refine ⟨?_, by simp, ?_⟩
      · intro x hx
        exact (hderiv 0 (by omega) x hx).differentiableWithinAt
      · have htail : ContinuousOn (fun x => f (n+1) x) (Icc (0:ℝ) 1) := hcont
        have htailDeriv : ∀ k, k < n → ∀ x ∈ Icc (0:ℝ) 1,
            HasDerivWithinAt (fun x => f (k+1) x) (f ((k+1)+1) x)
              (Icc (0:ℝ) 1) x := by
          intro k hk x hx
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            hderiv (k+1) (by omega) x hx
        have htailCD := ih (fun k => f (k+1)) htail htailDeriv
        exact htailCD.congr (fun x hx =>
          (hderiv 0 (by omega) x hx).derivWithin
            ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)).uniqueDiffWithinAt hx))

private theorem sourceJetPath_contDiffOn
    (hJet : CompensatedSourceRepeatedSourceJetStatement)
    (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (hDomain : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hFactors : ∀ X ∈ factors, 0 < X.arity)
    (ζ : SourceParameters) (color : Fin 2) (pre : List (Fin 2)) (n : ℕ)
    (hPre : pre.length < 4) (hLen : pre.length + n ≤ 4) :
    ContDiffOn ℝ n
      (fun x => sourceJet A (sourceAxis ζ color x) pre factors)
      (Icc (0:ℝ) 1) := by
  let f : ℕ → ℝ → ℝ := fun k x =>
    sourceJet A (sourceAxis ζ color x) (pre ++ List.replicate k color) factors
  have hlast : ContinuousOn (f n) (Icc (0:ℝ) 1) := by
    by_cases hn : n = 0
    · subst n
      have hderiv : ∀ x ∈ Icc (0:ℝ) 1,
          HasDerivWithinAt (f 0) (f 1 x) (Icc (0:ℝ) 1) x := by
        intro x hx
        have hmoves : (pre ++ List.replicate 0 color).length < 4 := by simpa using hPre
        have hh := sourceJet_hasDerivWithinAt_of_repeated hJet D K trial hDomain A hA
          factors hFactors (pre ++ List.replicate 0 color) hmoves ζ color x hx
        simpa [f, List.replicate_succ'] using hh
      exact HasDerivWithinAt.continuousOn hderiv
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      let moves := pre ++ List.replicate (n-1) color
      have hmoves : moves.length < 4 := by
        simp [moves]
        omega
      have hcall := hJet D K trial hDomain A hA factors hFactors moves ζ color hmoves
      obtain ⟨hcont, _, _⟩ := hcall
      have heq : moves ++ [color] = pre ++ List.replicate n color := by
        cases n with
        | zero => omega
        | succ m => simp [moves, List.replicate_succ']
      exact hcont.congr (fun x hx => by
        change sourceJet A (sourceAxis ζ color x) (pre ++ List.replicate n color) factors =
          sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors
        rw [← heq])
  have hderiv : ∀ k, k < n → ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (f k) (f (k+1) x) (Icc (0:ℝ) 1) x := by
    intro k hk x hx
    have hmoves : (pre ++ List.replicate k color).length < 4 := by
      simp
      omega
    have hh := sourceJet_hasDerivWithinAt_of_repeated hJet D K trial hDomain A hA
      factors hFactors (pre ++ List.replicate k color) hmoves ζ color x hx
    simpa [f, List.replicate_succ'] using hh
  have hCD := contDiffOn_of_deriv_chain f n hlast hderiv
  exact hCD.congr (fun x hx => by simp [f])

private theorem sourceAxis_sourceFace_zero (x y : ℝ) :
    sourceAxis (sourceFace 0 y) 0 x = sourceFace x y := by
  funext i
  fin_cases i <;> simp [sourceAxis, sourceFace]

private theorem sourceAxis_sourceFace_one (y : ℝ) :
    sourceAxis (sourceFace 0 0) 1 y = sourceFace 0 y := by
  funext i
  fin_cases i <;> simp [sourceAxis, sourceFace]

private theorem sourceFace_zero_coe (y : ℝ) :
    ((sourceFace 0 y 0 : Level) : ℝ) = 0 := by
  simp [sourceFace, sourceParameter, projIcc_left]

private theorem sourceJet_nil_value {D : Trial} (A : SourceChoices D) (X : RawTreeTest D)
    (ζ : SourceParameters) :
    sourceJet A ζ [] [X] = X.value ζ := by
  simp only [sourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private theorem singleForkSchedule_antitone (p : Level) : Antitone (singleForkSchedule p) := by
  apply antitone_nat_of_succ_le
  intro n
  cases n with
  | zero => simp [singleForkSchedule]; exact p.2.2
  | succ n =>
      by_cases hn : n = 0
      · subst n
        simp [singleForkSchedule]
      · simp [singleForkSchedule, hn]

private theorem protectedSchedule_antitone (p q : Level) (hqp : q ≤ p) :
    Antitone (protectedSchedule p q) := by
  apply antitone_nat_of_succ_le
  intro n
  cases n with
  | zero => simp [protectedSchedule]; exact p.2.2
  | succ n =>
      cases n with
      | zero => simpa [protectedSchedule] using hqp
      | succ n => simp [protectedSchedule]

private def singleForkOriginal (p : Level) : OriginalTree 2 :=
  ⟨2, singleForkTree, singleForkSchedule p,
    ⟨singleForkSchedule_antitone p, by simp [singleForkSchedule], by simp [singleForkSchedule]⟩,
    singleForkLabels⟩

private def protectedOriginal (p q : Level) (hqp : q ≤ p) : OriginalTree 4 :=
  ⟨3, protectedTree, protectedSchedule p q,
    ⟨protectedSchedule_antitone p q hqp, by simp [protectedSchedule], by simp [protectedSchedule]⟩,
    protectedLabels⟩

private def singleProbeTest (D : Trial) : SourceTest D 2 := fun σ =>
  sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def protectedProbeTest (D : Trial) : SourceTest D 4 := fun σ =>
  sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def protectedClipTest (D : Trial) (q : Level) : SourceTest D 4 := fun σ =>
  clip (endpointWidth D.N)
      (QuantitativePaper.overlap (D.N-1) (fun i => σ 2 ⟨i.val, by omega⟩)
        (fun i => σ 3 ⟨i.val, by omega⟩) - expectedSelfOverlap D q) - clipMean D q

private theorem probe_one_eq (D : Trial) (p q : Level) (ζ : SourceParameters) :
    probeTest D .oneOriginal p q ζ =
      originalTestValue D ζ (singleForkOriginal p) (singleProbeTest D) := by
  simp only [probeTest, originalTestValue, singleForkOriginal, singleProbeTest]
  have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
      singleForkSchedule p := by
    funext j
    rcases j with _ | _ | j <;> simp [singleForkSchedule]
  rw [hs]
  rfl

private theorem probe_protected_eq (D : Trial) (p q : Level) (hqp : q ≤ p)
    (ζ : SourceParameters) :
    probeTest D .protectedPair p q ζ =
      originalTestValue D ζ (protectedOriginal p q hqp)
          (fun σ => protectedProbeTest D σ * protectedClipTest D q σ) -
        originalTestValue D ζ (protectedOriginal p q hqp) (protectedProbeTest D) *
          originalTestValue D ζ (protectedOriginal p q hqp) (protectedClipTest D q) := by
  simp only [probeTest, originalTestValue, protectedOriginal]
  rfl

private theorem probe_rep (hHist : PrescribedHistoryExistenceStatement) (D : Trial)
    (tag : MarkedTest) (p q : Level) (hdom : activeOriginalDomain D tag p q) :
    ∃ X1 X2 X3 : RawTreeTest D, 0 < X1.arity ∧ 0 < X2.arity ∧ 0 < X3.arity ∧
      ∀ ζ : SourceParameters, probeTest D tag p q ζ =
        X1.value ζ - X2.value ζ * X3.value ζ := by
  cases tag with
  | oneOriginal =>
    obtain ⟨H, hH, -⟩ := hHist 2 0 (singleForkOriginal p) (fun i => Fin.elim0 i) (by norm_num)
      (by intro i; exact Fin.elim0 i)
    refine ⟨⟨2, H, singleProbeTest D⟩, ⟨2, H, fun _ => 0⟩, ⟨2, H, fun _ => 0⟩,
      by norm_num, by norm_num, by norm_num, fun ζ => ?_⟩
    have h0 : ∀ G : OriginalTree 2, originalTestValue D ζ G (fun _ => (0:ℝ)) = 0 := by
      intro G
      simp [originalTestValue]
    simp only [RawTreeTest.value, hH, h0, zero_mul, sub_zero]
    exact probe_one_eq D p q ζ
  | protectedPair =>
    have hqp : q ≤ p := by
      simp only [activeOriginalDomain, orderedOriginals] at hdom
      exact hdom.2.2
    obtain ⟨H, hH, -⟩ := hHist 4 0 (protectedOriginal p q hqp) (fun i => Fin.elim0 i) (by norm_num)
      (by intro i; exact Fin.elim0 i)
    refine ⟨⟨4, H, fun σ => protectedProbeTest D σ * protectedClipTest D q σ⟩,
      ⟨4, H, protectedProbeTest D⟩, ⟨4, H, protectedClipTest D q⟩,
      by norm_num, by norm_num, by norm_num, fun ζ => ?_⟩
    simp only [RawTreeTest.value, hH]
    exact probe_protected_eq D p q hqp ζ

private theorem raw_regularity
    (hJet : CompensatedSourceRepeatedSourceJetStatement)
    (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (hDomain : sourceTestDomain D K trial)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (X : RawTreeTest D) (hX : 0 < X.arity) :
    ContDiffOn ℝ 4 (fun x => X.value (sourceFace x 0)) (Icc (0:ℝ) 1) ∧
    (∀ y : ℝ, HasDerivWithinAt (fun x => X.value (sourceFace x y))
      (sourceJet A (sourceFace 0 y) [0] [X]) (Icc (0:ℝ) 1) 0) ∧
    ContDiffOn ℝ 3 (fun y => sourceJet A (sourceFace 0 y) [0] [X]) (Icc (0:ℝ) 1) ∧
    ContDiffOn ℝ 3 (fun y => X.value (sourceFace 0 y)) (Icc (0:ℝ) 1) := by
  have hFac : ∀ Y ∈ [X], 0 < Y.arity := by
    intro Y hY
    rw [List.mem_singleton.1 hY]
    exact hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (fun x => X.value (sourceFace x 0)) =
        fun x => sourceJet A (sourceAxis (sourceFace 0 0) 0 x) [] [X] := by
      funext x
      rw [sourceJet_nil_value, sourceAxis_sourceFace_zero]
    rw [e]
    exact sourceJetPath_contDiffOn hJet D K trial hDomain A hA [X] hFac (sourceFace 0 0) 0 [] 4
      (by simp) (by simp)
  · intro y
    have hd := hJet D K trial hDomain A hA [X] hFac [] (sourceFace 0 y) 0 (by simp)
    obtain ⟨-, -, hd⟩ := hd
    simp only [sourceFace_zero_coe, sourceAxis_sourceFace_zero, List.nil_append,
      sourceJet_nil_value] at hd
    exact hd
  · have e : (fun y => sourceJet A (sourceFace 0 y) [0] [X]) =
        fun y => sourceJet A (sourceAxis (sourceFace 0 0) 1 y) [0] [X] := by
      funext y
      rw [sourceAxis_sourceFace_one]
    rw [e]
    exact sourceJetPath_contDiffOn hJet D K trial hDomain A hA [X] hFac (sourceFace 0 0) 1 [0] 3
      (by simp) (by simp)
  · have e : (fun y => X.value (sourceFace 0 y)) =
        fun y => sourceJet A (sourceAxis (sourceFace 0 0) 1 y) [] [X] := by
      funext y
      rw [sourceJet_nil_value, sourceAxis_sourceFace_one]
    rw [e]
    exact sourceJetPath_contDiffOn hJet D K trial hDomain A hA [X] hFac (sourceFace 0 0) 1 [] 3
      (by simp) (by simp)

private theorem taylor_eval_two (f : ℝ → ℝ) :
    taylorWithinEval f 2 (Icc (0:ℝ) 1) 0 1 =
      f 0 + iteratedDerivWithin 1 f (Icc 0 1) 0 + iteratedDerivWithin 2 f (Icc 0 1) 0 / 2 := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  norm_num [smul_eq_mul, Nat.factorial]
  ring

private theorem taylor_eval_three (f : ℝ → ℝ) :
    taylorWithinEval f 3 (Icc (0:ℝ) 1) 0 1 =
      f 0 + iteratedDerivWithin 1 f (Icc 0 1) 0 + iteratedDerivWithin 2 f (Icc 0 1) 0 / 2 +
        iteratedDerivWithin 3 f (Icc 0 1) 0 / 6 := by
  rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
    taylor_within_zero_eval]
  norm_num [smul_eq_mul, Nat.factorial]
  ring

private theorem taylor_two_expansion (f : ℝ → ℝ) (hf : ContDiffOn ℝ 3 f (Icc (0:ℝ) 1)) :
    f 1 = f 0 + iteratedDerivWithin 1 f (Icc 0 1) 0 + iteratedDerivWithin 2 f (Icc 0 1) 0 / 2 +
      ∫ t in (0:ℝ)..1, (1 - t) ^ 2 / 2 * iteratedDerivWithin 3 f (Icc 0 1) t := by
  have h := taylor_integral_remainder (f := f) (x := 1) (x₀ := 0) (n := 2)
    (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact_mod_cast hf)
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1), taylor_eval_two] at h
  have hint : ∫ t in (0:ℝ)..1,
      ((1 - t) ^ 2 / (Nat.factorial 2 : ℝ)) • iteratedDerivWithin (2 + 1) f (Icc 0 1) t
      = ∫ t in (0:ℝ)..1, (1 - t) ^ 2 / 2 * iteratedDerivWithin 3 f (Icc 0 1) t := by
    congr 1
  linarith

private theorem taylor_four_expansion (f : ℝ → ℝ) (hf : ContDiffOn ℝ 4 f (Icc (0:ℝ) 1)) :
    f 1 = f 0 + iteratedDerivWithin 1 f (Icc 0 1) 0 + iteratedDerivWithin 2 f (Icc 0 1) 0 / 2 +
      iteratedDerivWithin 3 f (Icc 0 1) 0 / 6 +
      ∫ t in (0:ℝ)..1, (1 - t) ^ 3 / 6 * iteratedDerivWithin 4 f (Icc 0 1) t := by
  have h := taylor_integral_remainder (f := f) (x := 1) (x₀ := 0) (n := 3)
    (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact_mod_cast hf)
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1), taylor_eval_three] at h
  have hint : ∫ t in (0:ℝ)..1,
      ((1 - t) ^ 3 / (Nat.factorial 3 : ℝ)) • iteratedDerivWithin (3 + 1) f (Icc 0 1) t
      = ∫ t in (0:ℝ)..1, (1 - t) ^ 3 / 6 * iteratedDerivWithin 4 f (Icc 0 1) t := by
    congr 1
  linarith

end SKUpper

public theorem SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.main :
    SKUpper.CompensatedSourceV2Statement → SKUpper.OrdinaryContactStatement →
    SKUpper.PenalizedSlopeStatement → SKUpper.VarianceMapTransportStatement →
    SKUpper.SpinMomentsBracketsStatement →
    SKUpper.ActiveRowCornersPureTaylorCornerStatement := by
  intro hSource _ _ _ _
  obtain ⟨-, -, -, -, -, h6, -, -, -, -, hJet, -⟩ := hSource
  obtain ⟨hHist, hRealize⟩ := h6
  intro D K trial hDomain tag p q hOrig
  obtain ⟨A, hA⟩ := hRealize D K trial hDomain
  obtain ⟨X1, X2, X3, h1, h2, h3, hrep⟩ := probe_rep hHist D tag p q hOrig
  obtain ⟨a1, b1, c1, d1⟩ := raw_regularity hJet D K trial hDomain A hA X1 h1
  obtain ⟨a2, b2, c2, d2⟩ := raw_regularity hJet D K trial hDomain A hA X2 h2
  obtain ⟨a3, b3, c3, d3⟩ := raw_regularity hJet D K trial hDomain A hA X3 h3
  have hJeq : activePureRow D tag p q = fun x =>
      X1.value (sourceFace x 0) - X2.value (sourceFace x 0) * X3.value (sourceFace x 0) :=
    funext fun x => hrep (sourceFace x 0)
  have hJc : ContDiffOn ℝ 4 (activePureRow D tag p q) (Icc (0:ℝ) 1) := by
    rw [hJeq]
    exact a1.sub (a2.mul a3)
  have hLfun : ∀ y : ℝ, activeMixedRow D tag p q y =
      sourceJet A (sourceFace 0 y) [0] [X1] -
        (sourceJet A (sourceFace 0 y) [0] [X2] * X3.value (sourceFace 0 y) +
          X2.value (sourceFace 0 y) * sourceJet A (sourceFace 0 y) [0] [X3]) := by
    intro y
    have hfun : (fun x => activeRowValue D tag p q x y) =
        fun x => X1.value (sourceFace x y) - X2.value (sourceFace x y) * X3.value (sourceFace x y) :=
      funext fun x => hrep (sourceFace x y)
    have hd := (b1 y).sub ((b2 y).mul (b3 y))
    unfold activeMixedRow
    rw [hfun]
    exact hd.derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) 0 (left_mem_Icc.2 (by norm_num)))
  have hLeq : activeMixedRow D tag p q = fun y =>
      sourceJet A (sourceFace 0 y) [0] [X1] -
        (sourceJet A (sourceFace 0 y) [0] [X2] * X3.value (sourceFace 0 y) +
          X2.value (sourceFace 0 y) * sourceJet A (sourceFace 0 y) [0] [X3]) :=
    funext hLfun
  have hLc : ContDiffOn ℝ 3 (activeMixedRow D tag p q) (Icc (0:ℝ) 1) := by
    rw [hLeq]
    exact c1.sub ((c2.mul d3).add (d2.mul c3))
  have hL0 : activeMixedRow D tag p q 0 =
      iteratedDerivWithin 1 (activePureRow D tag p q) (Icc (0:ℝ) 1) 0 := by
    rw [iteratedDerivWithin_one]
    rfl
  dsimp only
  refine ⟨hJc, hLc, hL0, ?_⟩
  have tJ := taylor_four_expansion _ hJc
  have tL := taylor_two_expansion _ hLc
  rw [hL0] at tL
  simp only [fourthTaylorTerms]
  linarith
