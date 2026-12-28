module
public import SKUpper.Statements.III.ActiveRowCornersParts
public import SKUpper.MarkedAdapters.Blocks

@[expose] public section
noncomputable section
open FourPapersCommon MeasureTheory Set Filter
open scoped Topology
namespace SKUpper

private theorem singleForkSchedule_antitone (p : Level) : Antitone (singleForkSchedule p) := by
  intro i j hij
  obtain rfl | i := i
  · simp [singleForkSchedule]
    exact le_top
  obtain rfl | i := i
  · rcases j with _ | j
    · omega
    rcases j with _ | j
    · rfl
    exact bot_le
  obtain _ | _ | j := j
  · omega
  · omega
  · rfl

private theorem protectedSchedule_antitone {p q : Level} (hqp : q ≤ p) :
    Antitone (protectedSchedule p q) := by
  intro i j hij
  obtain rfl | rfl | rfl | i := i
  · exact le_top
  · obtain _ | _ | _ | j := j
    · omega
    · rfl
    · exact hqp
    · exact bot_le
  · obtain _ | _ | _ | j := j
    · omega
    · omega
    · rfl
    · exact bot_le
  · obtain _ | _ | _ | j := j
    · omega
    · omega
    · omega
    · rfl

private def singleForkOriginal (p : Level) : OriginalTree 2 :=
  ⟨2, singleForkTree, singleForkSchedule p, ⟨singleForkSchedule_antitone p, rfl, rfl⟩,
    singleForkLabels⟩

private def protectedOriginal (p q : Level) (hqp : q ≤ p) : OriginalTree 4 :=
  ⟨3, protectedTree, protectedSchedule p q, ⟨protectedSchedule_antitone hqp, rfl, rfl⟩,
    protectedLabels⟩

private def connectedAppendsOfRealized {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) {k : ℕ} (H : HistoryTree k) (hk : 0 < k) :
    ConnectedAppends D k where
  base := H
  first := A k H
  firstGeometry := (hA k H hk).1
  second u := A (u.apply (A k H)).arity (u.apply (A k H)).after
  secondGeometry u :=
    let B := u.apply (A k H)
    (hA B.arity B.after (Nat.zero_lt_of_lt B.first.isLt)).1

private theorem singleForkAppends_nonempty {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (hprescribed : PrescribedHistoryExistenceStatement)
    (p : Level) : Nonempty (singleForkAppendsChoice D p) := by
  obtain ⟨H, horiginal, hnext, hmarks, _⟩ :=
    hprescribed 2 1 (singleForkOriginal p) (fun _ => [.advance]) (by decide)
      (fun _ => ⟨1, rfl⟩)
  exact ⟨⟨connectedAppendsOfRealized hA H (by decide),
    ⟨singleForkSchedule_antitone p, horiginal⟩, hmarks 0, hnext⟩⟩

private theorem protectedAppends_nonempty {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (hprescribed : PrescribedHistoryExistenceStatement)
    {p q : Level} (hqp : q ≤ p) : Nonempty (protectedAppendsChoice D p q) := by
  let paths : Fin 2 → List FieldStep := ![[.advance], [.advance, .left, .advance]]
  have hpaths (i : Fin 2) :
      ∃ d, fieldNodeDepth (protectedOriginal p q hqp).tree (paths i) = some d := by
    fin_cases i
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨H, horiginal, hnext, hmarks, _⟩ :=
    hprescribed 4 2 (protectedOriginal p q hqp) paths (by decide) hpaths
  exact ⟨⟨connectedAppendsOfRealized hA H (by decide),
    ⟨protectedSchedule_antitone hqp, horiginal⟩, hmarks 0, hmarks 1, hnext⟩⟩

private def singleForkProbe (D : Trial) : SourceTest D 2 :=
  fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def protectedProbe (D : Trial) : SourceTest D 4 :=
  fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)

private def protectedClip (D : Trial) (q : Level) : SourceTest D 4 :=
  fun σ => rawProtectedTest D q false (σ 2) (σ 3)

private theorem probeTest_singleFork (D : Trial) (p q : Level) (ζ : SourceParameters)
    (G : OriginalTree 2) (hG : IsSingleForkOriginal p G) :
    probeTest D .oneOriginal p q ζ = originalTestValue D ζ G (singleForkProbe D) := by
  obtain ⟨_, rfl⟩ := hG
  have hs : (fun j : ℕ => if j = 0 then (1 : Level) else if j = 1 then p else 0) =
      singleForkSchedule p := by
    funext j
    obtain rfl | rfl | j := j <;> rfl
  unfold probeTest
  rw [hs]
  rfl

private theorem probeTest_protected (D : Trial) (p q : Level) (ζ : SourceParameters)
    (G : OriginalTree 4) (hG : IsProtectedOriginal p q G) :
    probeTest D .protectedPair p q ζ =
      originalTestValue D ζ G (fun σ => protectedProbe D σ * protectedClip D q σ) -
        originalTestValue D ζ G (protectedProbe D) * originalTestValue D ζ G (protectedClip D q) := by
  obtain ⟨_, rfl⟩ := hG
  rfl

private theorem sourceAxis_face_zero (a b x : ℝ) :
    sourceAxis (sourceFace a b) 0 x = sourceFace x b := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem sourceAxis_face_one (a b y : ℝ) :
    sourceAxis (sourceFace a b) 1 y = sourceFace a y := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem sourceJet_deriv_face_zero {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hjet : CompensatedSourceRepeatedSourceJetStatement) (hdomain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hmoves : moves.length < 4) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x => sourceJet A (sourceFace x b) moves factors)
      (sourceJet A (sourceFace a b) (moves ++ [0]) factors) (Icc 0 1) a := by
  have hd := (hjet D K trial hdomain A hA factors hpos moves (sourceFace a b) 0 hmoves).2.2
  have hpoint : ((sourceFace a b 0 : Level) : ℝ) = a := by
    change (sourceParameter a : ℝ) = a
    exact congrArg Subtype.val (Set.projIcc_of_mem _ ha)
  simpa only [sourceAxis_face_zero, hpoint] using hd

private theorem sourceJet_deriv_face_one {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hjet : CompensatedSourceRepeatedSourceJetStatement) (hdomain : sourceTestDomain D K trial)
    {A : SourceChoices D} (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hmoves : moves.length < 4) {a b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y => sourceJet A (sourceFace a y) moves factors)
      (sourceJet A (sourceFace a b) (moves ++ [1]) factors) (Icc 0 1) b := by
  have hd := (hjet D K trial hdomain A hA factors hpos moves (sourceFace a b) 1 hmoves).2.2
  have hpoint : ((sourceFace a b 1 : Level) : ℝ) = b := by
    change (sourceParameter b : ℝ) = b
    exact congrArg Subtype.val (Set.projIcc_of_mem _ hb)
  simpa only [sourceAxis_face_one, hpoint] using hd

def activeRowRawJet {D : Trial} (A : SourceChoices D) (a b : ℝ)
    (factors subtracted : List (RawTreeTest D)) (moves : List (Fin 2)) : ℝ :=
  sourceJet A (sourceFace a b) moves factors - sourceJet A (sourceFace a b) moves subtracted

private theorem activeRowValue_as_sourceJet {D : Trial} {A : SourceChoices D}
    (hA : RealizedSourceChoices D A) (hprescribed : PrescribedHistoryExistenceStatement)
    {tag : MarkedTest} {p q : Level} (horiginal : activeOriginalDomain D tag p q) :
    ∃ factors subtracted : List (RawTreeTest D),
      (∀ X ∈ factors, 0 < X.arity) ∧ (∀ X ∈ subtracted, 0 < X.arity) ∧
        ∀ a b, activeRowValue D tag p q a b = activeRowRawJet A a b factors subtracted [] := by
  cases tag with
  | oneOriginal =>
    have hchoice := singleForkAppends_nonempty hA hprescribed p
    let H := (Classical.choice hchoice).val.base
    have hH : IsSingleForkOriginal p H.original := (Classical.choice hchoice).property.1
    refine ⟨[⟨2, H, singleForkProbe D⟩], [⟨2, H, fun _ => 0⟩], ?_, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_singleton] at hX
      subst X
      exact Nat.zero_lt_succ 1
    · intro X hX
      simp only [List.mem_singleton] at hX
      subst X
      exact Nat.zero_lt_succ 1
    · intro a b
      rw [activeRowValue, probeTest_singleFork D p q _ H.original hH]
      simp [activeRowRawJet, sourceJet, RawTreeTest.value, originalTestValue]
  | protectedPair =>
    have hchoice := protectedAppends_nonempty hA hprescribed horiginal.2.2
    let H := (Classical.choice hchoice).val.base
    have hH : IsProtectedOriginal p q H.original := (Classical.choice hchoice).property.1
    refine ⟨[⟨4, H, fun σ => protectedProbe D σ * protectedClip D q σ⟩],
      [⟨4, H, protectedProbe D⟩, ⟨4, H, protectedClip D q⟩], ?_, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_singleton] at hX
      subst X
      exact Nat.zero_lt_succ 3
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl <;> exact Nat.zero_lt_succ 3
    · intro a b
      rw [activeRowValue, probeTest_protected D p q _ H.original hH]
      simp [activeRowRawJet, sourceJet, RawTreeTest.value]

theorem activeRow_rawDerivatives {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (hjet : CompensatedSourceRepeatedSourceJetStatement) (hmix : Marked.MixedSourceCornerStatement)
    (hdomain : sourceTestDomain D K trial)
    {tag : MarkedTest} {p q : Level} (horiginal : activeOriginalDomain D tag p q) :
    ∃ (A : SourceChoices D) (factors subtracted : List (RawTreeTest D)),
      RealizedSourceChoices D A ∧
      (∀ X ∈ factors, 0 < X.arity) ∧ (∀ X ∈ subtracted, 0 < X.arity) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, activeMixedRow D tag p q y = activeRowRawJet A 0 y factors subtracted [0]) ∧
      derivWithin (activeMixedRow D tag p q) (Icc 0 1) 0 = activeRowRawJet A 0 0 factors subtracted [0, 1] ∧
      derivWithin (fun x => derivWithin (activeRowValue D tag p q x) (Icc 0 1) 0) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [1, 0] ∧
      iteratedDerivWithin 2 (activePureRow D tag p q) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [0, 0] ∧
      iteratedDerivWithin 3 (activePureRow D tag p q) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [0, 0, 0] ∧
      iteratedDerivWithin 2 (activeMixedRow D tag p q) (Icc 0 1) 0 =
        activeRowRawJet A 0 0 factors subtracted [0, 1, 1] ∧
      activeRowRawJet A 0 0 factors subtracted [0, 1] = activeRowRawJet A 0 0 factors subtracted [1, 0] := by
  obtain ⟨hprescribed, hexists⟩ := appends
  obtain ⟨A, hA⟩ := hexists D K trial hdomain
  obtain ⟨factors, subtracted, hfactors, hsubtracted, h0⟩ :=
    activeRowValue_as_sourceJet hA hprescribed horiginal
  let I := Icc (0 : ℝ) 1
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hzero : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  let jet := fun moves a b => activeRowRawJet A a b factors subtracted moves
  have hd0 (moves : List (Fin 2)) (hlen : moves.length < 4) (a b : ℝ) (ha : a ∈ I) :
      HasDerivWithinAt (fun x => jet moves x b) (jet (moves ++ [0]) a b) I a :=
    (sourceJet_deriv_face_zero hjet hdomain hA factors hfactors moves hlen ha).sub
      (sourceJet_deriv_face_zero hjet hdomain hA subtracted hsubtracted moves hlen ha)
  have hd1 (moves : List (Fin 2)) (hlen : moves.length < 4) (a b : ℝ) (hb : b ∈ I) :
      HasDerivWithinAt (fun y => jet moves a y) (jet (moves ++ [1]) a b) I b :=
    (sourceJet_deriv_face_one hjet hdomain hA factors hfactors moves hlen hb).sub
      (sourceJet_deriv_face_one hjet hdomain hA subtracted hsubtracted moves hlen hb)
  have hx (x y : ℝ) (hx : x ∈ I) :
      derivWithin (fun u => activeRowValue D tag p q u y) I x = jet [0] x y := by
    have eq : (fun u => activeRowValue D tag p q u y) = fun u => jet [] u y :=
      funext fun u => h0 u y
    rw [eq]
    exact (hd0 [] (by decide) x y hx).derivWithin (hI x hx)
  have hy (x y : ℝ) (hy : y ∈ I) :
      derivWithin (activeRowValue D tag p q x) I y = jet [1] x y := by
    have eq : activeRowValue D tag p q x = fun u => jet [] x u := funext (h0 x)
    rw [eq]
    exact (hd1 [] (by decide) x y hy).derivWithin (hI y hy)
  have hl : EqOn (activeMixedRow D tag p q) (fun y => jet [0] 0 y) I :=
    fun y _ => hx 0 y hzero
  have hl1 : EqOn (derivWithin (activeMixedRow D tag p q) I) (fun y => jet [0, 1] 0 y) I := by
    intro y hy
    rw [derivWithin_congr hl (hl hy)]
    exact (hd1 [0] (by decide) 0 y hy).derivWithin (hI y hy)
  have hother : EqOn (fun x => derivWithin (activeRowValue D tag p q x) I 0)
      (fun x => jet [1] x 0) I := fun x _ => hy x 0 hzero
  have hj1 : EqOn (derivWithin (activePureRow D tag p q) I) (fun x => jet [0] x 0) I :=
    fun x hxmem => hx x 0 hxmem
  have hj2 : EqOn (iteratedDerivWithin 2 (activePureRow D tag p q) I) (fun x => jet [0, 0] x 0) I := by
    intro x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hj1 (hj1 hx)]
    exact (hd0 [0] (by decide) x 0 hx).derivWithin (hI x hx)
  refine ⟨A, factors, subtracted, hA, hfactors, hsubtracted, hl, hl1 hzero, ?_, hj2 hzero, ?_, ?_, ?_⟩
  · rw [derivWithin_congr hother (hother hzero)]
    exact (hd0 [1] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)
  · rw [iteratedDerivWithin_succ, derivWithin_congr hj2 (hj2 hzero)]
    exact (hd0 [0, 0] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hl1 (hl1 hzero)]
    exact (hd1 [0, 1] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)
  · change sourceJet A (Marked.squareParameters 0 0) [0, 1] factors -
          sourceJet A (Marked.squareParameters 0 0) [0, 1] subtracted =
        sourceJet A (Marked.squareParameters 0 0) [1, 0] factors -
          sourceJet A (Marked.squareParameters 0 0) [1, 0] subtracted
    rw [hmix D K trial hdomain A hA factors hfactors, hmix D K trial hdomain A hA subtracted hsubtracted]

theorem activeRow_mixedOrders_of_source
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (hjet : CompensatedSourceRepeatedSourceJetStatement)
    (hnormal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (hdomain : sourceTestDomain D K trial)
    {tag : MarkedTest} {p q : Level} (horiginal : activeOriginalDomain D tag p q) :
    derivWithin (activeMixedRow D tag p q) (Icc 0 1) 0 =
      derivWithin (fun x => derivWithin (activeRowValue D tag p q x) (Icc 0 1) 0) (Icc 0 1) 0 := by
  have hmixed := Marked.mixedCorner_of_physicalSlopes hnormal
    (Marked.sourceSlopes_of_frozen hjet) (Marked.sourceThirdSlopes_of_frozen hjet)
  obtain ⟨_, _, _, _, _, _, _, hfirst, hsecond, _, _, _, heq⟩ :=
    activeRow_rawDerivatives appends hjet hmixed hdomain horiginal
  exact hfirst.trans (heq.trans hsecond.symm)

end SKUpper
