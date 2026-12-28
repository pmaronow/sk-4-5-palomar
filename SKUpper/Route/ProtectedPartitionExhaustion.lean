module
public import SKUpper.Route.PayingMoveIntegration
public import SKUpper.Route.PositiveAppendOrigins
public import SKUpper.Route.ProtectedSeedOrigins
public import SKUpper.Assemblies.III.PairedSignedPartition

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route

theorem marked_testedOrigin_ne_unmarked {k : ℕ} (H : HistoryTree k) (ab : Fin k × Fin k)
    (marked : ∃ m ∈ H.marks, m.vertex = H.testedVertex ab) : H.testedOrigin ab ≠ .unmarked := by
  unfold HistoryTree.testedOrigin
  obtain ⟨m, hm, he⟩ := marked
  cases hp : H.marks.find? (fun M => decide (M.vertex = H.testedVertex ab)) with
  | none =>
    have bad := List.find?_eq_none.mp hp m hm
    simp [he] at bad
  | some n =>
    cases hr : n.rank with
    | none => by_cases h : n.name = 0 <;> simp [hp, hr, h]
    | some w => simp [hp, hr]

theorem unmarkedPayoff_zero_of_paying {D : Trial} {q : Level} (A : ConnectedAppends D 4)
    (seed : CompleteMarkedPairOrigins A.base) (u : A.FirstChoice) (v : A.SecondChoice u)
    (hu : u.coefficient D A.base.skeleton ≠ 0)
    (hv : v.coefficient D (u.apply A.first).after.skeleton ≠ 0) :
    ProtectedReuseChoiceV2.unmarkedPayoff D q A u v = 0 := by
  let U := u.apply A.first
  let V := v.apply (A.second u)
  have first := canonicalAppend_completeMarkedPairOrigins_of_nonzero A.first A.firstGeometry u hu seed
  have second := canonicalAppend_completeMarkedPairOrigins_of_nonzero (A.second u)
    (A.secondGeometry u) v hv first
  have h₁ := marked_testedOrigin_ne_unmarked V.after (V.keep.spin U.first, V.keep.spin U.second)
    (second _ _ (V.keep.spin_injective.ne U.distinct))
  have h₂ := marked_testedOrigin_ne_unmarked V.after (V.first,V.second) (second _ _ V.distinct)
  unfold ProtectedReuseChoiceV2.unmarkedPayoff
  exact ite_eq_right (not_or_intro h₁ h₂)

theorem unmarkedIntegral_zero_of_complete {D : Trial} (q : Level) (A : ConnectedAppends D 4)
    (seed : CompleteMarkedPairOrigins A.base) :
    A.integral (ProtectedReuseChoiceV2.unmarkedPayoff D q A) = 0 := by
  unfold ConnectedAppends.integral
  rw [← withinMoveIntegral_zero (D := D) A.base]
  apply withinMoveIntegral_congr_nonzero (by decide)
  intro u hu
  rw [← withinMoveIntegral_zero (D := D) (u.apply A.first).after]
  apply withinMoveIntegral_congr_nonzero (Nat.zero_lt_of_lt (u.apply A.first).first.isLt)
  exact fun v hv => unmarkedPayoff_zero_of_paying A seed u v hu hv

theorem protectedSeed_complete {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q) :
    CompleteMarkedPairOrigins A.val.base := by
  let H := A.val.base
  obtain ⟨_, hG⟩ := A.property.1
  obtain ⟨m₀, hm₀, _, _, point₀⟩ := A.property.2.1
  obtain ⟨m₁, hm₁, _, _, point₁⟩ := A.property.2.2.1
  have d₀ : fieldNodeDepth H.original.tree [.advance] = some 2 := by rw [hG]; rfl
  have dr : fieldNodeDepth H.original.tree [.advance,.right] = some 2 := by rw [hG]; rfl
  have right : H.contraction.point [.advance,.right] = H.contraction.point [.advance] := by
    have h := H.contraction.edge [.advance] .right 2 2 d₀ dr
    rwa [ite_eq_left rfl] at h
  intro i j ne
  let path := commonFieldPath H.original.tree (H.original.labels i) (H.original.labels j)
  have paths : path = [.advance] ∨ path = [.advance,.left,.advance] ∨ path = [.advance,.right] := by
    dsimp only [path]
    rw [hG]
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
  change ∃ m ∈ H.marks, m.vertex = (H.contraction.point path).1
  rcases paths with early | late | privateSide
  · exact ⟨m₀, hm₀, by rw [early, point₀]⟩
  · exact ⟨m₁, hm₁, by rw [late, point₁]⟩
  · exact ⟨m₀, hm₀, by rw [privateSide, right, point₀]⟩

theorem protectedPair_unmarked_integral_eq {D : Trial} {p q : Level}
    (A : ProtectedReuseChoiceV2 D p q) :
    A.tied.val.integral (ProtectedReuseChoiceV2.unmarkedPayoff D q A.tied.val) =
      A.strict.val.integral (ProtectedReuseChoiceV2.unmarkedPayoff D q A.strict.val) := by
  rw [unmarkedIntegral_zero_of_complete q _ (protectedSeed_complete A.tied),
    unmarkedIntegral_zero_of_complete q _ (protectedSeed_complete A.strict)]

theorem selectedPartition_of_integrability {D : Trial} (source : SourceChoices D)
    (realized : RealizedSourceChoices D source) {p q : Level}
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let A := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    ProtectedReuseChoiceV2.PartitionIntegrability D p q A.strict.val true →
    ProtectedReuseChoiceV2.PartitionIntegrability D p q A.tied.val false →
    (∑ c : Fin 13, A.signedClass c) = A.quadraticDifference := by
  dsimp only
  intro hs ht
  let A := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
  apply A.signedClass_partition hs ht
  have seed := selectedSeed_pairMarked source realized hq hqp hp
  rw [unmarkedIntegral_zero_of_complete q _ (fun i j ne => (seed i j ne).2),
    unmarkedIntegral_zero_of_complete q _ (fun i j ne => (seed i j ne).1)]

def ProtectedPartitionIntegrabilityV1Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass) (p q : Level)
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) (selection : ProtectedReuseSelectionV2 D),
    SectionFive D K tag → IsPrescribed D p → IsPrescribed D q →
    let A := selection p q hq hqp hp
    ProtectedReuseChoiceV2.PartitionIntegrability D p q A.strict.val true ∧
    ProtectedReuseChoiceV2.PartitionIntegrability D p q A.tied.val false

theorem partitionSource_of_integrability (rows : ProtectedPartitionIntegrabilityV1Statement) :
    PairedSignedPartitionSourceStatement := by
  intro D K tag p q hq hqp hp selection dom cp cq
  obtain ⟨hs, ht⟩ := rows D K tag p q hq hqp hp selection dom cp cq
  exact ⟨hs, ht, protectedPair_unmarked_integral_eq _⟩

end SKUpper.Route
