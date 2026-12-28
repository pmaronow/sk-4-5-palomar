module
public import SKUpper.Assemblies.III.ActiveRowMixedCornerAssembly
public import SKUpper.Definitions.Local.III.ProtectedReuseSelectionV2
import all SKUpper.Assemblies.III.ActiveRowRawJet
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.MarkedAdapters.ProtectedSourceChoicesV2

@[expose] public section
noncomputable section

open Set

namespace SKUpper

theorem protectedReuseSelection_boundFamilyV5 (D : Trial) (source : SourceChoices D)
    (realized : RealizedSourceChoices D source) :
    ∃ selection : ProtectedReuseSelectionV2 D, ∀ (p q : Level)
      (hq : 0 < q) (hqp : q < p) (hp : p < 1),
      let A := selection p q hq hqp hp
      A.strict.val = Marked.connectedAppendsOfRealized A.strict.val.base (by decide) source realized ∧
      A.tied.val = Marked.connectedAppendsOfRealized A.tied.val.base (by decide) source realized := by
  let selection : ProtectedReuseSelectionV2 D := fun p q hq hqp hp =>
    ⟨Marked.strictProtectedChoice D hq hqp hp source realized,
      Marked.tiedProtectedChoice D hq (hqp.trans hp) source realized,
      ProtectedGenealogy.collapse protectedLabels hq hqp hp,
      ProtectedGenealogy.collapse_spin protectedLabels hq hqp hp⟩
  exact ⟨selection, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

def protectedReuseSelectionOfRealizedV5 (D : Trial) (source : SourceChoices D)
    (realized : RealizedSourceChoices D source) : ProtectedReuseSelectionV2 D :=
  Classical.choose (protectedReuseSelection_boundFamilyV5 D source realized)

theorem protectedReuseSelectionOfRealizedV5_binds {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) (p q : Level)
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let A := protectedReuseSelectionOfRealizedV5 D source realized p q hq hqp hp
    A.strict.val = Marked.connectedAppendsOfRealized A.strict.val.base (by decide) source realized ∧
    A.tied.val = Marked.connectedAppendsOfRealized A.tied.val.base (by decide) source realized :=
  Classical.choose_spec (protectedReuseSelection_boundFamilyV5 D source realized) p q hq hqp hp

def protectedPacketRawJetV5 {D : Trial} (source : SourceChoices D)
    (H : HistoryTree 4) (q : Level) (a b : ℝ) (moves : List (Fin 2)) : ℝ :=
  let e : SourceTest D 4 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let C : SourceTest D 4 := fun σ => rawProtectedTest D q false (σ 2) (σ 3)
  activeRowRawJet source a b [⟨4, H, fun σ => e σ * C σ⟩] [⟨4, H, e⟩, ⟨4, H, C⟩] moves

theorem protectedPacketRawSecondDerivativesV5 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    {p q : Level} (packet : protectedAppendsChoice D p q) :
    let H := packet.val.base
    let I := Icc (0 : ℝ) 1
    let J := activePureRow D .protectedPair p q
    let L := activeMixedRow D .protectedPair p q
    (∀ y ∈ I, L y = protectedPacketRawJetV5 source H q 0 y [0]) ∧
    iteratedDerivWithin 2 J I 0 = protectedPacketRawJetV5 source H q 0 0 [0, 0] ∧
    derivWithin L I 0 = protectedPacketRawJetV5 source H q 0 0 [0, 1] ∧
    derivWithin (fun x => derivWithin (activeRowValue D .protectedPair p q x) I 0) I 0 =
      protectedPacketRawJetV5 source H q 0 0 [1, 0] := by
  let H := packet.val.base
  let I := Icc (0 : ℝ) 1
  let e : SourceTest D 4 := fun σ => sourceProbeFeature D 0 (σ 0) * sourceProbeFeature D 0 (σ 1)
  let C : SourceTest D 4 := fun σ => rawProtectedTest D q false (σ 2) (σ 3)
  let F : List (RawTreeTest D) := [⟨4, H, fun σ => e σ * C σ⟩]
  let G : List (RawTreeTest D) := [⟨4, H, e⟩, ⟨4, H, C⟩]
  let jet := fun moves a b => protectedPacketRawJetV5 source H q a b moves
  have hF : ∀ X ∈ F, 0 < X.arity := by
    intro X hX
    simp only [F, List.mem_singleton] at hX
    subst X
    exact Nat.zero_lt_succ 3
  have hG : ∀ X ∈ G, 0 < X.arity := by
    intro X hX
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl <;> exact Nat.zero_lt_succ 3
  have hrow (a b : ℝ) : activeRowValue D .protectedPair p q a b = jet [] a b := by
    obtain ⟨schedule, horiginal⟩ := packet.property.1
    simp only [jet, protectedPacketRawJetV5, activeRowRawJet, sourceJet, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, RawTreeTest.value, activeRowValue]
    change _ = (originalTestValue D (sourceFace a b) packet.val.base.original (fun σ => e σ * C σ) -
      originalTestValue D (sourceFace a b) packet.val.base.original e *
      originalTestValue D (sourceFace a b) packet.val.base.original C)
    rw [horiginal]
    rfl
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hzero : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have hd0 (moves : List (Fin 2)) (hlen : moves.length < 4) (a b : ℝ) (ha : a ∈ I) :
      HasDerivWithinAt (fun x => jet moves x b) (jet (moves ++ [0]) a b) I a :=
    (sourceJet_deriv_face_zero jets domain realized F hF moves hlen (b := b) ha).sub
      (sourceJet_deriv_face_zero jets domain realized G hG moves hlen (b := b) ha)
  have hd1 (moves : List (Fin 2)) (hlen : moves.length < 4) (a b : ℝ) (hb : b ∈ I) :
      HasDerivWithinAt (fun y => jet moves a y) (jet (moves ++ [1]) a b) I b :=
    (sourceJet_deriv_face_one jets domain realized F hF moves hlen (a := a) hb).sub
      (sourceJet_deriv_face_one jets domain realized G hG moves hlen (a := a) hb)
  have hx (x y : ℝ) (hx : x ∈ I) :
      derivWithin (fun u => activeRowValue D .protectedPair p q u y) I x = jet [0] x y := by
    rw [show (fun u => activeRowValue D .protectedPair p q u y) = fun u => jet [] u y from
      funext fun u => hrow u y]
    exact (hd0 [] (by decide) x y hx).derivWithin (hI x hx)
  have hy (x y : ℝ) (hy : y ∈ I) :
      derivWithin (activeRowValue D .protectedPair p q x) I y = jet [1] x y := by
    rw [show activeRowValue D .protectedPair p q x = fun u => jet [] x u from funext (hrow x)]
    exact (hd1 [] (by decide) x y hy).derivWithin (hI y hy)
  have pure : EqOn (derivWithin (activePureRow D .protectedPair p q) I)
      (fun x => jet [0] x 0) I := fun x hxmem => hx x 0 hxmem
  have mixed01 : EqOn (activeMixedRow D .protectedPair p q) (fun y => jet [0] 0 y) I :=
    fun y _ => hx 0 y hzero
  have mixed10 : EqOn (fun x => derivWithin (activeRowValue D .protectedPair p q x) I 0)
      (fun x => jet [1] x 0) I := fun x _ => hy x 0 hzero
  refine ⟨mixed01, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr pure (pure hzero)]
    exact (hd0 [0] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)
  · rw [derivWithin_congr mixed01 (mixed01 hzero)]
    exact (hd1 [0] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)
  · rw [derivWithin_congr mixed10 (mixed10 hzero)]
    exact (hd0 [1] (by decide) 0 0 hzero).derivWithin (hI 0 hzero)

theorem protectedPacketRawSecondJets_agreeV5 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    {source source' : SourceChoices D} (realized : RealizedSourceChoices D source)
    (realized' : RealizedSourceChoices D source') {p q : Level}
    (packet packet' : protectedAppendsChoice D p q) :
    ∀ moves : List (Fin 2), moves = [0, 0] ∨ moves = [0, 1] ∨ moves = [1, 0] →
      protectedPacketRawJetV5 source packet.val.base q 0 0 moves =
        protectedPacketRawJetV5 source' packet'.val.base q 0 0 moves := by
  obtain ⟨_, hpure, hmixed, hreverse⟩ := protectedPacketRawSecondDerivativesV5 domain jets realized packet
  obtain ⟨_, hpure', hmixed', hreverse'⟩ :=
    protectedPacketRawSecondDerivativesV5 domain jets realized' packet'
  intro moves hmoves
  rcases hmoves with rfl | rfl | rfl
  exacts [hpure.symm.trans hpure', hmixed.symm.trans hmixed', hreverse.symm.trans hreverse']

theorem activeQuadraticZero_eq_protectedPacketRawJetsV5 {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (jets : CompensatedSourceRepeatedSourceJetStatement)
    (corner : ActiveConnectedQuadraticCornerStatement)
    {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    {p q : Level} (originals : orderedOriginals D p q) (packet : protectedAppendsChoice D p q) :
    activeQuadratic D .protectedPair p q 0 = activeRowPrefactor D .protectedPair *
      (protectedPacketRawJetV5 source packet.val.base q 0 0 [0, 0] / 2 -
        protectedPacketRawJetV5 source packet.val.base q 0 0 [0, 1]) := by
  obtain ⟨_, hpure, hmixed, _⟩ := protectedPacketRawSecondDerivativesV5 domain jets realized packet
  have hcorner := corner D K tag domain .protectedPair p q originals
  dsimp only at hcorner
  rw [← hcorner, hpure, hmixed]

end SKUpper
