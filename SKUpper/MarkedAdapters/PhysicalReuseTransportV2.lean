module
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.Statements.III.MatchLabelledAncestorLevels
public import SKUpper.Marked.GenealogyObservations

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper

private abbrev NativeRecord (m : ℕ) {k : ℕ} (G : OriginalTree k) :=
  Couplings m × FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) G.tree

private def spinRead (m : ℕ) {k : ℕ} (G : OriginalTree k) (y : NativeRecord m G) :
    Fin k → Configuration m := fun i => spinAt (G.labels i) y.2

private theorem measurable_spinRead (m : ℕ) {k : ℕ} (G : OriginalTree k) :
    Measurable (spinRead m G) :=
  Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd

private def nativeSpinLaw {m k : ℕ} (R : CascadeRow m) (G : OriginalTree k) :
    Measure (Fin k → Configuration m) :=
  (rawLaw R G.level G.tree).map (spinRead m G)

private def reuseSpinTest (D : Trial) {H : HistoryTree 4} (q : Level) (X : ConnectedSummand H)
    (σ : Fin X.arity → Configuration D.N) : ℝ :=
  protectedValue q X σ * physicalRawPair D X.history.original X.first σ *
    physicalRawPair D X.history.original X.second σ

private theorem rawReuseMoment_eq_nativeSpinIntegral (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    rawReuseMoment D q A u v = ∫ σ, reuseSpinTest D q (A.summand u v) σ
      ∂nativeSpinLaw (physicalRow D) (A.summand u v).history.original := by
  let X := A.summand u v
  let G := X.history.original
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let stamp : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 2, X.original 3)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let read : NativeRecord D.N G → ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, spinRead D.N G y, fun j => fieldAlong R G.level G.tree (G.labels (path j)) 0 y.2 (stamp j))
  have hread : Measurable read := by
    refine measurable_fst.prodMk ((measurable_spinRead _ _).prodMk (Measurable.of_eval fun j => ?_))
    exact (measurable_fieldAlong R G.level G.tree (G.labels (path j)) (stamp j)).comp
      (measurable_const.prodMk measurable_snd)
  let test := reuseSpinTest D q X
  have htest : Measurable test := measurable_of_finite test
  have hpaint : Measurable (fun z : ObservedTreeSample D.N X.arity 3 => test z.2.1) :=
    htest.comp (measurable_fst.comp measurable_snd)
  change (∫ z : ObservedTreeSample D.N X.arity 3, test z.2.1
      ∂(rawLaw R G.level G.tree).map read) =
    ∫ σ, test σ ∂(rawLaw R G.level G.tree).map (spinRead D.N G)
  exact (integral_map hread.aemeasurable hpaint.aestronglyMeasurable).trans
    (integral_map (measurable_spinRead _ _).aemeasurable htest.aestronglyMeasurable).symm

theorem retimeExterior_monotone (p q : Level) : Monotone (retimeExterior p q) := by
  intro a b hab
  by_cases ha : a ∈ Icc q p <;> by_cases hb : b ∈ Icc q p
  · simp only [retimeExterior, ite_eq_left ha, ite_eq_left hb, le_rfl]
  · simpa only [retimeExterior, ite_eq_left ha, ite_eq_right hb] using ha.1.trans hab
  · simp only [retimeExterior, ite_eq_right ha, ite_eq_left hb]
    exact le_of_not_ge fun h => ha ⟨h,hab.trans hb.2⟩
  · simpa only [retimeExterior, ite_eq_right ha, ite_eq_right hb] using hab

def retimedOriginalV2 {k : ℕ} (p q : Level) (hp : p < 1) (G : OriginalTree k) : OriginalTree k :=
  { G with
    level := retimeExterior p q ∘ G.level
    schedule := ⟨(retimeExterior_monotone p q).comp_antitone G.schedule.1, by
      simp only [Function.comp_apply,G.schedule.2.1,retimeExterior]
      exact ite_eq_right (fun h => hp.not_ge h.2), by
      simp only [Function.comp_apply,G.schedule.2.2,retimeExterior]
      split
      next h => exact le_antisymm h.1 q.property.1
      next => rfl⟩ }

private def collapsedSpinTest (D : Trial) {H : HistoryTree 4} (p q : Level) (X : ConnectedSummand H)
    (σ : Fin X.arity → Configuration D.N) : ℝ :=
  let G := X.history.original
  let centered := fun ab : Fin X.arity × Fin X.arity =>
    overlap D.N (σ ab.1) (σ ab.2) - expectedSelfOverlap D (retimeExterior p q (pairMeet G ab))
  protectedValue q X σ * centered X.first * centered X.second

private theorem collapsedReuseMoment_eq_nativeSpinIntegral (D : Trial) (p q : Level) (hp : p < 1)
    (A : ConnectedAppends D 4) (u : A.FirstChoice) (v : A.SecondChoice u) :
    collapsedReuseMoment D p q A u v = ∫ σ, collapsedSpinTest D p q (A.summand u v) σ
      ∂nativeSpinLaw (physicalRow D) (retimedOriginalV2 p q hp (A.summand u v).history.original) := by
  let test := collapsedSpinTest D p q (A.summand u v)
  have hm : Measurable test := measurable_of_finite test
  unfold nativeSpinLaw
  rw [integral_map (measurable_spinRead _ _).aemeasurable hm.aestronglyMeasurable]
  rfl

theorem collapsedReuseMoment_eq_tiedMoment_of_meetsV2
    (meetLaw : MatchLabelledAncestorLevelsStatement) (D : Trial) (row : AdmissibleRow (physicalRow D))
    {p q : Level} (hp : p < 1) (A B : ConnectedAppends D 4)
    (u : A.FirstChoice) (v : A.SecondChoice u) (u' : B.FirstChoice) (v' : B.SecondChoice u')
    (coupled : let X := A.summand u v; let Y := B.summand u' v';
      ∃ e : Fin X.arity ≃ Fin Y.arity,
        (∀ i, e (X.original i) = Y.original i) ∧
        (e X.first.1,e X.first.2) = Y.first ∧ (e X.second.1,e X.second.2) = Y.second ∧
        ∀ i j, retimeExterior p q (pairMeet X.history.original (i,j)) =
          pairMeet Y.history.original (e i,e j)) :
    collapsedReuseMoment D p q A u v = rawReuseMoment D q B u' v' := by
  let X := A.summand u v
  let Y := B.summand u' v'
  obtain ⟨e, hOld, hFirst, hSecond, hMeet⟩ := coupled
  let G := retimedOriginalV2 p q hp X.history.original
  let J : OriginalTree X.arity := { Y.history.original with labels := e.trans Y.history.original.labels }
  have hk : 0 < X.arity := Nat.zero_lt_of_lt (X.original 0).isLt
  have hlaw : nativeSpinLaw (physicalRow D) G = nativeSpinLaw (physicalRow D) J :=
    meetLaw D.N X.arity (physicalRow D) row hk G J hMeet
  change ∀ i, e (X.original i) = Y.original i at hOld
  change (e X.first.1,e X.first.2) = Y.first at hFirst
  change (e X.second.1,e X.second.2) = Y.second at hSecond
  change ∀ i j, retimeExterior p q (pairMeet X.history.original (i,j)) =
    pairMeet Y.history.original (e i,e j) at hMeet
  have h₁ : e X.first.1 = Y.first.1 := congrArg Prod.fst hFirst
  have h₂ : e X.first.2 = Y.first.2 := congrArg Prod.snd hFirst
  have h₃ : e X.second.1 = Y.second.1 := congrArg Prod.fst hSecond
  have h₄ : e X.second.2 = Y.second.2 := congrArg Prod.snd hSecond
  let test := fun σ : Fin X.arity → Configuration D.N => reuseSpinTest D q Y (σ ∘ e.symm)
  have htest : test = collapsedSpinTest D p q X := by
    funext σ
    have hF := hMeet X.first.1 X.first.2
    have hS := hMeet X.second.1 X.second.2
    rw [hFirst] at hF
    rw [hSecond] at hS
    change retimeExterior p q (pairMeet X.history.original X.first) =
      pairMeet Y.history.original Y.first at hF
    change retimeExterior p q (pairMeet X.history.original X.second) =
      pairMeet Y.history.original Y.second at hS
    simp only [test,reuseSpinTest,collapsedSpinTest,protectedValue,physicalRawPair,Function.comp_apply,
      ← hOld, ← h₁, ← h₂, ← h₃, ← h₄, Equiv.symm_apply_apply]
    rw [hF,hS]
  have hm : Measurable test := measurable_of_finite test
  have hm' : Measurable (reuseSpinTest D q Y) := measurable_of_finite _
  rw [collapsedReuseMoment_eq_nativeSpinIntegral D p q hp, rawReuseMoment_eq_nativeSpinIntegral]
  change (∫ σ, collapsedSpinTest D p q X σ ∂nativeSpinLaw (physicalRow D) G) = _
  rw [← htest, hlaw]
  unfold nativeSpinLaw
  rw [integral_map (measurable_spinRead _ J).aemeasurable hm.aestronglyMeasurable,
    integral_map (measurable_spinRead _ Y.history.original).aemeasurable hm'.aestronglyMeasurable]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  have hread : spinRead D.N J y ∘ e.symm = spinRead D.N Y.history.original y := by
    funext i
    change spinAt (Y.history.original.labels (e (e.symm i))) y.2 = _
    rw [Equiv.apply_symm_apply]
    rfl
  exact congrArg (reuseSpinTest D q Y) hread

end SKUpper.Marked
