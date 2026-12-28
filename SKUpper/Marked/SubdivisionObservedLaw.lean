module
public import SKUpper.Marked.SubdivisionObservedDouble
public import SKUpper.Marked.SubdivisionPromotion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace SKUpper.Subdivision

open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper

private def joinObservedPaths {m : ℕ} {I J : Type}
    (z : (I → Configuration m × (Level → Fin m → ℝ)) ×
      (J → Configuration m × (Level → Fin m → ℝ))) :
    I ⊕ J → Configuration m × (Level → Fin m → ℝ) :=
  Sum.elim z.1 z.2

private theorem measurable_joinObservedPaths {m : ℕ} {I J : Type} :
    Measurable (joinObservedPaths (m := m) (I := I) (J := J)) := by
  apply Measurable.of_eval
  intro i
  cases i with
  | inl i => exact (measurable_pi_apply i).comp measurable_fst
  | inr i => exact (measurable_pi_apply i).comp measurable_snd

private theorem observePaths_fork {m d : ℕ} {I J : Type} (R : CascadeRow m)
    (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level) (hq : Antitone q)
    (T U : FiniteTerminalGenealogy d) (lt : I → SpinAddress T) (lu : J → SpinAddress U)
    (x : Fin m → ℝ) :
    (treeContinuation R g q (.fork T U) x).map (observePaths R q (.fork T U) (Sum.map lt lu) x) =
      (((treeContinuation R g q T x).map (observePaths R q T lt x)).prod
        ((treeContinuation R g q U x).map (observePaths R q U lu x))).map joinObservedPaths := by
  have hprob (V : FiniteTerminalGenealogy d) :
      IsProbabilityMeasure (treeContinuation R g q V x) := by
    rw [← rowRecordKernel_apply_admissible R hR q hq V (g,x)]
    exact (rowRecordKernel_markov_admissible R hR q hq V).isProbabilityMeasure (g,x)
  have := hprob T
  have := hprob U
  have hlt : Measurable (observePaths R q T lt x) :=
    (measurable_observePaths R q T lt).comp (measurable_const.prodMk measurable_id)
  have hlu : Measurable (observePaths R q U lu x) :=
    (measurable_observePaths R q U lu).comp (measurable_const.prodMk measurable_id)
  rw [treeContinuation, Measure.map_prod_map _ _ hlt hlu,
    Measure.map_map measurable_joinObservedPaths (hlt.prodMap hlu)]
  congr 1
  funext z i
  cases i <;> rfl

private def observedTaggedLaw {m d : ℕ} {I : Type} (R : CascadeRow m) (g : Couplings m)
    (q : ℕ → Level) (x : Fin m → ℝ)
    (tag : Σ U : FiniteTerminalGenealogy d, I ≃ SpinAddress U) :
    Measure (I → Configuration m × (Level → Fin m → ℝ)) :=
  (treeContinuation R g q tag.1 x).map (observePaths R q tag.1 tag.2 x)

private theorem splitTag_advance_inside {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin (d + 1))
    (h : n.val < d) :
    (⟨splitTree (.advance T) n, spinEquiv (.advance T) n⟩ :
        Σ U : FiniteTerminalGenealogy (d + 2), SpinAddress T ≃ SpinAddress U) =
      ⟨.advance (splitTree T ⟨n.val,h⟩), spinEquiv T ⟨n.val,h⟩⟩ := by
  refine Sigma.ext ?_ ?_
  · simp only [splitTree, dite_eq_left h]
  · simp [spinEquiv, h, Eq.mpr]
    exact eqRec_heq_self _ _

private theorem splitTag_advance_last {d : ℕ} (T : FiniteTerminalGenealogy d) (n : Fin (d + 1))
    (h : ¬ n.val < d) :
    (⟨splitTree (.advance T) n, spinEquiv (.advance T) n⟩ :
        Σ U : FiniteTerminalGenealogy (d + 2), SpinAddress T ≃ SpinAddress U) =
      ⟨.advance (.advance T), Equiv.refl _⟩ := by
  refine Sigma.ext ?_ ?_
  · simp only [splitTree, dite_eq_right h]
  · simp [spinEquiv, h, Eq.mpr]
    exact eqRec_heq_self _ _

set_option maxHeartbeats 500000 in

theorem splitTree_observePaths {m d : ℕ} (glue : RowPathCompositionStatement)
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m)
    (q : ℕ → Level) (hq : Antitone q) (cut : Level) (T : FiniteTerminalGenealogy d)
    (n : Fin d) (hlo : q (n.val + 1) ≤ cut) (hhi : cut ≤ q n.val) (x : Fin m → ℝ) :
    (treeContinuation R g (splitSchedule q n.val cut) (splitTree T n) x).map
      (observePaths R (splitSchedule q n.val cut) (splitTree T n) (spinEquiv T n) x) =
        (treeContinuation R g q T x).map (observePaths R q T id x) := by
  induction T generalizing x with
  | leaf => exact n.elim0
  | @fork d T U ihT ihU =>
    let p := splitSchedule q n.val cut
    have hp : Antitone p := splitSchedule_antitone hq hlo hhi
    have hId : Sum.map (id : SpinAddress T → SpinAddress T)
        (id : SpinAddress U → SpinAddress U) = id := by
      funext i
      cases i <;> rfl
    change (treeContinuation R g p (.fork (splitTree T n) (splitTree U n)) x).map
      (observePaths R p (.fork (splitTree T n) (splitTree U n))
        (Sum.map (spinEquiv T n) (spinEquiv U n)) x) =
      (treeContinuation R g q (.fork T U) x).map (observePaths R q (.fork T U) id x)
    rw [← hId, observePaths_fork R hR g p hp, observePaths_fork R hR g q hq,
      ihT n hlo hhi x, ihU n hlo hhi x]
  | @advance d T ih =>
    let p := splitSchedule q n.val cut
    have hp : Antitone p := splitSchedule_antitone hq hlo hhi
    have hn : n.val < d + 1 := n.isLt
    have htop : p (d + 2) = q (d + 1) := splitSchedule_high q cut hn
    by_cases h : n.val < d
    · let n' : Fin d := ⟨n.val,h⟩
      have hbot : p (d + 1) = q d := splitSchedule_high q cut h
      have hh := observePaths_advance_congr R hR g q p hq hp T (splitTree T n')
        id (spinEquiv T n') htop hbot (fun y => (ih n' hlo hhi y).symm) x
      change observedTaggedLaw R g p x ⟨splitTree (.advance T) n, spinEquiv (.advance T) n⟩ = _
      rw [splitTag_advance_inside T n h]
      exact hh.symm
    · have hlast : n.val = d := by omega
      have hbelow (j : ℕ) (hj : j ≤ d) : p j = q j :=
        splitSchedule_low q cut (by omega)
      have hh := observePaths_doubleAdvance glue R hR g q p hq hp T id x hbelow htop
      change observedTaggedLaw R g p x ⟨splitTree (.advance T) n, spinEquiv (.advance T) n⟩ = _
      rw [splitTag_advance_last T n h]
      exact hh

set_option maxHeartbeats 550000 in

theorem nativeSplitObservations : NativeSplitObservationsStatement := by
  intro glue m k R hR G n q hlo hhi s path mark
  let J := original G n q hlo.le hhi
  let Old := observePaths R G.level G.tree id 0
  let New := observePaths R J.level J.tree (spinEquiv G.tree n) 0
  let face (z : Couplings m × (SpinAddress G.tree → Configuration m × (Level → Fin m → ℝ))) :
      ObservedTreeSample m k s :=
    (z.1, (fun i => (z.2 (G.labels i)).1),
      fun j => (z.2 (G.labels (path j))).2 (mark j))
  have heval (i : SpinAddress G.tree) :
      Measurable (fun z : Couplings m × (SpinAddress G.tree → Configuration m × (Level → Fin m → ℝ)) =>
        z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hface : Measurable face := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun j => ?_))
    · exact (heval (G.labels i)).fst
    · exact (measurable_pi_apply (mark j)).comp (heval (G.labels (path j))).snd
  have hOld : Measurable Old :=
    (measurable_observePaths R G.level G.tree id).comp (measurable_const.prodMk measurable_id)
  have hNew : Measurable New :=
    (measurable_observePaths R J.level J.tree (spinEquiv G.tree n)).comp
      (measurable_const.prodMk measurable_id)
  let readOld := fun z : Couplings m × Records (VectorBrownianSample m) (Configuration m) G.tree =>
    face (z.1, Old z.2)
  let readNew := fun z : Couplings m × Records (VectorBrownianSample m) (Configuration m) J.tree =>
    face (z.1, New z.2)
  have hReadOld : Measurable readOld :=
    hface.comp (measurable_fst.prodMk (hOld.comp measurable_snd))
  have hReadNew : Measurable readNew :=
    hface.comp (measurable_fst.prodMk (hNew.comp measurable_snd))
  have hchild (g : Couplings m) :
      (treeContinuation R g J.level J.tree 0).map New =
        (treeContinuation R g G.level G.tree 0).map Old :=
    splitTree_observePaths glue R hR g G.level G.schedule.1 q G.tree n hlo.le hhi 0
  have : IsProbabilityMeasure (rowRoot R) :=
    rowRoot_probability R (Marked.rowRoot_integrable_of_admissible R hR).1.1
  have := rowRecordKernel_markov_admissible R hR J.level J.schedule.1 J.tree
  have := rowRecordKernel_markov_admissible R hR G.level G.schedule.1 G.tree
  have : IsMarkovKernel (rowRootRecordKernel R J.level (rowScheduleKernel R J.level) J.tree) := by
    unfold rowRootRecordKernel
    infer_instance
  have : IsMarkovKernel (rowRootRecordKernel R G.level (rowScheduleKernel R G.level) G.tree) := by
    unfold rowRootRecordKernel
    infer_instance
  change (rawLaw R J.level J.tree).map readNew = (rawLaw R G.level G.tree).map readOld
  rw [rawLaw_eq_compProd R J.level (rowScheduleKernel R J.level)
      (rowScheduleKernel_markov_admissible R hR J.level J.schedule.1)
      (rowScheduleKernel_apply_admissible R hR J.level) J.tree,
    rawLaw_eq_compProd R G.level (rowScheduleKernel R G.level)
      (rowScheduleKernel_markov_admissible R hR G.level G.schedule.1)
      (rowScheduleKernel_apply_admissible R hR G.level) G.tree]
  ext S hS
  rw [Measure.map_apply hReadNew hS, Measure.map_apply hReadOld hS,
    Measure.compProd_apply (hReadNew hS), Measure.compProd_apply (hReadOld hS)]
  apply lintegral_congr
  intro g
  have hreadg : Measurable (fun y => face (g,y)) := hface.comp measurable_prodMk_left
  let event := (fun y => face (g,y)) ⁻¹' S
  have hevent : MeasurableSet event := hreadg hS
  change (rowRecordKernel R J.level (rowScheduleKernel R J.level) J.tree (g,0)) (New ⁻¹' event) =
    (rowRecordKernel R G.level (rowScheduleKernel R G.level) G.tree (g,0)) (Old ⁻¹' event)
  rw [rowRecordKernel_apply_admissible R hR J.level J.schedule.1,
    rowRecordKernel_apply_admissible R hR G.level G.schedule.1,
    ← Measure.map_apply hNew hevent, ← Measure.map_apply hOld hevent, hchild g]

end SKUpper.Subdivision
