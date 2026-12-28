module
public import ShortMixedDoublePrice
public import ShortMixedScalarSpine
public import KSitesLinearPhysical
public import KSitesScalarMask
public import KSitesSpineProjection

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule Thermal SKSharp.Scalar

set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false

variable {X O : Type} [Fintype O] {n : ℕ}

omit [Fintype O] in
theorem run_fork_ordered_after_congr (w : CompactWeights) (p : ClockLevel) (P : CompactForest X)
    (hP : CompactTree.forestAfter p P) (hO : (.fork p P : CompactTree X).orderedForks)
    (l : List X) {F G : CompactTree X → ℝ}
    (he : ∀ U : CompactForest X, CompactTree.forestAfter p U → (.fork p U : CompactTree X).orderedForks →
      CompactTree.forestLabels U=(↑l : Multiset X)+CompactTree.forestLabels P → F (.fork p U)=G (.fork p U)) :
    (.fork p P : CompactTree X).run w p l F=(.fork p P : CompactTree X).run w p l G := by
  let H (U : CompactTree X) := if U.orderedForks then F U else G U
  trans (.fork p P : CompactTree X).run w p l H
  · apply run_congr (keep := fun _ => False) w (fun _ _ => id) p _ hO
    intro U hu _ _
    exact (ite_eq_left hu).symm
  · apply CompactTree.run_fork_after_congr w l p P hP
    intro U hU hL
    unfold H
    by_cases hOrd : (.fork p U : CompactTree X).orderedForks
    · exact (ite_eq_left hOrd).trans (he U hU hOrd hL)
    · rw [ite_eq_right hOrd]

theorem twiceScalarRun_eq_curvature (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (p : Level) (hp₀ : 0<p) (hp₁ : p<1) (hν : freeMeasure D {p}=0)
    (hμp : (imageProfile D : Measure Paper.Overlap) {varianceMap D p}=0)
    (hCDF : ∀ u∈Ioo ((varianceMap D p : Level):ℝ) 1, ContinuousAt (parisiCDF (imageProfile D)) u)
    (S : Spine (Name O)) (hS : S.excludesClock p) (a b : O) (hab : a≠b) (i j : ℕ) (hij : i≠j)
    (ho : (S.plug (scalarPairTree (.inl a) (.inl b) p)).orderedForks)
    (hOld : (S.plug (scalarPairTree (.inl a) (.inl b) p)).labels=(active (O := O) ∅).val) :
    twiceScalarRun D (ofTrial D hn hρ clock) p (S.plug (scalarPairTree (.inl a) (.inl b) p)) (pair a b) i j =
      (4/(scalarSpeed D)^2)*curvature (scalarSpeed D) (imageProfile D) (varianceMap D p) := by
  obtain ⟨_,hφ,h₀,h₁⟩ := trialVarianceClock_properties D clock
  let φ := varianceMap D
  let q := φ p
  let μ := imageProfile D
  let d := scalarSpeed D
  let β := Real.sqrt d
  let Q := ofTrial D hn hρ clock
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let u : Name O := .inl a
  let v : Name O := .inl b
  let T := scalarPairTree u v p
  let P : CompactForest (Name O) := .cons (.twig u) (.cons (.twig v) .nil)
  let l := marks (O := O) i++marks j
  let g : List (ClockGate (Name O)) := [pairClockGate i true,pairClockGate j true]
  let C (U : CompactTree (Name O)) := scalarThreeConnected β μ
    (keepPair u v) (keepPair (mark i false) (mark i true)) (keepPair (mark j false) (mark j true)) U
  have hT : T=.fork p P := rfl
  have hOrd : T.orderedForks := S.strict_plug_split T ho
  have hP : CompactTree.forestAfter p P := ⟨trivial,trivial,trivial⟩
  have hx (k : ℕ) (e : Bool) : mark k e∉(S.plug T).labels := by
    rw [hOld]
    exact fun h => Finset.notMem_empty k ((active_mark ∅ k e).mp h)
  have hs : D.s∈Ioc (0:ℝ) 1 := ⟨D.floorRange.1,D.floorRange.2.trans (by norm_num)⟩
  have hd₀ : 0<d := by
    change 0<scalarSpeed D
    rw [← ofTrial_scalarRate D hn hN hρ clock]
    exact Q.scalarRate_pos
  have hβ : 0<β := Real.sqrt_pos.2 hd₀
  have hd : β^2=d := Real.sq_sqrt hd₀.le
  let F (U : CompactTree (Name O)) := scalarFactor Q D.profile.val (pair a b) {i,j} U
  have hLoc :
      twiceScalarRun D Q p (S.plug T) (pair a b) i j =
        T.run w p l (fun U => clockGateProduct (hardClockGate p) g U*F (S.plug U)) :=
    doubleRetained_run_local w p hp₁ hν S hS P ho hOrd hP i j hij (hx i) (hx j) F
  have hC (U : CompactForest (Name O)) (_ : CompactTree.forestAfter p U)
      (hU : (.fork p U : CompactTree (Name O)).orderedForks)
      (hL : CompactTree.forestLabels U=(↑l : Multiset (Name O))+CompactTree.forestLabels P) :
      F (S.plug (.fork p U))=C ((.fork p U : CompactTree (Name O)).retimeClocks φ) := by
    let B : CompactTree (Name O) := .fork p U
    have htB : (S.plug B).orderedForks := S.strict_plug_replace T B 0 ho hU (by
      intro r R hr
      change (CompactTree.fork p U : CompactTree (Name O))=.fork r R at hr
      exact ((CompactTree.fork.inj hr).1) ▸ S.cut_lt_of_strict_plug_fork 0 p P ho (fun _ => hp₀))
    have hTags : (↑l : Multiset (Name O))+(active ∅).val=(active ({i,j}:Labels)).val := by
      have h := Multiset.coe_eq_coe.mpr (tags_pair_perm (O := O) i j hij)
      change (↑(tags (marks (O := O)) ({i,j}:Labels)) : Multiset (Name O))=↑l at h
      rw [← h,tags_labels]
    have hNames : (S.plug B).labels = (active ({i,j}:Labels)).val := by
      change (S.plug (.fork p U)).labels=_
      rw [Spine.plug_labels,CompactTree.labels,hL,add_left_comm,
        ← show T.labels=CompactTree.forestLabels P from rfl,← Spine.plug_labels,hOld,hTags]
    have hKeep (z : Name O) (hz : z∈S.labels) :
        keepPair u v z=false ∧ keepPair (mark i false) (mark i true) z=false ∧ keepPair (mark j false) (mark j true) z=false := by
      have hm : z∉T.labels := by
        have hN : (S.plug T).labels.Nodup := hOld.symm ▸ (active (O := O) ∅).nodup
        rw [Spine.plug_labels] at hN
        exact (Multiset.disjoint_left.mp (Multiset.nodup_add.mp hN).2.2) hz
      have hu : z≠u := fun h => hm (h.symm ▸ (by simp [T,scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels] : u∈T.labels))
      have hv : z≠v := fun h => hm (h.symm ▸ (by simp [T,scalarPairTree,CompactTree.twig,CompactTree.labels,CompactTree.forestLabels] : v∈T.labels))
      have hN (k : ℕ) (e : Bool) : z≠mark k e := by
        intro he
        apply hx k e
        rw [← he,Spine.plug_labels]
        exact Multiset.mem_add.mpr (Or.inl hz)
      simp [keepPair,hu,hv,hN]
    have hOrd' : ((S.retimeClocks φ).plug (B.retimeClocks φ)).orderedForks := by
      rw [← Spine.retime_plug]
      exact (S.plug B).ordered_retime hφ htB
    unfold F
    rw [scalarFactor_two_selected Q D.profile.val a b hab i j hij (S.plug B)
      (forward 0 (S.plug B) (Deletion.from_strict htB)) hNames,ofTrial_scalarRate D hn hN hρ clock,
      ofTrial_levelClock D hn hρ clock]
    change C ((S.plug B).retimeClocks φ)=C (B.retimeClocks φ)
    rw [Spine.retime_plug]
    exact scalarThreeConnected_plug_omit β hβ.ne' μ _ _ _ (S.retimeClocks φ)
      (fun z hz => hKeep z (by rwa [spineRetime_labels φ S] at hz)) (B.retimeClocks φ) hOrd'
  let J (U : CompactTree (Name O)) := clockGateProduct (hardClockGate p) g U*C (U.retimeClocks φ)
  have E : T.run w p l (fun U => clockGateProduct (hardClockGate p) g U*F (S.plug U))=T.run w p l J := by
    apply run_fork_ordered_after_congr w p P hP hOrd
    intro U hU hOrd' hL
    dsimp only [J]
    rw [hC U hU hOrd' hL]
  have hi (e : Bool) : mark i e∉T.labels := fun h => hx i e (S.mem_plug T h)
  have hj (e : Bool) : mark j e∉T.labels := fun h => hx j e (S.mem_plug T h)
  have hEnt : T.run w p l J=T.run w 0 l J :=
    (doubleRetained_run_local w p hp₁ hν (.hole : Spine (Name O)) trivial P hOrd hOrd hP i j hij hi hj
      (fun U => C (U.retimeClocks φ))).symm
  let J' (U : CompactTree (Name O)) := clockGateProduct (hardClockGate q) g U*C U
  have hJ : J=fun U => J' (U.retimeClocks φ) := by
    funext U
    change clockGateProduct (hardClockGate p) g U*C (U.retimeClocks φ) =
      clockGateProduct (hardClockGate (φ p)) g (U.retimeClocks φ)*C (U.retimeClocks φ)
    rw [clockGateProduct_retime φ hφ h₁]
  have hB : Before 0 T := by
    intro r R hr
    rw [hT] at hr
    exact ((CompactTree.fork.inj hr).1) ▸ hp₀
  rw [hLoc,E,hEnt,hJ,trial_signed_run_retime D clock mass 0 l T hOrd hB,h₀]
  have hNd : DoubleRetainedFresh u v (mark i false) (mark i true) (mark j false) (mark j true) := {
    xy := mark_distinct i
    xo := by simp [u,mark]
    xp := by simp [v,mark]
    yo := by simp [u,mark]
    yp := by simp [v,mark]
    zt := mark_distinct j
    second z hz := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · simp [u,mark]
      · simp [v,mark]
      · simp [mark,hij.symm]
      · simp [mark,hij.symm] }
  have hν' (r : ClockLevel) : parisiFreeMeasure μ D.s {r}=0 := by
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 r
  have hq₀ : 0<q := h₀ ▸ hφ hp₀
  have hq₁ : q<1 := h₁ ▸ hφ hp₁
  change (scalarPairTree u v q).run (nativeScalarWeights μ D.s) 0
    [mark i false,mark i true,mark j false,mark j true] (fun U =>
      clockGateProduct (hardClockGate q) [(mark i false,mark i true,true),(mark j false,mark j true,true)] U*C U)=_
  unfold C
  rw [← retainedDoubleRun_eq_gated _ 0 q u v _ _ _ _ hNd,
    retainedDoubleRun_cumulant_curvature β hβ μ D.s hs mass.2.1 hν' q hq₀ hq₁ hμp hCDF u v _ _ _ _
      (Sum.inl_injective.ne hab) hNd,hd]

end
end SKSharp.Heat.Sites
