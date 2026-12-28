module
public import SX.EarlyLong.Statements.MixedCharts

@[expose] public section

open scoped Classical
open SKSharp.EL SKSharp.Heat.MarkedNames SKSharp.Heat.Spine

namespace SKSharp.EarlyLong.Proofs

private theorem four_labels_eq (r : MixRoute) (f : Four) (hf : f.Names r) :
    f.labels = r.selected := by
  rcases hf with ⟨⟨bj, haj, hbj⟩, ⟨bi, hxi, hyi⟩⟩
  cases bj <;> cases bi <;>
    ext z <;>
      simp_all [Four.labels, MixRoute.selected, SKSharp.Heat.MarkedNames.mark] <;> tauto

private theorem four_list_nodup (f : Four) (hfd : FourDistinct f.a f.b f.x f.y) :
    (f.x ::ₘ f.y ::ₘ f.a ::ₘ f.b ::ₘ 0).Nodup := by
  rcases hfd with ⟨hab, hax, hay, hbx, hby, hxy⟩
  simp [hab, hax.symm, hay.symm, hbx.symm, hby.symm, hxy]

public theorem MixedSelect : SKSharp.EL.MixedSelectStatement := by
  intro r T hValid hSym
  have hNodup : T.labels.Nodup := by
    rw [hSym.labels]
    exact r.selected.nodup
  have hFresh :
      ¬r.path.tree.shareLeaf (mark r.i false) (mark r.i true) ∧
        r.path.tree.sharedLevel (mark r.i false) (mark r.i true) = r.birth := r.fresh
  have hCurrent :
      ¬r.path.tree.shareLeaf (mark r.j false) (mark r.j true) ∧
        r.path.tree.sharedLevel (mark r.j false) (mark r.j true) = r.pivot := r.current
  let f : Four := {
    a := mark r.j false
    b := mark r.j true
    x := mark r.i false
    y := mark r.i true
    distinct := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [SKSharp.Heat.MarkedNames.mark]
      · simp [SKSharp.Heat.MarkedNames.mark, r.diff.symm]
      · simp [SKSharp.Heat.MarkedNames.mark, r.diff.symm]
      · simp [SKSharp.Heat.MarkedNames.mark, r.diff.symm]
      · simp [SKSharp.Heat.MarkedNames.mark, r.diff.symm]
      · simp [SKSharp.Heat.MarkedNames.mark]
  }
  have hNames : f.Names r := by
    refine ⟨⟨false, rfl, rfl⟩, ⟨false, rfl, rfl⟩⟩
  have hLabels : f.labels = r.selected := four_labels_eq r f hNames
  have hxM : f.x ∈ r.selected := by
    rw [← hLabels]
    simp [Four.labels]
  have hyM : f.y ∈ r.selected := by
    rw [← hLabels]
    simp [Four.labels]
  have haM : f.a ∈ r.selected := by
    rw [← hLabels]
    simp [Four.labels]
  have hbM : f.b ∈ r.selected := by
    rw [← hLabels]
    simp [Four.labels]
  have hXY := hSym.pairs f.x hxM f.y hyM
  have hAB := hSym.pairs f.a haM f.b hbM
  have hXYshare : ¬T.shareLeaf f.x f.y := by
    intro h
    exact hFresh.1 (hXY.1.mpr h)
  have hXYlevel : T.sharedLevel f.x f.y = r.birth := hXY.2.symm.trans hFresh.2
  have hABshare : ¬T.shareLeaf f.a f.b := by
    intro h
    exact hCurrent.1 (hAB.1.mpr h)
  have hABlevel : T.sharedLevel f.a f.b = r.pivot := hAB.2.symm.trans hCurrent.2
  have hSplit : T.sharedLevel f.a f.b ≠ T.sharedLevel f.x f.y := by
    intro he
    apply r.different
    calc
      r.birth = T.sharedLevel f.x f.y := hXYlevel.symm
      _ = T.sharedLevel f.a f.b := he.symm
      _ = r.pivot := hABlevel
  have hListNodup := four_list_nodup f f.distinct
  have hSet : (f.x ::ₘ f.y ::ₘ f.a ::ₘ f.b ::ₘ 0).toFinset = r.selected := by
    rw [← hLabels]
    ext z
    simp [Four.labels]
  have hList : T.labels = f.x ::ₘ f.y ::ₘ f.a ::ₘ f.b ::ₘ 0 := by
    calc
      T.labels = r.selected.val := hSym.labels
      _ = (f.x ::ₘ f.y ::ₘ f.a ::ₘ f.b ::ₘ 0).toFinset.val := congrArg Finset.val hSet.symm
      _ = (f.x ::ₘ f.y ::ₘ f.a ::ₘ f.b ::ₘ 0).dedup := Multiset.toFinset_val _
      _ = f.x ::ₘ f.y ::ₘ f.a ::ₘ f.b ::ₘ 0 := Multiset.dedup_eq_self.mpr hListNodup
  have hCompanion := SKSharp.Heat.CompactTree.pureCompanion_of_four T hSym.reduced hNodup
    f.x f.y f.a f.b hList hXYshare hSplit
  have hChosenLabels (g : Four) (hg : g.Names r) : T.labels = g.labels.val := by
    exact hSym.labels.trans (congrArg Finset.val (four_labels_eq r g hg).symm)
  refine ⟨hSym.reduced, hNodup, ?_, ?_⟩
  · cases hCompanion with
    | inl hc =>
      rw [hXYlevel] at hc
      exact ⟨f, hNames, hChosenLabels f hNames, hc, hABshare, hABlevel⟩
    | inr hc =>
      rw [hXYlevel] at hc
      let g : Four := {
        a := f.a
        b := f.b
        x := f.y
        y := f.x
        distinct := f.distinct.swapCharged
      }
      have hg : g.Names r := by
        exact ⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩
      exact ⟨g, hg, hChosenLabels g hg, hc, hABshare, hABlevel⟩
  · intro σ p hcell
    refine ⟨?_, ?_⟩
    · rcases hcell with ⟨_, hStrict⟩
      change _ ∧ (r.path.tree.retimeClocks (r.assign σ p)).orderedForks at hStrict
      have hRetimedTrim :
          (r.path.tree.retimeClocks (r.assign σ p)).trimKeep (fun z => z ∈ r.selected) =
            some (T.retimeClocks (r.assign σ p)) := by
        rw [SKSharp.Heat.CompactTree.retime_trim, hSym.trim]
        rfl
      have hFacts := SKSharp.Heat.CompactTree.trimKeep_facts (fun z => z ∈ r.selected) 0
        (r.path.tree.retimeClocks (r.assign σ p)) hStrict.2
        (T.retimeClocks (r.assign σ p)) hRetimedTrim
      exact hFacts.ordered
    · intro g hg
      have hGLabels : g.labels = r.selected := four_labels_eq r g hg
      have hTrimG : r.path.tree.trimKeep (fun z => z ∈ g.labels) = some T := by
        rw [SKSharp.Heat.CompactTree.trimKeep_congr_on_labels (fun z => z ∈ g.labels)
          (fun z => z ∈ r.selected) r.path.tree (by intro z hz; simp [hGLabels]), hSym.trim]
      have hRetimedTrim :
          (r.path.tree.retimeClocks (r.assign σ p)).trimKeep (fun z => z ∈ g.labels) =
            some (T.retimeClocks (r.assign σ p)) := by
        rw [SKSharp.Heat.CompactTree.retime_trim, hTrimG]
        rfl
      exact hRetimedTrim

end SKSharp.EarlyLong.Proofs
