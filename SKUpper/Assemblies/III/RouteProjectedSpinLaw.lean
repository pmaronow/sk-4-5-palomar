module
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.MarkedAdapters.FixedObservedPruningV3
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalState
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper FourPapersCommon
open scoped Classical

set_option maxHeartbeats 700000

namespace SKUpper.Route

open private recordObservation measurable_recordObservation from SKUpper.W.K_III_1_9_12556cecc4cc.Main

def selectedTerminalLaw {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (labels : Fin l → Fin k) : Measure (Fin l → Configuration m) :=
  (rawLaw R G.level G.tree).map
    (fun z i => spinAt (E := VectorBrownianSample m) (G.labels (labels i)) z.2)

private theorem measurable_terminalRead {m k l : ℕ} (G : OriginalTree k) (labels : Fin l → Fin k) :
    Measurable (fun (z : Marked.RawSample m G.tree) i => spinAt (G.labels (labels i)) z.2) :=
  Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels (labels i))).comp measurable_snd

private theorem selectedTerminalLaw_comp {m k l n : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (select : Fin l → Fin k) (rename : Fin n → Fin l) :
    (selectedTerminalLaw R G select).map (fun σ => σ ∘ rename) = selectedTerminalLaw R G (select ∘ rename) := by
  unfold selectedTerminalLaw
  have hrename : Measurable (fun (σ : Fin l → Configuration m) => σ ∘ rename) :=
    Measurable.of_eval fun i => measurable_pi_apply (rename i)
  exact Measure.map_map hrename (measurable_terminalRead G select)

theorem selectedTerminalLaw_prune {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (select : Fin l → Fin k) (hs : Function.Injective select) (hl : 0 < l) :
    ∃ H : OriginalTree l,
      (∀ i j, pairMeet H (i,j) = pairMeet G (select i,select j)) ∧
      selectedTerminalLaw R G select = selectedTerminalLaw R H id := by
  obtain ⟨H,_,_,hMeet,h⟩ := Marked.fixedScheduleObservedPruningV3 m l k R hR G select hs hl
  refine ⟨H,hMeet,?_⟩
  let path : Fin 0 → Fin l := Fin.elim0
  let mark : Fin 0 → Level := Fin.elim0
  let oldRead (z : ObservedTreeSample m k 0) := (z.1,z.2.1 ∘ select,z.2.2)
  let final (z : ObservedTreeSample m l 0) := z.2.1
  have hold : Measurable oldRead := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_pi_apply (select i)).comp measurable_snd.fst).prodMk measurable_snd.snd)
  have hfinal : Measurable final := measurable_snd.fst
  have eq := congrArg (fun ν : Measure (ObservedTreeSample m l 0) => ν.map final) (h 0 path mark)
  change ((observedTreeLaw R G (select ∘ path) mark).map oldRead).map final =
    (observedTreeLaw R H path mark).map final at eq
  rw [Measure.map_map hfinal hold] at eq
  have hG : Measurable (recordObservation R G (select ∘ path) mark) :=
    measurable_recordObservation R hR _ _ _
  have hH : Measurable (recordObservation R H path mark) := measurable_recordObservation R hR _ _ _
  change ((rawLaw R G.level G.tree).map (recordObservation R G (select ∘ path) mark)).map (final ∘ oldRead) =
    ((rawLaw R H.level H.tree).map (recordObservation R H path mark)).map final at eq
  rw [Measure.map_map (hfinal.comp hold) hG, Measure.map_map hfinal hH] at eq
  exact eq

theorem selectedTerminalLaw_eq_of_meets {m k k' l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (H : OriginalTree k') (a : Fin l → Fin k) (b : Fin l → Fin k')
    (hl : 0 < l) (heq : ∀ i j, a i = a j ↔ b i = b j)
    (hmeet : ∀ i j, pairMeet G (a i,a j) = pairMeet H (b i,b j)) :
    selectedTerminalLaw R G a = selectedTerminalLaw R H b := by
  let T := Set.range a
  let _ := Fintype.ofFinite T
  let n := Fintype.card T
  let e : T ≃ Fin n := Fintype.equivFin T
  let name (i : Fin l) := e ⟨a i,⟨i,rfl⟩⟩
  let representative (i : Fin n) : Fin l := (e.symm i).property.choose
  have hrep (i : Fin n) : a (representative i) = (e.symm i).val := (e.symm i).property.choose_spec
  let sa (i : Fin n) := a (representative i)
  let sb (i : Fin n) := b (representative i)
  have hsa : Function.Injective sa := by
    intro x y h
    apply e.symm.injective
    apply Subtype.ext
    exact (hrep x).symm.trans (h.trans (hrep y))
  have hsb : Function.Injective sb := fun i j h => hsa ((heq _ _).2 h)
  have hn : 0 < n := Fin.pos (name ⟨0,hl⟩)
  have ha : sa ∘ name = a := by
    funext i
    exact (hrep (name i)).trans (congrArg Subtype.val (e.symm_apply_apply ⟨a i,⟨i,rfl⟩⟩))
  have hb : sb ∘ name = b := by
    funext i
    exact (heq _ _).1 (congrFun ha i)
  obtain ⟨G',hg,hG⟩ := selectedTerminalLaw_prune R hR G sa hsa hn
  obtain ⟨H',hh,hH⟩ := selectedTerminalLaw_prune R hR H sb hsb hn
  have raw : selectedTerminalLaw R G' id = selectedTerminalLaw R H' id :=
    Marked.rawSpinLaw_eq_of_sameMeetsV3 R hR G' H' (fun i j =>
      (hg i j).trans ((hmeet _ _).trans (hh i j).symm))
  rw [← ha, ← hb, ← selectedTerminalLaw_comp, ← selectedTerminalLaw_comp, hG, hH, raw]

def testedTerminalLabels {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) :
    Fin 4 → Fin X.arity :=
  ![X.first.1, X.first.2, X.second.1, X.second.2]

private theorem physicalSourceMoment_projected {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (a b : Fin k) :
    physicalSourceMoment D X a b (fun _ => 1) =
      ∫ σ,
        (overlap D.N (σ 0) (σ 1) - expectedSelfOverlap D (pairMeet X.history.original X.first)) *
        (overlap D.N (σ 2) (σ 3) - expectedSelfOverlap D (pairMeet X.history.original X.second))
        ∂selectedTerminalLaw (physicalRow D) X.history.original (testedTerminalLabels X) := by
  rw [physicalSourceMoment_eq_spinIntegral]
  let G := X.history.original
  let read (σ : Fin X.arity → Configuration D.N) := σ ∘ testedTerminalLabels X
  have hmap : (physicalSpinsLaw D G).map read =
      selectedTerminalLaw (physicalRow D) G (testedTerminalLabels X) := by
    have h := selectedTerminalLaw_comp (physicalRow D) G id (testedTerminalLabels X)
    exact h
  rw [← hmap, integral_map (measurable_of_finite read).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  simp [read, G, testedTerminalLabels, physicalRawPair]

theorem physicalSourceMoment_eq_of_projected_meets {D : Trial} {k l : ℕ}
    {H : HistoryTree k} {J : HistoryTree l}
    (X : ConnectedSummand H) (Y : ConnectedSummand J) (a b : Fin k) (c d : Fin l)
    (heq : ∀ i j, testedTerminalLabels X i = testedTerminalLabels X j ↔
      testedTerminalLabels Y i = testedTerminalLabels Y j)
    (hmeet : ∀ i j, pairMeet X.history.original (testedTerminalLabels X i, testedTerminalLabels X j) =
      pairMeet Y.history.original (testedTerminalLabels Y i, testedTerminalLabels Y j)) :
    physicalSourceMoment D X a b (fun _ => 1) =
      physicalSourceMoment D Y c d (fun _ => 1) := by
  rw [physicalSourceMoment_projected, physicalSourceMoment_projected]
  have hfirst : pairMeet X.history.original X.first = pairMeet Y.history.original Y.first := by
    simpa [testedTerminalLabels] using hmeet 0 1
  have hsecond : pairMeet X.history.original X.second = pairMeet Y.history.original Y.second := by
    simpa [testedTerminalLabels] using hmeet 2 3
  rw [hfirst,hsecond,selectedTerminalLaw_eq_of_meets (physicalRow D)
    (physicalSourceRow_admissible D) _ _ _ _ (by decide) heq hmeet]

end SKUpper.Route
