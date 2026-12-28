module
public import SX.Short.Statements.OrderedSlope
import HeatCubicTemplateValue
import HeatTwoClassify
import PlacementPairFrame
import PlacementSlotsOrder

namespace SKSharp.Short.Proofs

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.CompactTree Heat.Cubic Heat.MarkedNames
open Heat.Placement Heat.Sites Heat.Spine Cavity Scalar Thermal
open scoped Classical

noncomputable section

private theorem weakEndpoint {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels)
    (T : CompactTree (Name O)) (hT : T.forward 0) :
    endpointProductMoment D ht id G A T = productMoment D ht G A T := by
  unfold endpointProductMoment endpointValue productMoment CompactTree.namedEval
  dsimp only
  rw [CompactShape.clip_eq _ _ _ hT, mapClocks_id]
  simp only [productEndpointFamily, CompactShape.realize_shapeOf, id_eq]

private theorem forestForwardMono {X : Type} (T : CompactForest X) {q p : Level}
    (hqp : q ≤ p) (hT : T.forward p) : T.forward q := by
  induction T using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => trivial
  | cons U T _ ih => exact ⟨CompactTree.forward_mono hqp hT.1, ih hT.2⟩

private theorem cutLeOfStem {X : Type} (S : Spine X) {a q : Level} (ha : a ≤ q)
    (hS : ∀ r ∈ stem S, r ≤ q) : S.cut a ≤ q := by
  induction S generalizing a with
  | hole => exact ha
  | fork r L S R ih =>
    exact ih (hS r (Set.mem_insert _ _)) (fun t ht => hS t (Set.mem_insert_of_mem _ ht))

private theorem singletonForkMoment {O : Type} {m : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (B : Fin m → CompactTree (Name O)) {q p : Level}
    (hqp : q ≤ p) (hcut : S.cut 0 ≤ q)
    (ho : (physicalFork S p B).orderedForks) (hN : (physicalFork S q B).labels.Nodup)
    (i : ℕ) (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ j ∈ ({i} : Labels),
      markLeft j ∈ (physicalFork S q B).labels ∧ markRight j ∈ (physicalFork S q B).labels)
    (hOff : Compatible B ({i} : Labels) markLeft markRight)
    (hF : sitePairPayoff D (physicalFork S p B) i = sitePairPayoff D (physicalFork S q B) i) :
    endpointProductMoment D ht id G {i} (physicalFork S q B) =
      endpointProductMoment D ht id G {i} (physicalFork S p B) := by
  have hp : (physicalFork S p B).forward 0 := Sites.forward 0 _ (Deletion.from_strict ho)
  have hs := (Spine.clockOrdered_plug S 0 _).mp hp
  have hq : (physicalFork S q B).forward 0 :=
    (Spine.clockOrdered_plug S 0 _).mpr ⟨hs.1, hs.2.1, hcut, forestForwardMono _ hqp hs.2.2.2⟩
  have hclock (r : Level) (hr : r ∈ ({q,p} : Finset Level)) :
      (physicalFork S r B).forward 0 := by
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hq
    · obtain rfl := Finset.mem_singleton.mp hr
      exact hp
  have hB := (physical_frame_order S p B ho).2.2
  let E := S.labels.toFinset
  let F := sitePairPayoff D (physicalFork S q B)
  have hSupport (u v : Name O → Configuration D.N) (h : ∀ x ∈ E, u x = v x) :
      (G ∘ old) u = (G ∘ old) v :=
    hG u v (fun x hx => h x (Multiset.mem_toFinset.mpr hx))
  have hc := forkPairValue_compatible D ht S hs.1 hcut hqp B
    (fun j => CompactTree.forward_mono hqp (hB j)) hB hN hclock {i}
    markLeft markRight F (G ∘ old) E hSupport (fun _ hx => Multiset.mem_toFinset.mp hx) hA hOff
  dsimp only at hc

  let used := usedChildren B ({i} : Labels) markLeft markRight
  have hused : used.card ≤ 1 := by
    simpa only [Finset.card_singleton] using usedChildren_card B ({i} : Labels) markLeft markRight
  have hempty : (used.powerset.filter fun J => 2 ≤ J.card) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun J hJ hcard => ?_)
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hJ)
    omega
  rw [show (usedChildren B ({i} : Labels) markLeft markRight).powerset.filter
      (fun J => 2 ≤ J.card) = ∅ from hempty, Finset.sum_empty] at hc
  have hread (r : Level) (hr : (physicalFork S r B).forward 0)
      (hpay : sitePairPayoff D (physicalFork S r B) i = F i) :
      endpointProductMoment D ht id G {i} (physicalFork S r B) =
        forkPairValue D ht S r B {i} markLeft markRight F (G ∘ old) := by
    rw [weakEndpoint D ht G _ _ hr]
    unfold productMoment forkPairValue
    congr 1
    funext w
    simp only [Finset.prod_singleton, Function.comp_apply, ← sitePairPayoff_marked D, hpay]
  exact (hread q hq rfl).trans ((sub_eq_zero.mp hc).symm.trans (hread p hp hF).symm)

private theorem setZero {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 := by
  simp [ShortOrderedChart.set, c.hq.ne, (c.hq.trans c.hp).ne]

private theorem setOne {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ 1 = 1 := by
  simp [ShortOrderedChart.set, (c.hp.trans c.ht).ne', c.ht.ne']

private theorem setEarlier {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ c.q = q := by
  simp [ShortOrderedChart.set, c.hp.ne]

private theorem setCurrent {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q p σ c.p = p :=
  Function.update_self ..

private theorem setMove {a : ℕ} (c : ShortOrderedChart a) (q p : Level) (σ : Times) :
    c.set q q σ = Function.update (c.set q p σ) c.p q := by
  simp only [ShortOrderedChart.set, Function.update_idem]

private theorem chartForks {a : ℕ} (c : ShortOrderedChart a) (r : Level) :
    r ∈ (jointTree (![c.q], c.p)).forkNodes ↔ r = c.q ∨ r = c.p := by
  rw [jointTree, comb_forks]
  exact or_congr List.mem_singleton Iff.rfl

private theorem setFree {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (q p : Level) (σ : Times) {r : Level} (hr : r ∈ R.freeSlots) :
    c.set q p σ r = σ r := by
  have hn := freeSlots_disjoint c.panel.fresh hR hr
  have h₀ : r ≠ 0 := fun h => hn (h ▸ Finset.mem_insert_self ..)
  have h₁ : r ≠ 1 := fun h => c.panel.route_top hR (h ▸ hr)
  have hold : r ∉ (jointTree (![c.q], c.p)).forkNodes :=
    fun h => hn (Finset.mem_insert_of_mem h)
  have hq : r ≠ c.q := fun h => hold ((chartForks c r).mpr (Or.inl h))
  have hp : r ≠ c.p := fun h => hold ((chartForks c r).mpr (Or.inr h))
  simp only [ShortOrderedChart.set, Function.update_of_ne h₀, Function.update_of_ne h₁,
    Function.update_of_ne hq, Function.update_of_ne hp]

private theorem chartStrict {a : ℕ} (c : ShortOrderedChart a) {q p : Level} (σ : Times)
    (h₀ : 0 < q) (hqp : q < p) :
    StrictAt (c.set q p σ 0) ((jointTree (![c.q], c.p)).retimeClocks (c.set q p σ)) := by
  rw [setZero]
  change StrictAt 0 ((combTree (X := Name (JointName 1)) (.inl (none,false)) (.inl (none,true)) c.p
    [(c.q, .inl (some (0 : Fin 1),false), .inl (some (0 : Fin 1),true))]).retimeClocks (c.set q p σ))
  rw [comb_cons, comb_empty]
  have hnil (r : Level) : orderedForest r (.nil : CompactForest (Name (JointName 1))) := trivial
  simpa only [scalarPairTree, twig, CompactTree.retimeClocks, CompactForest.retimeClocks,
    setEarlier, setCurrent, strict_fork, ordered_cons, strict_leaf, hnil, true_and, and_true] using
    And.intro h₀ hqp

private theorem lowerCut {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (z : ShortOrderedZ) {p : Level} (hp : p ≤ z.1) (σ : Times)
    (hhit : ¬ ShortOrderedChart.hit R z σ) {S : Spine (Name (JointName 1))}
    {m : ℕ} {B : Fin m → CompactTree (Name (JointName 1))}
    (hplug : R.tree = S.plug (.fork c.p (indexedForest B)))
    (ho : StrictAt ((c.set z.2 p σ) 0) (R.tree.retimeClocks (c.set z.2 p σ))) :
    (S.retimeClocks (c.set z.2 p σ)).cut 0 ≤ z.2 := by
  let τ := c.set z.2 p σ
  have hb := stem_retime_bounds S (show StrictAt (τ 0)
    ((S.plug (.fork c.p (indexedForest B))).retimeClocks τ) from hplug ▸ ho)
  apply cutLeOfStem _ bot_le
  rw [stem_retime]
  rintro _ ⟨r, hr, rfl⟩
  change τ r ≤ z.2
  have hlt : τ r < p := (hb.2 r hr).2.trans_eq (setCurrent c z.2 p σ)
  have hrR : r ∈ R.tree.forkNodes := hplug.symm ▸ stem_slot S _ hr
  rcases (route_has_slot hR r).mp hrR with hrfree | hrold

  · have he : τ r = σ r := setFree c hR z.2 p σ hrfree
    rw [he] at hlt ⊢
    exact le_of_not_ge fun h => hhit ⟨r, hrfree, h, hlt.le.trans hp⟩
  · rcases (chartForks c r).mp hrold with rfl | rfl
    · exact (setEarlier c z.2 p σ).le
    · exact False.elim (hlt.ne (setCurrent c z.2 p σ))

private theorem clippedSide {a : ℕ} (c : ShortOrderedChart a) {R : ShortOrderedRoute}
    {S : Spine (Name (JointName 1))} {m : ℕ} {B : Fin m → CompactTree (Name (JointName 1))}
    (hf : Frame R.tree c.p (jointTree (![c.q], c.p)) (.inl (none,false)) (.inl (none,true)) S B)
    (τ : Times) (D : Trial) (H : ℝ) (q : Level) :
    SideTest D (S.retimeClocks τ) (shortTieClip D H q) := by
  have hside (b : Bool) : Sum.inl (some (0 : Fin 1), b) ∈ (S.retimeClocks τ).labels := by
    rw [spineRetime_labels]
    refine hf.exterior _ ?_ (by simp) (by simp)
    change Sum.inl (some (0 : Fin 1), b) ∈
      (historyTree (none,false) (none,true) c.p (jointPast ![c.q])).labels
    rw [c.panel.names]
    exact active_original (O := JointName 1) ∅ (some 0, b)
  intro u v h
  simp only [shortTieClip, old, h _ (hside false), h _ (hside true)]

private theorem physical_eq {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    (i : ℕ) (hi : i ∈ Finset.range a) (hoff : c.active R {i})
    (z : ShortOrderedZ) {p : Level} (hq : 0 < z.2) (hqp : z.2 < p) (hp : p ≤ z.1)
    (σ : Times) (hhit : ¬ ShortOrderedChart.hit R z σ) (hl : c.legal R z.2 p σ) :
    d.phys c R {i} id z.2 z.2 σ = d.phys c R {i} id z.2 p σ := by
  let τ := c.set z.2 p σ
  let τ₀ := c.set z.2 z.2 σ
  have ho : StrictAt (τ 0) (R.tree.retimeClocks τ) :=
    (order_route τ hR).mpr ⟨chartStrict c σ hq hqp, hl⟩
  obtain ⟨S, m, B, hf⟩ := c.panel.frame hR ho
  let W := S.retimeClocks τ
  let C (j : Fin m) := (B j).retimeClocks τ
  have hV : R.tree.retimeClocks τ = physicalFork W p C := by
    rw [hf.plug, Spine.retime_plug, CompactTree.retimeClocks, retime_indexedForest]
    exact congrArg (fun r => W.plug (.fork r (indexedForest C))) (setCurrent c z.2 p σ)
  have hV₀ : R.tree.retimeClocks τ₀ = physicalFork W z.2 C := by
    rw [show τ₀ = Function.update τ c.p z.2 from setMove c z.2 p σ]
    exact hf.single_move (history_pivot (a₀ := (none,false)) (b₀ := (none,true))) τ z.2
  have hlabels := c.panel.route_labels hR
  have hlab₀ : (physicalFork W z.2 C).labels = (active (O := JointName 1) (Finset.range a)).val := by
    rw [← hV₀, CompactTree.retime_labels]
    exact hlabels
  have hN : (physicalFork W z.2 C).labels.Nodup := by
    rw [hlab₀]
    exact (active _).nodup
  have hA (j : ℕ) (hj : j ∈ ({i} : Labels)) :
      markLeft j ∈ (physicalFork W z.2 C).labels ∧ markRight j ∈ (physicalFork W z.2 C).labels := by
    obtain rfl := Finset.mem_singleton.mp hj
    rw [hlab₀]
    exact ⟨Finset.mem_def.mp ((active_mark (O := JointName 1) _ _ false).mpr hi),
      Finset.mem_def.mp ((active_mark (O := JointName 1) _ _ true).mpr hi)⟩

  have hcompatible : Compatible C ({i} : Labels) markLeft markRight := by
    unfold Compatible C
    simp only [pairChild_retime, activeChild_retime]
    exact OffPair.compatible hoff hf
  have hpay : sitePairPayoff d.D (R.tree.retimeClocks τ) i =
      sitePairPayoff d.D (R.tree.retimeClocks τ₀) i := by
    apply sitePairPayoff_retime_fixed _ _ _ _ (setOne c z.2 p σ) (setOne c z.2 z.2 σ)
    rw [setMove c z.2 p σ]
    exact (Function.update_of_ne (hoff i (Finset.mem_singleton_self i)).2 _ _).symm
  unfold ShortOrderedData.phys
  change endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H z.2) {i}
      (R.tree.retimeClocks τ₀) =
    endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H z.2) {i}
      (R.tree.retimeClocks τ)
  rw [hV₀, hV]
  exact singletonForkMoment d.D d.f.ht.1 W C hqp.le
    (lowerCut c hR z hp σ hhit hf.plug ho) (hV ▸ ho.2) hN i _
    (clippedSide c hf τ d.D d.H z.2) hA hcompatible (hV ▸ hV₀ ▸ hpay)

private theorem delta_zero {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (e : ShortOrderedFour) {R : ShortOrderedRoute} (hR : R ∈ e.c.panels)
    (he : e.onSlope R) (p : ShortOrderedZ → Level) (z : ShortOrderedZ) (hq : 0 < z.2)
    (hp : p z ∈ Icc z.2 z.1) (σ : Times) : d.delta e.c R {e.i} p z σ = 0 := by
  unfold ShortOrderedData.delta
  split
  · rename_i h
    have hclip : d.clipIns ({e.i} : Labels).card = id := by
      simp [ShortOrderedData.clipIns]
    have hphys : d.phys e.c R {e.i} id z.2 z.2 σ = d.phys e.c R {e.i} id z.2 (p z) σ := by
      rcases eq_or_lt_of_le hp.1 with hEq | hLt
      · rw [← hEq]
      · have hi : e.i ∈ Finset.range 2 := by rw [e.pool]; simp
        exact physical_eq d e.c hR e.i hi he.1 z hq hLt hp.2 σ h.1 h.2.2
    rw [hclip, hphys, sub_self, mul_zero]
  · rfl

public theorem ShortOrderedOneArm : SKSharp.ShortOrderedOneArmStatement := by
  intro s n d k hg e R hR he p hp
  have hq : ∀ᵐ z ∂d.χ, (0 : Level) < z.2 := by
    have h := ae_mono (hg.geom.dom false) (hg.geom.carrier.mono fun _ hr => hr.1.1.1)
    exact ae_of_ae_map measurable_snd.aemeasurable h
  filter_upwards [hq, hp.2] with z hz hpz
  change integrateSlots d.ν (d.delta e.c R {e.i} p z) R.freeSlots id = 0
  rw [← integrateSlots_zero d.ν R.freeSlots id]
  apply SlotsAE.integrateSlots_congr
  exact SlotsAE.if_invariant R.freeSlots id _ (delta_zero d e hR he p z hz hpz id)
    (fun u _ τ r _ => delta_zero d e hR he p z hz hpz (Function.update τ u r))

end
end SKSharp.Short.Proofs
