module
public import SX.Short.Statements.OrderedZero
import HeatCubicTemplateValue
import HeatTwoClassify
import HeatTwoUsed
import HeatCubicActualChange
import PlacementPairFrame
import PlacementSlotsOrder

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.CompactShape Heat.CompactTree Heat.Cubic Heat.MarkedNames
open Heat.Placement Heat.Sites Heat.Spine Cavity Scalar Thermal UpperFlank BudgetScale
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

private theorem forkMoment {O : Type} {m : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (S : Spine (Name O)) (B : Fin m → CompactTree (Name O)) {q p : Level}
    (hqp : q ≤ p) (hcut : S.cut 0 ≤ q)
    (ho : (physicalFork S p B).orderedForks) (hN : (physicalFork S q B).labels.Nodup)
    (A : Labels) (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ j ∈ A,
      markLeft j ∈ (physicalFork S q B).labels ∧ markRight j ∈ (physicalFork S q B).labels)
    (hOff : Compatible B A markLeft markRight)
    (hused : (usedChildren B A markLeft markRight).card ≤ 1)
    (hF : ∀ i ∈ A,
      sitePairPayoff D (physicalFork S p B) i = sitePairPayoff D (physicalFork S q B) i) :
    endpointProductMoment D ht id G A (physicalFork S q B) =
      endpointProductMoment D ht id G A (physicalFork S p B) := by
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
    (fun j => CompactTree.forward_mono hqp (hB j)) hB hN hclock A
    markLeft markRight F (G ∘ old) E hSupport (fun _ hx => Multiset.mem_toFinset.mp hx) hA hOff
  dsimp only at hc
  have hempty : ((usedChildren B A markLeft markRight).powerset.filter
      fun J => 2 ≤ J.card) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr (fun J hJ hcard => ?_)
    have hle := Finset.card_le_card (Finset.mem_powerset.mp hJ)
    omega
  rw [hempty, Finset.sum_empty] at hc
  have hread (r : Level) (hr : (physicalFork S r B).forward 0)
      (hpay : ∀ i ∈ A, sitePairPayoff D (physicalFork S r B) i = F i) :
      endpointProductMoment D ht id G A (physicalFork S r B) =
        forkPairValue D ht S r B A markLeft markRight F (G ∘ old) := by
    rw [weakEndpoint D ht G _ _ hr]
    unfold productMoment forkPairValue
    congr 1
    funext w
    simp only [Function.comp_apply]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← sitePairPayoff_marked D, hpay i hi]
  exact (hread q hq fun _ _ => rfl).trans ((sub_eq_zero.mp hc).symm.trans (hread p hp hF).symm)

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

private theorem physical_eq {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart 2) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {i j : ℕ} (hpool : Finset.range 2 = ({i,j} : Labels))
    {S : Spine (Name (JointName 1))} {m : ℕ} {B : Fin m → CompactTree (Name (JointName 1))}
    (hf : Frame R.tree c.p (jointTree (![c.q], c.p)) (.inl (none,false)) (.inl (none,true)) S B)
    (hoff : c.active R (Finset.range 2))
    (hsingle : ¬∃ r s, TwoUsed B markLeft markRight i j r s)
    (z : ShortOrderedZ) {p : Level} (hq : 0 < z.2) (hqp : z.2 < p) (hp : p ≤ z.1)
    (σ : Times) (hhit : ¬ ShortOrderedChart.hit R z σ) (hl : c.legal R z.2 p σ) :
    d.phys c R (Finset.range 2) id z.2 z.2 σ = d.phys c R (Finset.range 2) id z.2 p σ := by
  let τ := c.set z.2 p σ
  let τ₀ := c.set z.2 z.2 σ
  have ho : StrictAt (τ 0) (R.tree.retimeClocks τ) :=
    (order_route τ hR).mpr ⟨chartStrict c σ hq hqp, hl⟩
  let W := S.retimeClocks τ
  let C (j : Fin m) := (B j).retimeClocks τ
  have hV : R.tree.retimeClocks τ = physicalFork W p C := by
    rw [hf.plug, Spine.retime_plug, CompactTree.retimeClocks, retime_indexedForest]
    exact congrArg (fun r => W.plug (.fork r (indexedForest C))) (setCurrent c z.2 p σ)
  have hV₀ : R.tree.retimeClocks τ₀ = physicalFork W z.2 C := by
    rw [show τ₀ = Function.update τ c.p z.2 from setMove c z.2 p σ]
    exact hf.single_move (history_pivot (a₀ := (none,false)) (b₀ := (none,true))) τ z.2
  have hlabels := c.panel.route_labels hR
  have hlab₀ : (physicalFork W z.2 C).labels =
      (active (O := JointName 1) (Finset.range 2)).val := by
    rw [← hV₀, CompactTree.retime_labels]
    exact hlabels
  have hN : (physicalFork W z.2 C).labels.Nodup := by
    rw [hlab₀]
    exact (active _).nodup
  have hA (j : ℕ) (hj : j ∈ Finset.range 2) :
      markLeft j ∈ (physicalFork W z.2 C).labels ∧ markRight j ∈ (physicalFork W z.2 C).labels := by
    rw [hlab₀]
    exact ⟨Finset.mem_def.mp ((active_mark (O := JointName 1) _ _ false).mpr hj),
      Finset.mem_def.mp ((active_mark (O := JointName 1) _ _ true).mpr hj)⟩
  have hcompatible : Compatible C (Finset.range 2) markLeft markRight := by
    unfold Compatible C
    simp only [pairChild_retime, activeChild_retime]
    exact OffPair.compatible hoff hf
  have hused : (usedChildren C (Finset.range 2) markLeft markRight).card ≤ 1 := by
    by_contra hcon
    obtain ⟨r, hr, s, hs, hrs⟩ := Finset.one_lt_card.mp
      (show 1 < (usedChildren C (Finset.range 2) markLeft markRight).card by omega)
    simp only [usedChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hr hs
    obtain ⟨a, ha, hra⟩ := hr
    obtain ⟨b, hb, hsb⟩ := hs
    rw [hpool, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rw [pairChild_retime] at hra hsb
    apply hsingle
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd (Option.some.inj (hra.symm.trans hsb)) hrs
    · exact ⟨r, s, hra, hsb, hrs⟩
    · exact ⟨s, r, hsb, hra, hrs.symm⟩
    · exact absurd (Option.some.inj (hra.symm.trans hsb)) hrs
  have hpay (j : ℕ) (hj : j ∈ Finset.range 2) : sitePairPayoff d.D (R.tree.retimeClocks τ) j =
      sitePairPayoff d.D (R.tree.retimeClocks τ₀) j := by
    apply sitePairPayoff_retime_fixed _ _ _ _ (setOne c z.2 p σ) (setOne c z.2 z.2 σ)
    rw [setMove c z.2 p σ]
    exact (Function.update_of_ne (hoff j hj).2 _ _).symm
  unfold ShortOrderedData.phys
  change endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H z.2) (Finset.range 2)
      (R.tree.retimeClocks τ₀) =
    endpointProductMoment d.D d.f.ht.1 id (shortTieClip d.D d.H z.2) (Finset.range 2)
      (R.tree.retimeClocks τ)
  rw [hV₀, hV]
  exact forkMoment d.D d.f.ht.1 W C hqp.le
    (lowerCut c hR z hp σ hhit hf.plug ho) (hV ▸ ho.2) hN (Finset.range 2) _
    (clippedSide c hf τ d.D d.H z.2) hA hcompatible hused
    (fun j hj => hV ▸ hV₀ ▸ hpay j hj)

private theorem delta_zero {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {e : ShortOrderedFour} {R : ShortOrderedRoute} (f : e.Fork R) (hR : R ∈ e.c.panels)
    (hoff : e.c.active R (Finset.range 2)) (hsingle : f.single)
    (z : ShortOrderedZ) (hq : 0 < z.2) (hzz : z.2 ≤ z.1) (σ : Times) :
    d.delta e.c R (Finset.range 2) Prod.fst z σ = 0 := by
  unfold ShortOrderedData.delta
  split
  · rename_i h
    have hclip : d.clipIns (Finset.range 2).card = id := by
      simp [ShortOrderedData.clipIns]
    have hphys : d.phys e.c R (Finset.range 2) id z.2 z.2 σ =
        d.phys e.c R (Finset.range 2) id z.2 z.1 σ := by
      rcases eq_or_lt_of_le hzz with hEq | hLt
      · rw [← hEq]
      · exact physical_eq d e.c hR e.pool f.frame hoff hsingle z hq hLt le_rfl σ h.1 h.2.2
    rw [hclip, hphys, sub_self, mul_zero]
  · rfl

public theorem ShortOrderedSingle : SKSharp.ShortOrderedSingleStatement := by
  intro s n d k hg hp e R hord f hsingle
  unfold ShortOrderedData.regular ShortOrderedData.Cost
  obtain ⟨hRp, hact, hns⟩ := hord
  have hiso : ShortOrderedData.isolates (Finset.range 2).card (Finset.range 2) e.c R := by
    unfold ShortOrderedData.isolates
    exact ⟨by simp, hRp, subset_refl _, by simp, rfl, hact, fun h => absurd h (by simp)⟩
  have hπ : ∀ᵐ z ∂d.π, z.2 < z.1 := d.pair.actual.pair.mono fun z hz => hz.1
  have hlt : ∀ᵐ z ∂d.χ, z.2 < z.1 := ae_mono d.pair.history.dominated hπ
  have hbetw : ShortOrderedData.between d Prod.fst := by
    unfold ShortOrderedData.between
    exact ⟨measurable_fst, hlt.mono fun z hz => ⟨hz.le, le_rfl⟩⟩
  have hint : Integrable (d.change e.c R (Finset.range 2) Prod.fst) d.χ :=
    (hp e.c R (Finset.range 2) hiso Prod.fst hbetw).2.1
  have hq : ∀ᵐ z ∂d.χ, (0 : Level) < z.2 := by
    have h := ae_mono (hg.geom.dom false) (hg.geom.carrier.mono fun _ hr => hr.1.1.1)
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hzero : ∀ᵐ z ∂d.χ, d.change e.c R (Finset.range 2) Prod.fst z = 0 := by
    filter_upwards [hq, hlt] with z hz hzl
    change integrateSlots d.ν (d.delta e.c R (Finset.range 2) Prod.fst z) R.freeSlots id = 0
    rw [← integrateSlots_zero d.ν R.freeSlots id]
    apply SlotsAE.integrateSlots_congr
    exact SlotsAE.if_invariant R.freeSlots id _
      (delta_zero d f hRp hact hsingle z hz hzl.le id)
      (fun u _ τ r _ => delta_zero d f hRp hact hsingle z hz hzl.le (Function.update τ u r))

  have hA1 : (1:ℝ) ≤ d.x.A := d.x.one
  have hL : (1:ℝ) ≤ d.L := by
    show (1:ℝ) ≤ 1 + Real.log d.x.A
    linarith [Real.log_nonneg hA1]
  have hr : 0 ≤ d.x.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA0 : 0 ≤ d.x.A := by linarith
  have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hρ : 0 ≤ d.x.D.ρ := d.x.O.timeRange.1
  have hM : 0 ≤ d.x.M :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ)
  have hs : 0 ≤ d.D.s := d.D.floorRange.1.le
  have hE : 0 ≤ ell d.D.N ^ 100 := by positivity
  have hW : 0 ≤ d.W k := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hpaid : 0 ≤ d.paid k := by
    show 0 ≤ (d.W k)^10 *
      (d.H*(d.J k^2 + (d.W k)^4 / d.x.M) + d.H^2*(ell d.D.N)^100/(d.x.M*d.D.s))
    exact mul_nonneg (pow_nonneg hW _)
      (add_nonneg (mul_nonneg hH (add_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hW _) hM)))
        (div_nonneg (mul_nonneg (sq_nonneg _) hE) (mul_nonneg hM hs)))
  unfold listAbs
  refine ⟨hint, ?_⟩
  have habs : (fun z => |d.change e.c R (Finset.range 2) Prod.fst z|) =ᵐ[d.χ] fun _ => 0 :=
    hzero.mono fun z hz => by simp [hz]
  rw [integral_congr_ae habs, integral_zero]
  exact hpaid

end
end SKSharp.Short.Proofs
