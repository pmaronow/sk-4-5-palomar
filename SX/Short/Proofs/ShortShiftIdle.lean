module
public import SX.Short.Statements.ShiftFrame

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.CompactTree
  SKSharp.Heat.CompactShape SKSharp.Heat.Spine SKSharp.Heat.MarkedNames SKSharp.Heat.Cubic
  SKSharp.Thermal SKSharp.Cavity

set_option maxHeartbeats 1000000

variable {O : Type} {X : Type} {k : ℕ}

private theorem weak_frame_order (S : Spine X) (p : ClockLevel) (B : Fin k → CompactTree X)
    (ho : Deletion.Ordered 0 (S.plug (.fork p (indexedForest B)))) :
    S.ordered 0 ∧ S.cut 0≤p ∧ ∀ i,clockOrdered p (shapeOf (B i)).1 (shapeOf (B i)).2 := by
  have h := S.ordered_plug_split 0 (.fork p (indexedForest B)) ho
  exact ⟨(scalarSpineOrdered_iff S 0).mp h.1,h.2.1,
    fun i => Sites.forward p (B i) (weakIndexed_child B p h.2.2 i)⟩

private theorem weak_productMoment_inactive (D : Trial) {S : Spine (Name O)} {p p' : Level}
    {T : Fin k → CompactTree (Name O)} {i j : ℕ}
    (ht : 0 < D.ρ) (hpp : p≤p')
    (ho : Deletion.Ordered 0 (physicalFork S p T)) (ho' : Deletion.Ordered 0 (physicalFork S p' T))
    (hn : (physicalFork S p T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S p T).labels ∧
      markRight m∈(physicalFork S p T).labels)
    (hc : Compatible T {i,j} markLeft markRight) (h : ¬∃ r s, TwoUsed T markLeft markRight i j r s) :
    productMoment D ht G {i,j} (physicalFork S p' T) - productMoment D ht G {i,j} (physicalFork S p T) =
      0 := by
  have h₀ := weak_frame_order S p T ho
  have h₁ := weak_frame_order S p' T ho'
  have hclock (q : Level) (hq : q∈({p,p'} : Finset Level)) : (physicalFork S q T).forward 0 := by
    apply Sites.forward 0 _
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ho
    · obtain rfl := Finset.mem_singleton.mp hq
      exact ho'
  have eij : @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a=b))) i {j}
      = ({i,j}:Finset ℕ) := by
    ext m
    simp
  let E := S.labels.toFinset
  have hG' (u v : Name O → Configuration D.N) (hu : ∀ z∈E,u z=v z) :
      (G ∘ old) u = (G ∘ old) v := hG u v (fun x hx => hu x (Multiset.mem_toFinset.mpr hx))
  have he := forkPairValue_two D ht S h₀.1 h₀.2.1 hpp T h₀.2.2 h₁.2.2 hn hclock i j markLeft
    markRight (sitePairPayoff D (physicalFork S p T)) (G ∘ old) E hG'
    (fun _ hz => Multiset.mem_toFinset.mp hz) (by rw [eij]; exact hA) (by rw [eij]; exact hc)
  dsimp only at he
  rw [eij] at he
  refine Eq.trans ?_ (he.resolve_right (fun ⟨r,s,hrs,_⟩ => h ⟨r,s,hrs⟩))
  apply congrArg (· - productMoment D ht G {i,j} (physicalFork S p T))
  unfold productMoment forkPairValue
  congr 1
  funext z
  apply congrArg (G (old z)*·)
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [compatible_payoff D hn hA hc p' m hm]
  rfl

private theorem weak_productMovement_inactive (D : Trial) {S : Spine (Name O)} {p p' : Level}
    {T : Fin k → CompactTree (Name O)} {i j : ℕ} {a b : Name O} {A : CompactTree (Name O)}
    {R : Route (Name O)} {σ : Times} (ht : 0<D.ρ)
    (hn : R.tree.labels.Nodup) (hf : Frame R.tree p A a b S T) (hp : p∈A.forkNodes)
    (hpp : σ p≤p') (ho : Deletion.Ordered 0 (R.tree.retimeClocks σ))
    (ho' : Deletion.Ordered 0 (R.tree.retimeClocks (Function.update σ p p')))
    {G : (O → Configuration D.N) → ℝ} (hG : SideTest D (S.retimeClocks σ) G)
    (hA : ∀ m∈({i,j}:Labels),markLeft m∈R.tree.labels ∧ markRight m∈R.tree.labels)
    (hOff : OffPair R.tree p {i,j}) (h : ¬∃ r s, TwoUsed T markLeft markRight i j r s) :
    productMoment D ht G {i,j} (R.tree.retimeClocks (Function.update σ p p')) -
      productMoment D ht G {i,j} (R.tree.retimeClocks σ)=0 := by
  let Y (m : Fin k) := (T m).retimeClocks σ
  have h₀ : R.tree.retimeClocks σ=physicalFork (S.retimeClocks σ) (σ p) Y := by
    rw [hf.plug,Spine.retime_plug,CompactTree.retimeClocks,retime_indexedForest]
  have h₁ : R.tree.retimeClocks (Function.update σ p p')=physicalFork (S.retimeClocks σ) p' Y :=
    hf.single_move hp σ p'
  have hL : (physicalFork (S.retimeClocks σ) (σ p) Y).labels=R.tree.labels := by
    rw [← h₀,CompactTree.retime_labels]
  rw [h₀,h₁]
  refine weak_productMoment_inactive D ht hpp (h₀ ▸ ho) (h₁ ▸ ho') (hL.symm ▸ hn) G hG ?_ ?_ ?_
  · rw [hL]
    exact hA
  · unfold Compatible Y
    simp only [pairChild_retime,activeChild_retime]
    exact hOff.compatible hf
  rintro ⟨r,s,hr⟩
  apply h
  exact ⟨r,s,(pairChild_retime _ _ _ _).symm.trans hr.left,
    (pairChild_retime _ _ _ _).symm.trans hr.right,hr.diff⟩

mutual
  private theorem weak_step (σ : Times) (x : X) (u a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s∈steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hd : s.draw.Allows σ) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf A =>
      simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl
      · simp [CompactTree.retimeClocks,Deletion.Ordered]
      · simp only [Draw.Allows,Draw.domain,Set.mem_Ioc] at hd
        simp [branchAt,CompactTree.retimeClocks,CompactForest.retimeClocks,twig,Deletion.Ordered,
          Deletion.OrderedForest,hd.1.le]
    | fork p cs =>
      simp only [steps,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
      simp only [CompactTree.retimeClocks,Deletion.Ordered] at hT
      rcases hs with ⟨d,hd',rfl⟩|rfl|rfl
      · simp only [Step.map,CompactTree.retimeClocks,Deletion.Ordered]
        exact ⟨hT.1,weak_forest σ x u p cs hd' hT.2 hd⟩
      · simp [CompactTree.retimeClocks,CompactForest.retimeClocks,twig,Deletion.Ordered,
          Deletion.OrderedForest,hT.1,hT.2]
      · simp only [Draw.Allows,Draw.domain,Set.mem_Ioo] at hd
        simp [branchAt,CompactTree.retimeClocks,CompactForest.retimeClocks,twig,Deletion.Ordered,
          Deletion.OrderedForest,hd.1.le,hd.2.le,hT.2]
  termination_by structural T

  private theorem weak_forest (σ : Times) (x : X) (u a : ClockLevel) (cs : CompactForest X)
      {s : Step (CompactForest X)} (hs : s∈forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (hd : s.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps,List.mem_append,List.mem_map] at hs
      simp only [CompactForest.retimeClocks,Deletion.OrderedForest] at hT
      rcases hs with ⟨d,hd',rfl⟩|⟨d,hd',rfl⟩
      · simp only [Step.map,CompactForest.retimeClocks,Deletion.OrderedForest]
        exact ⟨weak_step σ x u a T hd' hT.1 hd,hT.2⟩
      · simp only [Step.map,CompactForest.retimeClocks,Deletion.OrderedForest]
        exact ⟨hT.1,weak_forest σ x u a cs hd' hT.2 hd⟩
  termination_by structural cs
end

private theorem weak_route {a : ClockLevel} {l : List (X × ClockLevel)} {T : CompactTree X}
    {R : Route X} (σ : Times) (hR : R∈routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (hal : ∀ d∈R.draws, d.Allows σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes,List.mem_singleton] at hR
    subst R
    exact hT
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    simp only [Route.cons,List.forall_mem_cons] at hal ⊢
    exact ih hr (weak_step σ x u a T hs hT hal.1) hal.2

private theorem comb_ordered {x y : X} {p : ClockLevel} (τ : Times) :
    ∀ (b : Observations X) (l : ClockLevel),
      (l :: (b.map fun e => τ e.1) ++ [τ p]).Pairwise (· ≤ ·) →
      Deletion.Ordered l ((combTree x y p b).retimeClocks τ)
  | [], l, h => by
    simp only [List.map_nil,List.nil_append,List.cons_append,List.pairwise_cons,
      List.mem_singleton,forall_eq] at h
    rw [comb_empty]
    exact ⟨h.1,trivial,trivial,trivial⟩
  | (q,c,d)::b, l, h => by
    rw [comb_cons]
    simp only [List.map_cons,List.cons_append,List.pairwise_cons] at h
    have hq : l ≤ τ q := h.1 _ (List.mem_cons_self ..)
    have ih := comb_ordered (x := x) (y := y) τ b (τ q) (List.pairwise_cons.mpr ⟨fun r hr => h.2.1 r hr,h.2.2⟩)
    exact ⟨hq,trivial,trivial,ih,trivial⟩

private theorem fold_val {h : ℕ} (v t : Fin h → Level) (hv : Function.Injective v) (i : Fin h) :
    ∀ (l : List (Fin h)) (τ : Times), l.Nodup →
      (l.foldl (fun τ i => Function.update τ (v i) (t i)) τ) (v i) =
        if i ∈ l then t i else τ (v i)
  | [], τ, _ => by simp
  | a::l, τ, hl => by
    rw [List.foldl_cons,fold_val v t hv i l _ (List.nodup_cons.mp hl).2]
    by_cases hi : i ∈ l
    · simp [hi]
    · by_cases ha : i = a
      · subst ha
        simp
      · simp [hi,ha,Function.update_of_ne (fun e => ha (hv e))]

section Panel
variable {h a : ℕ} (c : ShortPanel h a)

private theorem panel_facts :
    Function.Injective c.v ∧ (∀ i, c.v i ≠ c.p) ∧
      (∀ i, c.v i ≠ 0 ∧ c.v i ≠ 1) ∧ c.p ≠ 0 ∧ c.p ≠ 1 := by
  have ho := c.ordered
  rw [List.pairwise_append, List.pairwise_ofFn] at ho
  have hmono : StrictMono c.v := fun i j hij => ho.1 hij
  have hne (q : Level) (hq : q ∈ List.ofFn c.v ++ [c.p]) : q ≠ 0 ∧ q ≠ 1 := by
    have := c.interior q hq
    exact ⟨ne_of_gt this.1, ne_of_lt this.2⟩
  refine ⟨hmono.injective, fun i => ?_, fun i => hne _ ?_, (hne c.p ?_).1, (hne c.p ?_).2⟩
  · exact ne_of_lt (ho.2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (List.mem_singleton_self _))
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · exact List.mem_append_right _ (List.mem_singleton_self _)

private theorem clock_v (t : JointTimes h) (σ : Times) (i : Fin h) :
    c.clock t σ (c.v i) = t.1 i := by
  obtain ⟨hinj,hvp,hv01,-,-⟩ := panel_facts c
  unfold ShortPanel.clock
  rw [Function.update_of_ne (hv01 i).2, Function.update_of_ne (hv01 i).1,
    Function.update_of_ne (hvp i), fold_val c.v t.1 hinj i _ _ (List.nodup_finRange h)]
  simp

private theorem clock_p (t : JointTimes h) (σ : Times) : c.clock t σ c.p = t.2 := by
  obtain ⟨-,-,-,hp0,hp1⟩ := panel_facts c
  unfold ShortPanel.clock
  rw [Function.update_of_ne hp1, Function.update_of_ne hp0, Function.update_self]

private theorem clock_zero (t : JointTimes h) (σ : Times) : c.clock t σ 0 = 0 := by
  unfold ShortPanel.clock
  rw [Function.update_of_ne (show (0:ClockLevel) ≠ 1 from zero_ne_one), Function.update_self]

private theorem clock_move (t : JointTimes h) (q : Level) (σ : Times) :
    c.clock (t.1,q) σ = Function.update (c.clock t σ) c.p q := by
  obtain ⟨-,-,-,hp0,hp1⟩ := panel_facts c
  unfold ShortPanel.clock
  funext r
  simp only [Function.update_apply]
  split_ifs <;> simp_all

private theorem clock_ordered (t : JointTimes h) (σ : Times)
    (ht : (List.ofFn t.1 ++ [t.2]).Pairwise (· ≤ ·)) :
    Deletion.Ordered 0 ((jointTree (c.v,c.p)).retimeClocks (c.clock t σ)) := by
  unfold jointTree
  apply comb_ordered
  have hm : (jointPast c.v).map (fun e => c.clock t σ e.1) = List.ofFn t.1 := by
    unfold jointPast
    rw [List.map_ofFn]
    congr 1
    funext i
    exact clock_v c t σ i
  rw [hm, clock_p, List.cons_append, List.pairwise_cons]
  exact ⟨fun q _ => unitInterval.nonneg', ht⟩

end Panel

private theorem idle_phys {h : ℕ} (d : ShortShiftDiagram h) {R : ShortRoute h} (hreg : d.regular R)
    (e : d.Fork R) (he : e.idle) (D : Trial) (ht : 0 < D.ρ) (G : JointTest h D.N)
    (hG : IgnoresMovingPair (D := D) G (none,false) (none,true)) (σ : Times) (p' : Level)
    (hpp : σ d.c.p ≤ p') (ho : Deletion.Ordered 0 (R.tree.retimeClocks σ))
    (ho' : Deletion.Ordered 0 (R.tree.retimeClocks (Function.update σ d.c.p p'))) :
    productMoment D ht G (Finset.range 2) (R.tree.retimeClocks (Function.update σ d.c.p p')) -
      productMoment D ht G (Finset.range 2) (R.tree.retimeClocks σ) = 0 := by
  have hpool : Finset.range 2 = ({d.i,d.j} : Labels) := by
    rw [d.pool]
  rw [hpool]
  have hf := e.frame
  have hR : R ∈ routes 0 d.c.tags (jointTree (d.c.v,d.c.p)) := hreg.1.1
  refine weak_productMovement_inactive D ht hf.names hf ((comb_forks _).mpr (Or.inr rfl)) hpp ho ho'
    ?_ ?_ (hpool ▸ hreg.1.2) he
  · intro u v huv
    refine hG _ _ (fun o h1 h2 => huv _ ?_)
    rw [Spine.retime_labels]
    refine hf.exterior _ ?_ (fun e => h1 (Sum.inl.inj e)) (fun e => h2 (Sum.inl.inj e))
    obtain ⟨o1,o2⟩ := o
    cases o1 with
    | none => cases o2 <;> simp_all
    | some i =>
      unfold jointTree
      rw [comb_labels]
      cases o2 <;> simp [jointPast]
  · intro m hm
    rw [route_names hR, d.order]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl|rfl <;> simp [marks]

private theorem slotsAE_all {ν : Measure ClockLevel} {P : Times → Prop} (hP : ∀ τ, P τ) :
    ∀ (us : List ClockLevel) (σ : Times), SlotsAE ν P us σ
  | [], σ => hP σ
  | u::us, σ => Filter.Eventually.of_forall fun r => slotsAE_all hP us (Function.update σ u r)

section Run
variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
  (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)

private theorem side_nonneg (z : Z) (ω : Path.Point x.D) : 0 ≤ u.side f w z ω :=
  integral_nonneg fun _ => abs_nonneg _

private theorem early_nonneg (y : Level) (z : Z) : 0 ≤ u.early f w y z := by
  unfold ShortRun.early
  split_ifs
  · exact integral_nonneg fun ω => mul_nonneg (side_nonneg u f w z ω)
      (integral_nonneg fun _ => sq_nonneg _)
  · exact le_rfl

private theorem late_nonneg (l r : Level) (z : Z) : 0 ≤ u.late f w l r z :=
  integral_nonneg fun ω => mul_nonneg (side_nonneg u f w z ω)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem frozen_zero (d : ShortShiftDiagram (u.len w)) {R : ShortRoute (u.len w)}
    (hreg : d.regular R) (e : d.Fork R) (he : e.idle) (z : Z) (σ : Times)
    (hpp : u.p w.length false z ≤ u.p w.length true z)
    (hdom : ∀ b, (List.ofFn (u.upper w b z).1 ++ [(u.upper w b z).2]).Pairwise (· ≤ ·))
    (hG : shortTieIgnores x.D (u.centered f w z)) :
    u.frozen f w d.c R z σ = 0 := by
  unfold ShortRun.frozen
  split_ifs with hout
  · rw [mul_eq_zero]
    right
    let σ' := d.c.clock (u.upper w false z) σ
    have hmv : d.c.clock (u.upper w true z) σ = Function.update σ' d.c.p (u.p w.length true z) :=
      clock_move d.c (u.upper w false z) (u.p w.length true z) σ
    have hord (b : Bool) : Deletion.Ordered 0 (R.tree.retimeClocks (d.c.clock (u.upper w b z) σ)) := by
      have := weak_route (d.c.clock (u.upper w b z) σ) hreg.1.1 ?_ (hout.2 b)
      · rwa [clock_zero] at this
      · rw [clock_zero]
        exact clock_ordered d.c _ σ (hdom b)
    have key := idle_phys d hreg e he x.D f.ht.1 (u.centered f w z) hG σ' (u.p w.length true z)
      (by simp only [σ']; rw [clock_p]; exact hpp) (hord false) (hmv ▸ hord true)
    show ShortPanel.phys d.c f R (u.upper w true z) _ σ - ShortPanel.phys d.c f R (u.upper w false z) _ σ = 0
    unfold ShortPanel.phys ShortPanel.tree
    rw [hmv]
    exact key
  · rfl

end Run

public theorem ShortShiftIdle : SKSharp.ShortShiftIdleStatement := by
  intro Z _ s a
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall
    fun n x _ u _ f w _ hLocal => ?_
  intro U hU d R hreg e he
  refine ⟨[], List.nodup_nil, fun t ht => absurd ht List.not_mem_nil, ?_⟩
  apply slotsAE_all
  intro σ
  refine ⟨0,0,0,0,?_⟩
  obtain ⟨-, ⟨-, -, hSt⟩, hHist, -⟩ := hLocal
  filter_upwards [hSt, hHist, hU] with z hSz hHz hUz
  have h0 : u.frozen f w d.c R z σ = 0 :=
    frozen_zero u f w d hreg e he z σ hSz.2.2.1.le (fun b => (hSz.2.2.2.2.2.2.2 b).1) (hHz.2 false).1
  show |u.frozen f w d.c R z σ| ≤ _
  rw [h0, abs_zero]
  refine mul_nonneg (Sides.price_pos _ _).le (add_nonneg (add_nonneg ?_ (late_nonneg u f w _ _ z))
    (late_nonneg u f w _ _ z))
  refine add_nonneg hUz.1 (List.sum_nonneg fun y hy => ?_)
  obtain ⟨t,-,rfl⟩ := List.mem_map.mp hy
  exact early_nonneg u f w _ z

end SKSharp.Short.Proofs
