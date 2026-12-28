module
public import SX.Short.Statements.ShiftArms

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine
open SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Heat.MarkedNames
open SKSharp.Thermal SKSharp.Cavity SKSharp.Path
open scoped Classical

noncomputable section

set_option maxHeartbeats 1000000

private theorem frame_order_weak {X : Type} {k : ℕ} (S : Spine X) (p : ClockLevel)
    (B : Fin k → CompactTree X)
    (ho : Deletion.Ordered 0 (S.plug (.fork p (indexedForest B)))) :
    S.ordered 0 ∧ S.cut 0 ≤ p ∧ ∀ i, clockOrdered p (shapeOf (B i)).1 (shapeOf (B i)).2 := by
  have h := S.ordered_plug_split 0 (.fork p (indexedForest B)) ho
  exact ⟨(scalarSpineOrdered_iff S 0).mp h.1, h.2.1,
    fun i => SKSharp.Heat.Sites.forward p (B i) (weakIndexed_child B p h.2.2 i)⟩

private theorem productMoment_active_weak {O : Type} (D : Trial) {k : ℕ}
    {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ}
    {r s : Fin k} (ht : 0 < D.ρ) (hpp : p ≤ p')
    (ho : Deletion.Ordered 0 (physicalFork S p T)) (ho' : Deletion.Ordered 0 (physicalFork S p' T))
    (hn : (physicalFork S p T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ m ∈ ({i,j} : Labels), markLeft m ∈ (physicalFork S p T).labels ∧
      markRight m ∈ (physicalFork S p T).labels)
    (hSame : ∀ m ∈ ({i,j} : Labels), sitePairPayoff D (physicalFork S p T) m =
      sitePairPayoff D (physicalFork S p' T) m)
    (hc : Compatible T {i,j} markLeft markRight) (h : TwoUsed T markLeft markRight i j r s) :
    productMoment D ht G {i,j} (physicalFork S p' T) - productMoment D ht G {i,j} (physicalFork S p T) =
      twoValue D (sitePairPayoff D (physicalFork S p T)) (G ∘ old) S T markLeft markRight i j r s p p' := by
  have h₀ := frame_order_weak S p T ho
  have h₁ := frame_order_weak S p' T ho'
  have hclock (q : Level) (hq : q ∈ ({p,p'} : Finset Level)) : (physicalFork S q T).forward 0 := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact SKSharp.Heat.Sites.forward 0 _ ho
    · obtain rfl := Finset.mem_singleton.mp hq
      exact SKSharp.Heat.Sites.forward 0 _ ho'
  have eij : @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a=b))) i {j}
      = ({i,j} : Finset ℕ) := by
    ext m
    simp
  let E := S.labels.toFinset
  have hG' (u v : Name O → Configuration D.N) (hu : ∀ z ∈ E, u z = v z) :
      (G ∘ old) u = (G ∘ old) v := hG u v (fun x hx => hu x (Multiset.mem_toFinset.mpr hx))
  have he := forkPairValue_active D ht S h₀.1 h₀.2.1 hpp T h₀.2.2 h₁.2.2 hn hclock i j markLeft
    markRight (sitePairPayoff D (physicalFork S p T)) (G ∘ old) E hG'
    (fun _ hz => Multiset.mem_toFinset.mp hz) (by rw [eij]; exact hA) (by rw [eij]; exact hc) h
  dsimp only at he
  rw [eij] at he
  refine Eq.trans ?_ he
  apply congrArg (· - productMoment D ht G {i,j} (physicalFork S p T))
  unfold productMoment forkPairValue
  congr 1
  funext z
  apply congrArg (G (old z) * ·)
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [hSame m hm]
  rfl

private theorem armDelta_weak {O : Type} {k : ℕ} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (ho : Deletion.Ordered 0 (physicalFork S p T)) (hn : (physicalFork S q T).labels.Nodup)
    {i : ℕ} {r : Fin k} {x : Name O} (h : OutsideOne S T i r x) (ζ : SideOutcome D.N S) :
    armDelta D S T r (markLeft i) (markRight i) (sitePairPayoff D (physicalFork S q T) i) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ x) := by
  let _ : DecidableEq (Name O) := Classical.decEq _
  let W := (.fork q (indexedForest T) : CompactTree (Name O))
  let c := expectedSelfOverlap D ((S.plug W).sharedLevel (markLeft i) (markRight i))
  have hT := (frame_order_weak S p T ho).2.2 r
  have hX := h.inactive hn
  have hW : x ∉ W.labels := (activeChild_none T x).mp hX
  have hFork := forest_nodup hn
  have hNodup := child_nodup hFork r
  have hY (y : Name O) (hy : y ∈ (T r).labels) : ¬(S.plug W).shareLeaf x y := by
    have hyW : y ∈ W.labels := (mem_indexedForest_labels T y).mpr ⟨r,hy⟩
    rw [S.shareLeaf_plug W x y (S.omitsOutside_of_plug_nodup W hn hyW)]
    exact fun hyS => hW (SKSharp.Scalar.shareLeaf_mem_labels x y W hyS).1
  rcases h.arms with ⟨he,hy⟩|⟨he,hy⟩
  · have hsep : ¬(physicalFork S q T).shareLeaf (markLeft i) (markRight i) := by
      rw [he]
      exact hY _ hy
    have hPay : sitePairPayoff D (physicalFork S q T) i = fun σ τ => overlap D.N σ τ-c := by
      funext σ τ
      unfold sitePairPayoff
      rw [ite_eq_right hsep]
    have hyCount : (T r).labels.count (markRight i) = 1 := by
      have h₁ := Multiset.nodup_iff_count_le_one.mp hNodup (markRight i)
      have h₂ := Multiset.count_pos.mpr hy
      omega
    rw [hPay,he]
    exact earlierArmDelta D hN hρ hqp S T r hT x _ hX
      ((activeChild_some T hFork _ _).mpr hy) hyCount c ζ
  · have hsep : ¬(physicalFork S q T).shareLeaf (markLeft i) (markRight i) := by
      rw [he,CompactTree.shareLeaf_comm]
      exact hY _ hy
    have hPay : sitePairPayoff D (physicalFork S q T) i = fun σ τ => overlap D.N σ τ-c := by
      funext σ τ
      unfold sitePairPayoff
      rw [ite_eq_right hsep]
    have hyCount : (T r).labels.count (markLeft i) = 1 := by
      have h₁ := Multiset.nodup_iff_count_le_one.mp hNodup (markLeft i)
      have h₂ := Multiset.count_pos.mpr hy
      omega
    rw [hPay,he]
    exact earlierArmDelta_swap D hN hρ hqp S T r hT x _ hX
      ((activeChild_some T hFork _ _).mpr hy) hyCount c ζ

private theorem productMoment_exterior_weak {O : Type} {k : ℕ} (D : Trial) (hN : 2 ≤ D.N)
    (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (ho : Deletion.Ordered 0 (physicalFork S q T)) (ho' : Deletion.Ordered 0 (physicalFork S p T))
    (hn : (physicalFork S q T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    {L : ℝ} (hL : ∀ ζ, |G ζ| ≤ L)
    {i j : ℕ} {r s : Fin k} (hrs : r ≠ s)
    {x y : Name O} (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y) :
    productMoment D hρ G {i,j} (physicalFork S p T) - productMoment D hρ G {i,j} (physicalFork S q T) =
      exteriorBothIncrement D S x y q p (fun ζ => G (old (sideSpin D S ζ))) := by
  have hI := he.evidence hn
  have hJ := hl.evidence hn
  have hUsed : TwoUsed T markLeft markRight i j r s := ⟨hI.1,hJ.1,hrs⟩
  have hC : Compatible T {i,j} markLeft markRight := by
    intro m hm t ht
    rcases Finset.mem_insert.mp hm with rfl|hm
    · obtain rfl := Option.some.inj (ht.symm.trans hI.1)
      exact ⟨hI.2.1,hI.2.2.1⟩
    · obtain rfl := Finset.mem_singleton.mp hm
      obtain rfl := Option.some.inj (ht.symm.trans hJ.1)
      exact ⟨hJ.2.1,hJ.2.2.1⟩
  have hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S q T).labels ∧
      markRight m∈(physicalFork S q T).labels := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact hI.2.2.2
    · obtain rfl := Finset.mem_singleton.mp hm
      exact hJ.2.2.2
  rw [productMoment_active_weak D hρ hqp ho ho' hn G hG hA (compatible_payoff D hn hA hC p) hC hUsed]
  exact twoValue_eq_exteriorBothIncrement D hN hρ S T _ (G ∘ old)
    markLeft markRight i j r s q p x y (fun ζ => hL (old (sideSpin D S ζ)))
    (fun ζ => armDelta_weak D hN hρ hqp ho' hn he ζ)
    (fun ζ => armDelta_weak D hN hρ hqp ho' hn hl ζ)

private theorem jointPast_levels {h : ℕ} (v : Fin h → Level) :
    (jointPast v).map Prod.fst = List.ofFn v := by
  rw [jointPast, List.map_ofFn]
  rfl

private theorem retime_comb {X : Type} (g : Times) (x y : X) (p : Level) (L : Observations X) :
    (combTree x y p L).retimeClocks g = combTree x y (g p) (L.map fun z => (g z.1, z.2)) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    obtain ⟨q, a, b⟩ := z
    rw [comb_cons, List.map_cons, comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, retimeTwig, ih]

private theorem comb_ordered_weak {X : Type} (x y : X) (p : Level) (L : Observations X) (q : Level)
    (h : List.Pairwise (· ≤ ·) (q :: (L.map Prod.fst ++ [p]))) :
    Deletion.Ordered q (combTree x y p L) := by
  induction L generalizing q with
  | nil => simpa [comb_empty, Scalar.scalarPairTree, twig, Deletion.Ordered, Deletion.OrderedForest] using h
  | cons z L ih =>
    obtain ⟨r, a, b⟩ := z
    rw [comb_cons]
    exact ⟨(List.pairwise_cons.mp h).1 r (by simp), trivial, trivial,
      ih r (List.pairwise_cons.mp h).2, trivial⟩

private theorem joint_ordered_weak {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· ≤ ·)) :
    Deletion.Ordered 0 (jointTree t) := by
  unfold jointTree
  apply comb_ordered_weak
  rw [jointPast_levels]
  exact List.pairwise_cons.mpr ⟨fun _ _ => bot_le, ht.1⟩

private theorem fold_clock_fixed {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (L : List (Fin h)) (σ : Times) (q : Level) (hq : ∀ i ∈ L, v i ≠ q) :
    (L.foldl (fun τ i => Function.update τ (v i) (t.1 i)) σ) q = σ q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq _ List.mem_cons_self).symm]

private theorem fold_clock_read {h : ℕ} (v : Fin h → Level) (t : JointTimes h)
    (hv : Function.Injective v) (L : List (Fin h)) (σ : Times) (i : Fin h) (hi : i ∈ L) :
    (L.foldl (fun τ j => Function.update τ (v j) (t.1 j)) σ) (v i) = t.1 i := by
  induction L generalizing σ with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.foldl_cons]
    by_cases hi' : i ∈ L
    · exact ih _ hi'
    · have he := (List.mem_cons.mp hi).resolve_right hi'
      subst j
      rw [fold_clock_fixed v t L _ _ (fun j hj he => by
        have hji : j = i := hv he
        exact hi' (hji ▸ hj)), Function.update_self]

private theorem panel_fork {h a : ℕ} (c : ShortPanel h a) (q : Level) :
    q ∈ (jointTree (c.v,c.p)).forkNodes ↔ (∃ i, c.v i = q) ∨ q = c.p := by
  unfold jointTree
  rw [comb_forks, jointPast_levels, List.mem_ofFn]

private theorem panel_clocks {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (∀ i, c.clock t σ (c.v i) = t.1 i) ∧ c.clock t σ c.p = t.2 ∧
      c.clock t σ 0 = 0 ∧ c.clock t σ 1 = 1 := by
  have hv : Function.Injective c.v := List.nodup_ofFn.mp
    ((List.nodup_append.mp (c.ordered.imp (fun h => ne_of_lt h))).1)
  have hlt (i : Fin h) : c.v i < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (by simp)
  have hvi (i : Fin h) : c.v i ∈ Ioo (0 : Level) 1 :=
    c.interior _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hp : c.p ∈ Ioo (0 : Level) 1 := c.interior _ (by simp)
  have h01 : (0 : Level) ≠ 1 := by
    intro e
    have he := congrArg (fun p : Level => (p : ℝ)) e
    norm_num at he
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · simp only [ShortPanel.clock, Function.update_of_ne (hvi i).2.ne,
      Function.update_of_ne (hvi i).1.ne', Function.update_of_ne (hlt i).ne]
    exact fold_clock_read c.v t hv _ _ _ (by simp)
  · simp only [ShortPanel.clock, Function.update_of_ne hp.2.ne,
      Function.update_of_ne hp.1.ne', Function.update_self]
  · simp only [ShortPanel.clock, Function.update_of_ne h01, Function.update_self]
  · simp only [ShortPanel.clock, Function.update_self]

private theorem panel_base_retime {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (jointTree (c.v,c.p)).retimeClocks (c.clock t σ) = jointTree t := by
  obtain ⟨hv,hp,_,_⟩ := panel_clocks c t σ
  unfold jointTree
  rw [retime_comb, hp]
  congr 1
  rw [jointPast, List.map_ofFn, jointPast]
  congr 1
  funext i
  simp [hv i]

private theorem panel_clock_move {h a : ℕ} (c : ShortPanel h a) (v : Fin h → Level)
    (q q' : Level) (σ : Times) :
    c.clock (v,q') σ = Function.update (c.clock (v,q) σ) c.p q' := by
  have hp : c.p ∈ Ioo (0 : Level) 1 := c.interior _ (by simp)
  have h0 : c.p ≠ 0 := hp.1.ne'
  have h1 : c.p ≠ 1 := hp.2.ne
  funext r
  simp only [ShortPanel.clock, Function.update_apply]
  by_cases hr1 : r = 1
  · subst hr1; simp [h1.symm]
  · by_cases hr0 : r = 0
    · subst hr0; simp [h0.symm]
    · by_cases hrp : r = c.p
      · subst hrp; simp [h0, h1]
      · simp [hr1, hr0, hrp]

mutual
  private theorem weak_step {X : Type} (γ : Times) (x : X) (u q : Level) (T : CompactTree X)
      {e : Step (CompactTree X)} (he : e ∈ steps x u q T)
      (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.Ordered (γ q) (e.result.retimeClocks γ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · have hu : γ q < γ u := hE.1
        exact ⟨hu.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨e, he, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weak_forest γ x u p P he hT.2 hE⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have hu : γ q < γ u ∧ γ u < γ p := hE
        exact ⟨hu.1.le, ⟨hu.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weak_forest {X : Type} (γ : Times) (x : X) (u q : Level) (P : CompactForest X)
      {e : Step (CompactForest X)} (he : e ∈ forestSteps x u q P)
      (hP : Deletion.OrderedForest (γ q) (P.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.OrderedForest (γ q) (e.result.retimeClocks γ) := by
    cases P with
    | nil => simp [forestSteps] at he
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at he
      rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨weak_step γ x u q T he hP.1 hE, hP.2⟩
      · exact ⟨hP.1, weak_forest γ x u q P he hP.2 hE⟩
  termination_by structural P
end

private theorem weak_route {X : Type} (γ : Times) {q : Level} {L : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes q L T)
    (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hA : R.allowed γ) :
    Deletion.Ordered (γ q) (R.tree.retimeClocks γ) := by
  induction L generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z L ih =>
    obtain ⟨x,v⟩ := z
    rw [routes] at hR
    obtain ⟨e,he,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hR
    exact ih (R := S) hS (weak_step γ x v q T he hT (hA _ List.mem_cons_self))
      (fun d hd => hA d (List.mem_cons_of_mem _ hd))

private theorem panel_forward {D : Trial} {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain D h (· ≤ ·)) {σ : Times}
    (hL : c.legal R t σ) : Deletion.Ordered 0 (c.tree R t σ) := by
  have hb : Deletion.Ordered (c.clock t σ 0)
      ((jointTree (c.v,c.p)).retimeClocks (c.clock t σ)) := by
    rw [(panel_clocks c t σ).2.2.1, panel_base_retime]
    exact joint_ordered_weak ht
  have h := weak_route (c.clock t σ) hR hb hL
  rwa [(panel_clocks c t σ).2.2.1] at h

private theorem jointName_mem_jointTree {h : ℕ} (t : JointTimes h) (o : JointName h) :
    (Sum.inl o : Name (JointName h)) ∈ (jointTree t).labels := by
  rcases o with ⟨i, b⟩
  cases i with
  | none => cases b <;> simp [jointTree, jointPast, comb_labels]
  | some i => cases b <;> simp [jointTree, jointPast, comb_labels]

private theorem sideRead_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z]
    (u : ShortRun x Z) (f : ShortFrame x) (w : History.Word)
    (S : ShortRun.Net u w) (z : Z) (j l : Twig.Label (u.len w))
    (hN : 2 ≤ x.D.N) (hρ : 0 < x.D.ρ) {B : ℝ} (hB : ∀ y, |u.centered f w z y| ≤ B) :
    u.sideRead f w z S (fun ω y => u.sideSlope w z S j ω y * u.sideSlope w z S l ω y) =
      exteriorBothIncrement x.D S j l (u.lo w z) (u.hi w z)
        (fun ζ => u.centered f w z (old (sideSpin x.D S ζ))) := by
  let _ := forestOutcomeSingleton (S := Configuration x.D.N) S.sideShape
  let H (v : ExteriorSideSample x.D S) := u.centered f w z (old (sideSpin x.D S v.2))
  let J (v : ExteriorSideSample x.D S) := H v *
    (terminalIncrement x.D (u.lo w z) (u.hi w z) (exteriorRead x.D S j v) *
      terminalIncrement x.D (u.lo w z) (u.hi w z) (exteriorRead x.D S l v))
  have hHm : Measurable H :=
    (measurable_of_finite (fun y => u.centered f w z (old (sideSpin x.D S y)))).comp measurable_snd
  have hH : MemLp H ⊤ (exteriorSideLaw x.D S) :=
    MemLp.of_bound hHm.aestronglyMeasurable B (.of_forall fun v => by
      rw [Real.norm_eq_abs]
      exact hB _)
  have hJ : Integrable J (exteriorSideLaw x.D S) :=
    (Delay.bounded_mul hH (Delay.bounded_mul (exteriorIncrement_memLp x.D hN hρ S j _ _)
      (exteriorIncrement_memLp x.D hN hρ S l _ _))).integrable le_top
  unfold exteriorBothIncrement
  rw [show (∫ v, J v ∂exteriorSideLaw x.D S) =
      ∫ ω, ∫ ζ, J (ω,ζ) ∂exteriorSideKernel x.D S ω ∂Path.law x.D
    from Measure.integral_compProd hJ]
  rfl

private theorem slotsAE_of_forall {ν : Measure ClockLevel} {P : Times → Prop} (h : ∀ σ, P σ) :
    ∀ (us : List ClockLevel) (σ : Times), SlotsAE ν P us σ
  | [], σ => h σ
  | _ :: us, _ => Filter.Eventually.of_forall fun _ => slotsAE_of_forall h us _

public theorem ShortShiftTwoPrior : SKSharp.ShortShiftTwoPriorStatement := by
  intro Z _ s a
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x _ u _ f w _ hLoc
  obtain ⟨_, hStage, hHist, _, _, _⟩ := hLoc
  show u.TwoPrior f w
  intro d R hReg e r s' hrs j l he hl
  have hN : 2 ≤ x.D.N := by rw [f.size]; have := f.hm; omega
  have hρ : 0 < x.D.ρ := f.ht.1
  have hRs : R ∈ d.c.rs := hReg.1.1
  have hf := e.frame
  have hp : d.c.p ∈ (jointTree (d.c.v, d.c.p)).forkNodes := (panel_fork d.c _).2 (Or.inr rfl)
  apply slotsAE_of_forall
  intro σ
  obtain ⟨_, _, hSt⟩ := hStage
  filter_upwards [hSt, hHist] with z hz hH hout
  obtain ⟨_, _, hlohi, _, _, _, _, hdom⟩ := hz
  have hIgn : IgnoresMovingPair (D := x.D) (u.centered f w z) (none,false) (none,true) :=
    (hH.2 true).1
  obtain ⟨g0, hg0⟩ := Finite.exists_max (fun g' => |u.centered f w z g'|)
  have hB : ∀ y, |u.centered f w z y| ≤ |u.centered f w z g0| := hg0
  dsimp only
  set τ := d.c.clock (u.upper w false z) σ with hτ
  have hτp : τ d.c.p = u.lo w z := (panel_clocks d.c _ σ).2.1
  have hτ' : d.c.clock (u.upper w true z) σ = Function.update τ d.c.p (u.hi w z) :=
    panel_clock_move d.c _ _ _ σ
  have eT : d.c.tree R (u.upper w true z) σ =
      physicalFork (e.S.retimeClocks τ) (u.hi w z) (fun m => (e.T m).retimeClocks τ) := by
    unfold ShortPanel.tree
    rw [hτ']
    exact hf.single_move hp τ _
  have eF : d.c.tree R (u.upper w false z) σ =
      physicalFork (e.S.retimeClocks τ) (u.lo w z) (fun m => (e.T m).retimeClocks τ) := by
    have h1 := hf.single_move hp τ (τ d.c.p)
    rw [Function.update_eq_self] at h1
    unfold ShortPanel.tree
    rw [← hτ, h1, hτp]
  have hoT := panel_forward d.c hRs (hdom true) (hout.2 true)
  have hoF := panel_forward d.c hRs (hdom false) (hout.2 false)
  rw [eT] at hoT
  rw [eF] at hoF
  have hn : (physicalFork (e.S.retimeClocks τ) (u.lo w z)
      (fun m => (e.T m).retimeClocks τ)).labels.Nodup := by
    rw [← eF]
    unfold ShortPanel.tree
    rw [CompactTree.retime_labels]
    exact hf.names
  have hG : SideTest x.D (e.S.retimeClocks τ) (u.centered f w z) := by
    intro v1 v2 hv
    apply hIgn
    intro o ha hb
    apply hv
    rw [Spine.retime_labels]
    exact hf.exterior _ (jointName_mem_jointTree _ o)
      (fun h => ha (Sum.inl_injective h)) (fun h => hb (Sum.inl_injective h))
  unfold ShortRun.frozen
  rw [ite_eq_left hout]
  congr 1
  rw [sideRead_eq u f w _ z j l hN hρ hB]
  unfold ShortRun.physical ShortPanel.phys
  rw [eT, eF, d.pool]
  exact productMoment_exterior_weak x.D hN hρ hlohi.le hoF hoT hn (u.centered f w z) hG hB hrs
    (he.retime τ) (hl.retime τ)

end

end SKSharp.Short.Proofs
