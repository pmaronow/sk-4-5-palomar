module
public import SX.Short.Statements.OrderedZero
import UQPanelFrame
import UQClipExterior

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Heat.CompactShape Heat.Cubic Heat.Spine
open Heat.CompactTree Scalar Cavity UpperFlank BudgetScale Thermal
open scoped Classical

set_option maxHeartbeats 750000

noncomputable section

mutual
  private theorem step_ordered {X : Type} (σ : Times) {x : X} {u a : Level}
      {T : CompactTree X} {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (ha : s.draw.Allows σ) (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨v, hv, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forest_step_ordered σ hv ha hT.2⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forest_step_ordered {X : Type} (σ : Times) {x : X} {u a : Level}
      {cs : CompactForest X} {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (ha : s.draw.Allows σ) (hc : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T ts =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · exact ⟨step_ordered σ hv ha hc.1, hc.2⟩
      · exact ⟨hc.1, forest_step_ordered σ hv ha hc.2⟩
  termination_by structural cs
end

private theorem route_ordered {X : Type} (σ : Times) {a : Level} {l : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T) (ha : R.allowed σ)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z l ih =>
    obtain ⟨x, u⟩ := z
    rw [routes] at hR
    obtain ⟨s, hs, hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hR
    exact ih (R := v) hv (fun j hj => ha j (List.mem_cons_of_mem _ hj))
      (step_ordered σ hs (ha _ List.mem_cons_self) hT)

private theorem joint_retime (σ : Times) (q p : Level) :
    (jointTree (![q],p)).retimeClocks σ = jointTree (![σ q],σ p) := by
  simp [jointTree, jointPast, comb_cons, comb_empty, scalarPairTree, CompactTree.twig,
    CompactTree.retimeClocks, CompactForest.retimeClocks]

private theorem stamp_zero (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ 0 = 0 := by
  have hq : (0 : Level) ≠ c.q := ne_of_lt c.hq
  have hp : (0 : Level) ≠ c.p := ne_of_lt (c.hq.trans c.hp)
  simp [ShortOrderedChart.set, hq, hp]

private theorem stamp_old (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ c.q = q := by
  simp [ShortOrderedChart.set, ne_of_lt c.hp]

private theorem stamp_pivot (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ c.p = p :=
  Function.update_self ..

private theorem stamp_move (c : ShortOrderedChart 2) (q p : Level) (σ : Times) :
    c.set q p σ = Function.update (c.set q q σ) c.p p := by
  simp only [ShortOrderedChart.set, Function.update_idem]

private theorem base_pivot (c : ShortOrderedChart 2) :
    c.p ∈ (jointTree (![c.q],c.p)).forkNodes :=
  (comb_forks _).mpr (Or.inr rfl)

private theorem base_old (c : ShortOrderedChart 2) :
    c.q ∈ (jointTree (![c.q],c.p)).forkNodes := by
  apply (comb_forks _).mpr
  exact Or.inl (by simp [jointPast])

private theorem not_free_old (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) : c.q ∉ R.freeSlots :=
  fun h => freeSlots_disjoint c.panel.fresh hR h (Finset.mem_insert_of_mem (base_old c))

private theorem stamp_fresh (c : ShortOrderedChart 2) {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {u : Level} (hu : u ∈ R.freeSlots) (q p : Level) (σ : Times) :
    c.set q p σ u = σ u := by
  have h := freeSlots_disjoint c.panel.fresh hR hu
  have h0 : u ≠ 0 := fun e => h (e ▸ Finset.mem_insert_self _ _)
  have h1 : u ≠ 1 := fun e => c.panel.route_top hR (e ▸ hu)
  have hq : u ≠ c.q := fun e => not_free_old c hR (e ▸ hu)
  have hp : u ≠ c.p := fun e => h (by rw [e]; exact Finset.mem_insert_of_mem (base_pivot c))
  simp [ShortOrderedChart.set, h0, h1, hq, hp]

private theorem lower_ordered (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (q : Level) (σ : Times) (h : c.legal R q q σ) :
    Deletion.Ordered 0 (R.tree.retimeClocks (c.set q q σ)) := by
  rw [← stamp_zero c q q σ]
  refine route_ordered _ hR h ?_
  rw [joint_retime, stamp_old, stamp_pivot, stamp_zero]
  simp [jointTree, jointPast, comb_cons, comb_empty, scalarPairTree, CompactTree.twig,
    Deletion.Ordered, Deletion.OrderedForest]

private theorem upper_ordered (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) {q p : Level} (hq : 0 < q) (hqp : q < p) (σ : Times)
    (h : c.legal R q p σ) : (R.tree.retimeClocks (c.set q p σ)).orderedForks := by
  refine ((order_route (c.set q p σ) hR).mpr ⟨?_, h⟩).2
  rw [joint_retime, stamp_old, stamp_pivot, stamp_zero]
  simp [jointTree, jointPast, comb_cons, comb_empty, scalarPairTree, CompactTree.twig,
    CompactTree.orderedForks, orderedForest, hq, hqp]

private theorem departure_stamp {e : ShortOrderedFour} {R : ShortOrderedRoute}
    (hR : R ∈ e.c.panels) (f : e.Fork R) {x : ShortOrderedFour.X} (hx : x ∈ f.S.labels) :
    exteriorDeparture 0 f.S x = e.c.q ∨ exteriorDeparture 0 f.S x ∈ R.freeSlots := by
  let u := exteriorDeparture 0 f.S x
  have hu : u ∈ outerSlots f.S := exteriorDeparture_mem_outer f.S 0 x hx
  let U := CompactTree.fork e.c.p (indexedForest f.T)
  have hslots : R.tree.windowForks univ = outerSlots f.S + U.windowForks univ := by
    rw [f.frame.plug, plug_slots]
  have hfork : u ∈ R.tree.forkNodes :=
    ((R.tree.mem_windowForks univ u).mp (hslots ▸ Multiset.mem_add.mpr (Or.inl hu))).2
  have hp : u ≠ e.c.p := by
    intro he
    have hn := f.frame.levels
    rw [hslots, Multiset.nodup_add] at hn
    apply Multiset.disjoint_left.mp hn.2.2 hu
    rw [he]
    exact (U.mem_windowForks univ e.c.p).mpr ⟨Set.mem_univ _, by simp [U, forkNodes]⟩
  rcases (route_has_slot hR u).mp hfork with hf | hb
  · exact Or.inr hf
  · have ho := ((comb_forks u).mp hb).resolve_right hp
    exact Or.inl (by simpa [jointPast] using ho)

private theorem endpoint_eq_moment {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (T : CompactTree (Name O))
    (hT : Deletion.Ordered 0 T) :
    endpointProductMoment D ht id G A T = productMoment D ht G A T := by
  let t := (shapeOf T).1
  let c := (shapeOf T).2
  have he : CompactShape.realize t c = T := realize_shapeOf T
  have ho : clockOrdered 0 t c := Sites.forward 0 T hT
  conv_lhs => rw [← he, endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ ho, mapClocks_id]
  conv_rhs => rw [← he, productMoment, CompactTree.namedEval_realize]
  rfl

private theorem weak_exterior_change {O : Type} {m : ℕ}
    (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {S : Spine (Name O)}
    {B : Fin m → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (hq : Deletion.Ordered 0 (physicalFork S q B)) (hp : (physicalFork S p B).orderedForks)
    (hn : (physicalFork S q B).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    {L : ℝ} (hL : ∀ w, |G w| ≤ L)
    {i j : ℕ} {r s : Fin m} (hrs : r ≠ s) {x y : Name O}
    (hx : OutsideOne S B i r x) (hy : OutsideOne S B j s y) :
    productMoment D ht G {i,j} (physicalFork S p B) -
        productMoment D ht G {i,j} (physicalFork S q B) =
      exteriorBothIncrement D S x y q p (fun ζ => G (old (sideSpin D S ζ))) := by
  have hI := hx.evidence hn
  have hJ := hy.evidence hn
  have hUsed : TwoUsed B markLeft markRight i j r s := ⟨hI.1, hJ.1, hrs⟩
  have hC : Compatible B {i,j} markLeft markRight := by
    intro a ha t ht'
    rcases Finset.mem_insert.mp ha with rfl | ha
    · obtain rfl := Option.some.inj (ht'.symm.trans hI.1)
      exact ⟨hI.2.1, hI.2.2.1⟩
    · obtain rfl := Finset.mem_singleton.mp ha
      obtain rfl := Option.some.inj (ht'.symm.trans hJ.1)
      exact ⟨hJ.2.1, hJ.2.2.1⟩
  have hA : ∀ a ∈ ({i,j} : Labels),
      markLeft a ∈ (physicalFork S q B).labels ∧ markRight a ∈ (physicalFork S q B).labels := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hI.2.2.2
    · obtain rfl := Finset.mem_singleton.mp ha
      exact hJ.2.2.2
  have h₀ := S.ordered_plug_split 0 (.fork q (indexedForest B)) hq
  have h₁ := physical_frame_order S p B hp
  have hClock (v : Level) (hv : v ∈ ({q,p} : Finset Level)) : (physicalFork S v B).forward 0 := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Sites.forward 0 _ hq
    · obtain rfl := Finset.mem_singleton.mp hv
      exact Sites.forward 0 _ (Deletion.from_strict hp)
  have hChild (t : Fin m) : (B t).forward q :=
    Sites.forward q (B t) (weakIndexed_child B q h₀.2.2 t)
  let E := S.labels.toFinset
  have hSide (u v : Name O → Configuration D.N) (hu : ∀ z ∈ E, u z = v z) :
      (G ∘ old) u = (G ∘ old) v := hG u v (fun z hz => hu z (Multiset.mem_toFinset.mpr hz))
  have eij : @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a=b))) i {j}
      = ({i,j} : Finset ℕ) := by
    ext a
    simp
  have hExpand := forkPairValue_active D ht S ((scalarSpineOrdered_iff S 0).mp h₀.1)
    h₀.2.1 hqp B hChild h₁.2.2 hn hClock i j markLeft markRight
    (sitePairPayoff D (physicalFork S q B)) (G ∘ old) E hSide
    (fun _ hz => Multiset.mem_toFinset.mp hz) (by rw [eij]; exact hA) (by rw [eij]; exact hC) hUsed
  dsimp only at hExpand
  rw [eij] at hExpand
  refine (Eq.trans ?_ hExpand).trans (twoValue_eq_exteriorBothIncrement D hN ht S B _ (G ∘ old)
    markLeft markRight i j r s q p x y (fun ζ => hL (old (sideSpin D S ζ)))
    (hx.armDelta D hN ht hqp hp hn) (hy.armDelta D hN ht hqp hp hn))
  apply congrArg (· - productMoment D ht G {i,j} (physicalFork S q B))
  unfold productMoment forkPairValue
  congr 1
  funext z
  apply congrArg (G (old z) * ·)
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [compatible_payoff D hn hA hC p a ha]
  rfl

private def departureWeight {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (c : ShortOrderedChart 2) (z : ShortOrderedZ) (u : Level) : Level → ℝ :=
  if u = c.q then fun _ => 2 * Real.sqrt (d.T z.2)
  else fun t => Real.sqrt (earlierSquareEnvelope d.D (d.u k) t)

private theorem departureWeight_nonneg {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (c : ShortOrderedChart 2) (z : ShortOrderedZ) (u t : Level) :
    0 ≤ departureWeight d k c z u t := by
  unfold departureWeight
  split <;> positivity

private theorem departure_energy {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {k : ℕ} {c : ShortOrderedChart 2} {R : ShortOrderedRoute} (hR : R ∈ c.panels)
    {z : ShortOrderedZ} {σ : Times} {u : Level} (hu : u = c.q ∨ u ∈ R.freeSlots)
    (hN : 2 ≤ d.D.N) (hqp : z.2 ≤ z.1) (hv : 0 < d.u k) (hv₁ : d.u k < 1)
    (hQ : d.u k ≤ (z.2 : ℝ)) (hCDF : d.u k ≤ cdf d.D ((z.2 : ℝ) / 2))
    (hle : c.set z.2 z.2 σ u ≤ z.2) :
    Real.sqrt (∫ w, (terminalIncrement d.D z.2 z.1 w)^2
      ∂Path.branchLaw d.D (c.set z.2 z.2 σ u)) ≤ departureWeight d k c z u (σ u) := by
  by_cases hOld : u = c.q
  · rw [hOld, stamp_old, departureWeight, ite_eq_left rfl]
    have h := Real.sqrt_le_sqrt (terminalIncrement_earlier_thermal d.D hN d.f.ht.1
      (le_refl z.2) hqp)
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num] using h
  · have h := stamp_fresh c hR (hu.resolve_left hOld) z.2 z.2 σ
    rw [h] at hle ⊢
    rw [departureWeight, ite_eq_right hOld]
    exact Real.sqrt_le_sqrt
      (earlierSquareEnvelope_bound d.D hN d.f.ht.1 hle hqp hv hv₁ hQ hCDF)

private theorem clip_side {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {e : ShortOrderedFour} {R : ShortOrderedRoute} (f : e.Fork R) (z : ShortOrderedZ) (τ : Times) :
    SideTest d.D (f.S.retimeClocks τ) (d.G z) := by
  intro u v h
  have hs (b : Bool) : (Sum.inl (some (0 : Fin 1), b) : ShortOrderedFour.X) ∈ f.S.labels := by
    apply f.frame.exterior
    · simp [jointTree, jointPast, comb_labels]
    · simp
    · simp
  have he (b : Bool) : u (.inl (some 0, b)) = v (.inl (some 0, b)) := by
    apply h
    rw [Spine.retime_labels]
    exact hs b
  exact congrArg₂ (centeredPairClipAt d.D d.H z.2) (he false) (he true)

private theorem delta_bound {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) {k : ℕ}
    {e : ShortOrderedFour} {R : ShortOrderedRoute} (hR : R ∈ e.c.panels) (f : e.Fork R)
    {r t : Fin f.m} {x y : ShortOrderedFour.X} (hrt : r ≠ t)
    (hx : OutsideOne f.S f.T e.i r x) (hy : OutsideOne f.S f.T e.j t y)
    (z : ShortOrderedZ) (hz : 0 < z.2) (hqp : z.2 ≤ z.1)
    (hH : 0 ≤ d.H) (hN : 2 ≤ d.D.N) (hv : 0 < d.u k) (hv₁ : d.u k < 1)
    (hQ : d.u k ≤ (z.2 : ℝ)) (hCDF : d.u k ≤ cdf d.D ((z.2 : ℝ) / 2))
    (hK : ∀ σ, |d.coeff e.c R z.2 z.1 σ| ≤ k) (σ : Times) :
    let u := exteriorDeparture 0 f.S x
    let v := exteriorDeparture 0 f.S y
    |d.delta e.c R (Finset.range 2) Prod.fst z σ| ≤
      (2 * (k : ℝ) * d.H) * departureWeight d k e.c z u (σ u) *
        departureWeight d k e.c z v (σ v) := by
  intro u v
  have hnon : 0 ≤ (2 * (k : ℝ) * d.H) * departureWeight d k e.c z u (σ u) *
      departureWeight d k e.c z v (σ v) :=
    mul_nonneg (mul_nonneg (by positivity) (departureWeight_nonneg ..)) (departureWeight_nonneg ..)
  by_cases heq : z.2 = z.1
  · simpa only [ShortOrderedData.delta, ← heq, sub_self, mul_zero, ite_self, abs_zero] using hnon
  have hlt := lt_of_le_of_ne hqp heq
  unfold ShortOrderedData.delta
  split_ifs with hlegal
  · have hlo := lower_ordered e.c hR z.2 σ hlegal.2.1
    have hhi := upper_ordered e.c hR hz hlt σ hlegal.2.2
    let τ := e.c.set z.2 z.2 σ
    let S := f.S.retimeClocks τ
    let B (a : Fin f.m) := (f.T a).retimeClocks τ
    have e₀ : R.tree.retimeClocks τ = physicalFork S z.2 B := by
      have hτ : τ e.c.p = z.2 := stamp_pivot e.c z.2 z.2 σ
      rw [frame_current_retime f.frame, hτ]
    have e₁ : R.tree.retimeClocks (e.c.set z.2 z.1 σ) = physicalFork S z.1 B := by
      rw [stamp_move]
      exact f.frame.single_move (base_pivot e.c) τ z.1
    have hLo : Deletion.Ordered 0 (physicalFork S z.2 B) := e₀ ▸ hlo
    have hHi : (physicalFork S z.1 B).orderedForks := e₁ ▸ hhi
    have hNames : (physicalFork S z.2 B).labels.Nodup := by
      rw [← e₀, CompactTree.retime_labels]
      exact f.frame.names
    have hSide := clip_side d f z τ
    have hClip (w : JointName 1 → Configuration d.D.N) : |d.G z w| ≤ 2 * d.H :=
      centeredPairClipAt_bound d.D hH z.2 _ _
    have hChange := weak_exterior_change d.D hN d.f.ht.1 hqp hLo hHi hNames
      (d.G z) hSide hClip hrt (hx.retime τ) (hy.retime τ)
    have hOrd := (clockOrdered_plug S 0 (.fork z.2 (indexedForest B))).mp (Sites.forward 0 _ hLo)
    have hX : exteriorDeparture 0 S x = τ u := exteriorDeparture_retime f.S τ 0 0 x hx.exterior
    have hY : exteriorDeparture 0 S y = τ v := exteriorDeparture_retime f.S τ 0 0 y hy.exterior
    have hxq : τ u ≤ z.2 :=
      hX ▸ (exteriorDeparture_le_cut S hOrd.1 x).trans hOrd.2.2.1
    have hyq : τ v ≤ z.2 :=
      hY ▸ (exteriorDeparture_le_cut S hOrd.1 y).trans hOrd.2.2.1
    have hPrice := exteriorBothIncrement_price d.D hN d.f.ht.1 S hOrd.2.1 0 x y
      ((hx.retime τ).exterior_unique hNames) ((hy.retime τ).exterior_unique hNames) z.2 z.1
      (fun ζ => d.G z (old (sideSpin d.D S ζ))) (show 0 ≤ 2 * d.H by positivity)
      (fun ζ => hClip (old (sideSpin d.D S ζ)))
    rw [hX, hY] at hPrice
    have hBound (p : Level) :
        d.phys e.c R (Finset.range 2) (d.clipIns (Finset.range 2).card) z.2 p σ =
          endpointProductMoment d.D d.f.ht.1 id (d.G z) {e.i,e.j}
            (R.tree.retimeClocks (e.c.set z.2 p σ)) := by
      have hφ : d.clipIns (Finset.range 2).card = id := by
        rw [Finset.card_range]
        rfl
      rw [ShortOrderedData.phys, hφ, e.pool]
    have hphys :
        |d.phys e.c R (Finset.range 2) (d.clipIns (Finset.range 2).card) z.2 z.2 σ -
          d.phys e.c R (Finset.range 2) (d.clipIns (Finset.range 2).card) z.2 z.1 σ| ≤
        (2 * d.H) * departureWeight d k e.c z u (σ u) * departureWeight d k e.c z v (σ v) := by
      rw [hBound, hBound, show R.tree.retimeClocks (e.c.set z.2 z.2 σ) = _ from e₀, e₁,
        endpoint_eq_moment _ _ _ _ _ hLo, endpoint_eq_moment _ _ _ _ _ (Deletion.from_strict hHi),
        abs_sub_comm, hChange]
      have hb₁ := departure_energy d hR (σ := σ) (departure_stamp hR f hx.exterior)
        hN hqp hv hv₁ hQ hCDF hxq
      have hb₂ := departure_energy d hR (σ := σ) (departure_stamp hR f hy.exterior)
        hN hqp hv hv₁ hQ hCDF hyq
      exact hPrice.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by positivity)) hb₂
        (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (departureWeight_nonneg ..)))
    rw [abs_mul]
    exact (mul_le_mul (hK σ) hphys (abs_nonneg _) (Nat.cast_nonneg k)).trans_eq (by ring)
  · simpa only [abs_zero] using hnon

private def slotWeight (ν : Measure Level) (g : Level → ℝ) (u : Level)
    (xs : List Level) (σ : Times) : ℝ :=
  if u ∈ xs then ∫ r, g r ∂ν else g (σ u)

private theorem slotWeight_nonneg (ν : Measure Level) {g : Level → ℝ} (hg : ∀ r, 0 ≤ g r)
    (u : Level) (xs : List Level) (σ : Times) : 0 ≤ slotWeight ν g u xs σ := by
  unfold slotWeight
  split
  · exact integral_nonneg hg
  · exact hg _

private theorem slotWeight_cons_ne (ν : Measure Level) (g : Level → ℝ) {u v : Level}
    (huv : u ≠ v) (xs : List Level) (σ : Times) :
    slotWeight ν g u (v :: xs) σ = slotWeight ν g u xs σ := by
  simp [slotWeight, huv]

private theorem slotWeight_update_ne (ν : Measure Level) (g : Level → ℝ) {u v : Level}
    (huv : u ≠ v) (xs : List Level) (σ : Times) (r : Level) :
    slotWeight ν g u xs (Function.update σ v r) = slotWeight ν g u xs σ := by
  simp [slotWeight, Function.update_of_ne huv]

private theorem abs_integral_mul_bound (ν : Measure Level) {F g : Level → ℝ}
    (hg : Integrable g ν) (C : ℝ) (hF : ∀ r, |F r| ≤ C * g r) :
    |∫ r, F r ∂ν| ≤ C * ∫ r, g r ∂ν := by
  have h := norm_integral_le_of_norm_le (hg.const_mul C)
    (ae_of_all ν fun r => by rw [Real.norm_eq_abs]; exact hF r)
  simpa only [Real.norm_eq_abs, integral_const_mul] using h

private theorem integrate_two_weights (ν : Measure Level) [IsFiniteMeasure ν]
    (hν : ν.real univ ≤ 1) {u v : Level} (huv : u ≠ v)
    {g h : Level → ℝ} (hg : Integrable g ν) (hh : Integrable h ν)
    (hg₀ : ∀ r, 0 ≤ g r) (hh₀ : ∀ r, 0 ≤ h r)
    {C : ℝ} (hC : 0 ≤ C) {F : Times → ℝ} (hF : ∀ σ, |F σ| ≤ C * g (σ u) * h (σ v)) :
    ∀ (xs : List Level), xs.Nodup → ∀ σ : Times,
      |integrateSlots ν F xs σ| ≤ C * slotWeight ν g u xs σ * slotWeight ν h v xs σ := by
  intro xs
  induction xs with
  | nil =>
    intro _ σ
    simpa [integrateSlots, slotWeight] using hF σ
  | cons w ws ih =>
    intro hnd σ
    obtain ⟨hnot, hws⟩ := List.nodup_cons.mp hnd
    rw [integrateSlots]
    by_cases hwu : w = u
    · subst w
      have hG (r : Level) :
          |integrateSlots ν F ws (Function.update σ u r)| ≤ (C * slotWeight ν h v ws σ) * g r := by
        have h' := ih hws (Function.update σ u r)
        rw [slotWeight_update_ne ν h huv.symm, slotWeight, ite_eq_right hnot,
          Function.update_self, mul_right_comm] at h'
        exact h'
      rw [slotWeight_cons_ne ν h huv.symm,
        show slotWeight ν g u (u :: ws) σ = ∫ r, g r ∂ν by simp [slotWeight]]
      exact (abs_integral_mul_bound ν hg _ hG).trans_eq (mul_right_comm _ _ _)
    · by_cases hwv : w = v
      · subst w
        have hG (r : Level) :
            |integrateSlots ν F ws (Function.update σ v r)| ≤ (C * slotWeight ν g u ws σ) * h r := by
          have h' := ih hws (Function.update σ v r)
          rw [slotWeight_update_ne ν g huv,
            show slotWeight ν h v ws (Function.update σ v r) = h r by simp [slotWeight, hnot]] at h'
          exact h'
        rw [slotWeight_cons_ne ν g huv,
          show slotWeight ν h v (v :: ws) σ = ∫ r, h r ∂ν by simp [slotWeight]]
        exact abs_integral_mul_bound ν hh _ hG
      · let D := C * slotWeight ν g u ws σ * slotWeight ν h v ws σ
        have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC (slotWeight_nonneg ν hg₀ ..))
          (slotWeight_nonneg ν hh₀ ..)
        have hG (r : Level) : ‖integrateSlots ν F ws (Function.update σ w r)‖ ≤ D := by
          rw [Real.norm_eq_abs]
          have h' := ih hws (Function.update σ w r)
          rwa [slotWeight_update_ne ν g (Ne.symm hwu), slotWeight_update_ne ν h (Ne.symm hwv)] at h'
        have h' := norm_integral_le_of_norm_le_const (ae_of_all ν hG)
        rw [Real.norm_eq_abs] at h'
        rw [slotWeight_cons_ne ν g (Ne.symm hwu), slotWeight_cons_ne ν h (Ne.symm hwv)]
        exact h'.trans (mul_le_of_le_one_right hD hν)

private theorem free_mass (D : Trial) : (freeMeasure D).real univ ≤ 1 := by
  rw [measureReal_def, freeMeasure, parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private theorem weight_integrable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    [IsFiniteMeasure d.ν] {k : ℕ} (hgood : d.Good k)
    (c : ShortOrderedChart 2) (z : ShortOrderedZ) (u : Level) :
    Integrable (departureWeight d k c z u) d.ν := by
  by_cases hu : u = c.q
  · simpa only [departureWeight, ite_eq_left hu] using
      (integrable_const (μ := d.ν) (2 * Real.sqrt (d.T z.2)))
  · simpa only [departureWeight, ite_eq_right hu] using hgood.tail.earlier.1

private theorem fresh_weight_le {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {k : ℕ} (hgood : d.Good k) (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (z : ShortOrderedZ) {u : Level} (hu : u ∈ R.freeSlots) :
    slotWeight d.ν (departureWeight d k c z u) u R.freeSlots id ≤ d.J k := by
  have hne : u ≠ c.q := fun e => not_free_old c hR (e ▸ hu)
  simpa only [slotWeight, ite_eq_left hu, departureWeight, ite_eq_right hne] using hgood.tail.earlier.2

private theorem old_weight_eq {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (c : ShortOrderedChart 2) {R : ShortOrderedRoute}
    (hR : R ∈ c.panels) (z : ShortOrderedZ) :
    slotWeight d.ν (departureWeight d k c z c.q) c.q R.freeSlots id = 2 * Real.sqrt (d.T z.2) := by
  simp [slotWeight, not_free_old c hR, departureWeight]

private theorem integrate_one_old {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {F g : Z → ℝ}
    {C J : ℝ} (hC : 0 ≤ C) (hJ : 0 ≤ J) (hg : Integrable g μ) (hInt : (∫ z, g z ∂μ) ≤ J)
    (hF : ∀ᵐ z ∂μ, |F z| ≤ C * (2 * g z) * J) :
    listAbs μ F ≤ 2 * C * J^2 := by
  have hF' : ∀ᵐ z ∂μ, |F z| ≤ (2 * C * J) * g z :=
    hF.mono fun z hz => hz.trans_eq (by ring)
  unfold listAbs
  calc
    _ ≤ ∫ z, (2 * C * J) * g z ∂μ :=
      integral_mono_of_nonneg (ae_of_all μ fun z => abs_nonneg (F z)) (hg.const_mul _) hF'
    _ = (2 * C * J) * ∫ z, g z ∂μ := integral_const_mul _ _
    _ ≤ (2 * C * J) * J := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = _ := by ring

private theorem integrate_two_fresh {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {F : Z → ℝ} {C J : ℝ} (hμ : μ.real univ ≤ 2)
    (hC : 0 ≤ C) (hF : ∀ᵐ z ∂μ, |F z| ≤ C * J * J) :
    listAbs μ F ≤ 2 * C * J^2 := by
  unfold listAbs
  calc
    _ ≤ ∫ _ : Z, C * J * J ∂μ :=
      integral_mono_of_nonneg (ae_of_all μ fun z => abs_nonneg (F z)) (integrable_const _) hF
    _ = μ.real univ * (C * J * J) := by rw [integral_const, smul_eq_mul]
    _ ≤ 2 * (C * J * J) := mul_le_mul_of_nonneg_right hμ (by rw [mul_assoc, ← pow_two]; positivity)
    _ = _ := by ring

private theorem fits_budget {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    {k : ℕ} (hk : (4 : ℝ) ≤ k) (hH : 0 ≤ d.H) :
    2 * (2 * (k : ℝ) * d.H) * (d.J k)^2 ≤ d.paid k := by
  have hL : 1 ≤ d.L := by
    change 1 ≤ 1 + Real.log d.x.A
    linarith [Real.log_nonneg d.x.one]
  have hkW : (k : ℝ) ≤ d.W k := le_mul_of_one_le_right (Nat.cast_nonneg _) hL
  have hW : 0 ≤ d.W k := (Nat.cast_nonneg k).trans hkW
  have h4W := hk.trans hkW
  have hpow : 4 * (k : ℝ) ≤ (d.W k)^10 := by
    calc
      _ ≤ d.W k * d.W k := mul_le_mul h4W hkW (Nat.cast_nonneg _) hW
      _ = (d.W k)^2 := (pow_two _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hM : 0 ≤ d.x.M := (Energy.clockMass_pos d.D d.f.ht.1).le
  have hP : 0 ≤ d.P k := div_nonneg (pow_nonneg hW _) hM
  have hExtra : 0 ≤ d.H^2 * (ell d.D.N)^100 / (d.x.M * d.D.s) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Even.pow_nonneg ⟨50, by norm_num⟩ _))
      (mul_nonneg hM d.D.floorRange.1.le)
  calc
    _ = (4 * (k : ℝ)) * (d.H * (d.J k)^2) := by ring
    _ ≤ (d.W k)^10 * (d.H * (d.J k)^2) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg hH (sq_nonneg _))
    _ ≤ d.paid k := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hW _)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) hH).trans
        (le_add_of_nonneg_right hExtra)

public theorem ShortOrderedSeparate : SKSharp.ShortOrderedSeparateStatement := by
  intro s n d k hgood hpan hscalar e R hR f hsep
  obtain ⟨r, t, hrt, x, y, hx, hy, hxy⟩ := hsep
  let u := exteriorDeparture 0 f.S x
  let v := exteriorDeparture 0 f.S y
  have huv : u ≠ v := hxy
  have hu : u = e.c.q ∨ u ∈ R.freeSlots := departure_stamp hR.1 f hx.exterior
  have hv : v = e.c.q ∨ v ∈ R.freeSlots := departure_stamp hR.1 f hy.exterior
  have : IsFiniteMeasure d.ν := freeMeasure_finite_reserve d.D
  have : IsFiniteMeasure d.χ := hgood.geom.finite
  have hnd := freeSlots_unique e.c.panel.fresh hR.1
  have hac : d.χ.AbsolutelyContinuous d.π :=
    Measure.absolutelyContinuous_of_le d.pair.history.dominated
  have hord : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 :=
    (Filter.Eventually.filter_mono hac.ae_le d.pair.actual.pair).mono fun _ hz => hz.1.le
  have hbtw : d.between Prod.fst := ⟨measurable_fst, hord.mono fun _ hz => ⟨hz, le_rfl⟩⟩
  have hiso : ShortOrderedData.isolates (Finset.range 2).card (Finset.range 2) e.c R := by
    refine ⟨by simp, hR.1, subset_rfl, ⟨0, by simp⟩, rfl, hR.2.1, fun h => absurd h (by simp)⟩
  have hraw : Integrable (d.raw e R) d.χ := (hpan e.c R _ hiso Prod.fst hbtw).2.1
  refine ⟨hraw, ?_⟩
  have hk : (4 : ℝ) ≤ k := by
    exact_mod_cast (show 4 ≤ k from le_trans (by decide) hgood.geom.large)
  have hk₀ : 0 < (k : ℝ) := by linarith
  have hk₁ : 1 < (k : ℝ) := by linarith
  have hH : 0 ≤ d.H :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (by linarith [d.x.one]) _)
  have hN : 2 ≤ d.D.N := by
    rw [show d.D.N = d.f.m + 1 from d.f.size]
    have := d.f.hm
    omega
  have hv₀ : 0 < d.u k := div_pos (Geometry.bandValue_pos d.D d.x.i) hk₀
  have hband : d.x.v ≤ 1 := d.x.band
  have hv₁ : d.u k < 1 := (div_lt_iff₀ hk₀).2 (by simpa only [one_mul] using hband.trans_lt hk₁)
  have hJ : 0 ≤ d.J k :=
    (integral_nonneg fun _ => Real.sqrt_nonneg _).trans hgood.tail.earlier.2
  have hχ : d.χ.real univ ≤ 2 :=
    hgood.geom.small.trans (mul_le_of_le_one_right (by norm_num) hband)
  have hdom : d.χ.map Prod.snd ≤ d.x.η := hgood.geom.dom false
  have hcη : ∀ᵐ q : Level ∂d.x.η, 0 < q ∧ d.u k ≤ (q : ℝ) ∧ d.u k ≤ cdf d.D ((q : ℝ) / 2) :=
    hgood.geom.carrier.mono fun _ hz => ⟨hz.1.1.1, hz.2.2.1, hz.2.2.2.1⟩
  have hcarrier : ∀ᵐ z ∂d.χ, 0 < z.2 ∧ d.u k ≤ (z.2 : ℝ) ∧ d.u k ≤ cdf d.D ((z.2 : ℝ) / 2) :=
    ae_of_ae_map measurable_snd.aemeasurable (ae_mono hdom hcη)
  have hcoeff := hscalar e.c (by simp) R hR.1
  let C := 2 * (k : ℝ) * d.H
  have hC : 0 ≤ C := mul_nonneg (by positivity) hH
  have hpoint : ∀ᵐ z ∂d.χ, |d.raw e R z| ≤
      C * slotWeight d.ν (departureWeight d k e.c z u) u R.freeSlots id *
        slotWeight d.ν (departureWeight d k e.c z v) v R.freeSlots id := by
    filter_upwards [hord, hcarrier, hcoeff] with z hz hc hb
    exact integrate_two_weights d.ν (free_mass d.D) huv
      (weight_integrable d hgood e.c z u) (weight_integrable d hgood e.c z v)
      (departureWeight_nonneg d k e.c z u) (departureWeight_nonneg d k e.c z v) hC
      (delta_bound d hR.1 f hrt hx hy z hc.1 hz hH hN hv₀ hv₁ hc.2.1 hc.2.2
        (fun σ => (hb z.1 ⟨hz, le_rfl⟩ σ).1)) R.freeSlots hnd id
  have hT : Integrable (fun z : ShortOrderedZ => Real.sqrt (d.T z.2)) d.χ :=
    (hgood.bounds.therm false).2.1
  have hTInt : (∫ z : ShortOrderedZ, Real.sqrt (d.T z.2) ∂d.χ) ≤ d.J k := by
    have h := (hgood.bounds.therm false).2.2
    change listAbs d.χ (fun z => Real.sqrt (d.T z.2)) ≤ d.J k at h
    simpa only [listAbs, abs_of_nonneg (Real.sqrt_nonneg _)] using h
  suffices h : listAbs d.χ (d.raw e R) ≤ 2 * C * (d.J k)^2 by
    exact h.trans (fits_budget d hk hH)
  rcases hu with hu | hu
  · have hv' := hv.resolve_left (fun h => huv (hu.trans h.symm))
    refine integrate_one_old hC hJ hT hTInt (hpoint.mono fun z hz => ?_)
    rw [hu, old_weight_eq d k e.c hR.1 z] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (fresh_weight_le d hgood e.c hR.1 z hv')
      (mul_nonneg hC (by positivity)))
  · rcases hv with hv | hv
    · refine integrate_one_old hC hJ hT hTInt (hpoint.mono fun z hz => ?_)
      rw [hv, old_weight_eq d k e.c hR.1 z] at hz
      exact (hz.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (fresh_weight_le d hgood e.c hR.1 z hu) hC)
        (by positivity))).trans_eq (mul_right_comm _ _ _)
    · refine integrate_two_fresh hχ hC (hpoint.mono fun z hz => ?_)
      exact hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (fresh_weight_le d hgood e.c hR.1 z hu) hC) (fresh_weight_le d hgood e.c hR.1 z hv)
        (slotWeight_nonneg d.ν (departureWeight_nonneg d k e.c z v) ..) (mul_nonneg hC hJ))

end
end SKSharp.Short.Proofs
