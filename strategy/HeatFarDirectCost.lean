module
public import HeatFarNormal
public import HeatFarFourth

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Moving.Majorant
noncomputable section

variable {Y I : Type*} [MeasurableSpace Y] {χ : Measure Y}

theorem finsetPrice (s : Finset I) (F : I → Y → ℝ) {C : ℝ} (h : ∀ i∈s, Majorant χ (F i) C) :
    Majorant χ (fun y => ∑ i∈s,F i y) ((s.card:ℝ)*C) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact ⟨fun _ => 0,integrable_zero _ _ _,by simp,.of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end
end SKSharp.Moving.Majorant

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

variable {X : Type} (D : Trial)

theorem projectedLocal_nonneg (t : Level) (w : ℝ) (m : ℕ) (u : Option Level) :
    0 ≤ᵐ[law D] projectedLocal D t w m u := by
  have h : 0≤ᵐ[law D] oneLeaf D t w m := .of_forall (oneLeaf_nonneg D t w m)
  cases u with
  | none => exact h
  | some u => exact condExp_nonneg h

theorem projectedLocal_readout (b : Budget) (t p : Level) (u : Option Level)
    (hu : ∀ z∈u, Moving.eligible b t p z) :
    Readout D b t p (projectedLocal D t b.w (b.j+1) u) := by
  cases u with
  | none => exact .inl .rfl
  | some u => exact .inr ⟨u,hu u (Option.mem_some_self u),.rfl⟩

structure FarChart (T : CompactTree X) (a b x y : X) (t q : Level) : Prop where
  reduced : T.Reduced
  clock : clockOrdered 0 (shapeOf T).1 (shapeOf T).2
  distinct : T.labels.Nodup
  labels : T.labels=x ::ₘ y ::ₘ a ::ₘ b ::ₘ 0
  localSplit : ¬T.shareLeaf a b
  fixedSplit : ¬T.shareLeaf x y
  t_level : T.sharedLevel a b=t
  q_level : T.sharedLevel x y=q
  ne : t≠q

variable {Y : Type*} [MeasurableSpace Y] {χ : Measure Y} [IsFiniteMeasure χ]

set_option backward.isDefEq.respectTransparency false in

theorem farPair_price {t : Y → Level} {b : Budget} (d : b.Valid D χ t) {u : ℝ} (hu : 0<u)
    (p : Finset Level) (q : Level) (j : ℕ) (T : Y → CompactTree X) {a c x y : X} (M : Finset X)
    (ha : a∈M) (hc : c∈M) (hx : x∈M) (hy : y∈M)
    (hT : ∀ᵐ z ∂χ, FarChart (T z) a c x y (t z) q ∧ (∀ k∈M, (T z).labels.count k=1) ∧
      ∀ s∈(T z).forkNodes, ∃ r∈insert 0 p, Moving.eligible b (t z) r s) :
    Majorant χ
      (fun z => namedTrialEndpoint D d.localEstimates.ht M (productPairPayoff D (t z) q b.w (b.j+1) j a c x y M) (T z))
      (((insert 0 p).card:ℝ)*(primary b u*(∫ z, |centeredOverlap D q z|^j ∂replicaLaw D q)+secondary b u*(2:ℝ)^j)) := by
  let A := insert (0:Level) p
  let F (z : Y) := namedTrialEndpoint D d.localEstimates.ht M
    (productPairPayoff D (t z) q b.w (b.j+1) j a c x y M) (T z)
  let G (z : Y) (v : Option Level) := projectedLocal D (t z) b.w (b.j+1) v
  let H := fixedPairPower D q j
  let Good (z : Y) (v : Option Level) := (∀ s∈v, s∈(T z).forkNodes) ∧ F z=(∫ ω, G z v ω*H ω ∂law D)
  let sel (z : Y) : Option Level := if h : ∃ v, Good z v then Classical.choose h else none
  have hGood : ∀ᵐ z ∂χ, Good z (sel z) := by
    filter_upwards [hT] with z hz
    let C := hz.1
    have hne : (T z).sharedLevel a c ≠ (T z).sharedLevel x y := by rw [C.t_level,C.q_level]; exact C.ne
    have h := farPair_readout D d.localEstimates.hN d.localEstimates.ht (T z) C.reduced C.clock C.distinct C.labels
      C.localSplit C.fixedSplit hne b.w (b.j+1) j M ha hc hx hy hz.2.1
    have hex : ∃ v, Good z v := by simpa only [Good,F,G,H,C.t_level,C.q_level] using h
    simp only [sel,dite_eq_left hex]
    exact Classical.choose_spec hex
  let F_r (r : Level) (z : Y) :=
    if (∀ s∈sel z, Moving.eligible b (t z) r s) then G z (sel z) else G z none
  have hF (r : Level) (z : Y) : Readout D b (t z) r (F_r r z) := by
    unfold F_r
    split
    · exact projectedLocal_readout D b (t z) r (sel z) ‹_›
    · exact .inl .rfl
  have hPos (r : Level) (z : Y) : 0≤∫ ω, F_r r z ω*H ω ∂law D := by
    unfold F_r
    split <;> apply integral_nonneg_of_ae <;>
      exact (projectedLocal_nonneg D (t z) b.w (b.j+1) _).mono fun ω hω => mul_nonneg hω (oneLeaf_nonneg D q 1 j ω)
  have hPrice (r : Level) (_ : r∈A) := fixedPairPower_majorant d hu q r j (F_r r) (.of_forall (hF r))
  refine (Majorant.finsetPrice A (fun r z => ∫ ω, F_r r z ω*H ω ∂law D) hPrice).mono ?_
  filter_upwards [hT,hGood] with z hz hgood
  have hcover : ∃ r∈A, (∀ s∈sel z, Moving.eligible b (t z) r s) := by
    cases hv : sel z with
    | none => exact ⟨0,Finset.mem_insert_self ..,by simp⟩
    | some s =>
      obtain ⟨r,hr,he⟩ := hz.2.2 s (hgood.1 s (by rw [hv]; exact Option.mem_some_self s))
      exact ⟨r,hr,fun v hv' => (Option.mem_some.mp hv') ▸ he⟩
  obtain ⟨r,hr,he⟩ := hcover
  change F z≤∑ p∈A, ∫ ω, F_r p z ω*H ω ∂law D
  rw [hgood.2]
  exact (show (∫ ω, G z (sel z) ω*H ω ∂law D) = ∫ ω, F_r r z ω*H ω ∂law D by simp only [F_r,ite_eq_left he]).le.trans
    (Finset.single_le_sum (fun q _ => hPos q z) hr)

end
end SKSharp.Heat.Spine
