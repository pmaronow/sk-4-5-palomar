module
public import UQMixedFrame
public import HeatTwoPhysical

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity
open MarkedNames
open scoped Classical InnerProductSpace

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {O : Type} {k : ℕ}

structure OutsideOne (S : Spine (Name O)) (T : Fin k → CompactTree (Name O))
    (i : ℕ) (r : Fin k) (x : Name O) : Prop where
  exterior : x ∈ S.labels
  arms : (markLeft i = x ∧ markRight i ∈ (T r).labels) ∨
    (markRight i = x ∧ markLeft i ∈ (T r).labels)

theorem OutsideOne.inactive {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)}
    {q : Level} (hn : (physicalFork S q T).labels.Nodup) {i : ℕ} {r : Fin k} {x : Name O}
    (h : OutsideOne S T i r x) : activeChild T x = none := by
  apply (activeChild_none T x).mpr
  rw [Spine.plug_labels, Multiset.nodup_add] at hn
  exact fun hx => Multiset.disjoint_left.mp hn.2.2 h.exterior
    (show x ∈ (.fork q (indexedForest T) : CompactTree (Name O)).labels from hx)

theorem OutsideOne.evidence {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)}
    {q : Level} (hn : (physicalFork S q T).labels.Nodup) {i : ℕ} {r : Fin k} {x : Name O}
    (h : OutsideOne S T i r x) :
    pairChild T (markLeft i) (markRight i) = some r ∧
      (activeChild T (markLeft i) = none ∨ activeChild T (markLeft i) = some r) ∧
      (activeChild T (markRight i) = none ∨ activeChild T (markRight i) = some r) ∧
      markLeft i ∈ (physicalFork S q T).labels ∧ markRight i ∈ (physicalFork S q T).labels := by
  have hFork := forest_nodup hn
  have hX := h.inactive hn
  have hxglob : x ∈ (physicalFork S q T).labels := by
    rw [Spine.plug_labels]
    exact Multiset.mem_add.mpr (Or.inl h.exterior)
  have hOn (y : Name O) (hy : y ∈ (T r).labels) : y ∈ (physicalFork S q T).labels :=
    S.mem_plug _ ((mem_indexedForest_labels T y).mpr ⟨r,hy⟩)
  rcases h.arms with ⟨hl,hr⟩|⟨hr,hl⟩
  · rw [hl]
    have hR := (activeChild_some T hFork _ _).mpr hr
    exact ⟨by rw [pairChild,hX,hR],Or.inl hX,Or.inr hR,hxglob,hOn _ hr⟩
  · rw [hr]
    have hL := (activeChild_some T hFork _ _).mpr hl
    exact ⟨by rw [pairChild,hL],Or.inr hL,Or.inl hX,hOn _ hl,hxglob⟩

theorem OutsideOne.exterior_unique {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)}
    {q : Level} (hn : (physicalFork S q T).labels.Nodup) {i : ℕ} {r : Fin k} {x : Name O}
    (h : OutsideOne S T i r x) : @Multiset.count (Name O) (Classical.decEq _) x S.labels = 1 := by
  let _ : DecidableEq (Name O) := Classical.decEq _
  rw [Spine.plug_labels,Multiset.nodup_add] at hn
  have h₁ := Multiset.nodup_iff_count_le_one.mp hn.1 x
  have h₂ := Multiset.count_pos.mpr h.exterior
  omega

theorem OutsideOne.armDelta (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (ho : (physicalFork S p T).orderedForks) (hn : (physicalFork S q T).labels.Nodup)
    {i : ℕ} {r : Fin k} {x : Name O} (h : OutsideOne S T i r x) (ζ : SideOutcome D.N S) :
    armDelta D S T r (markLeft i) (markRight i) (sitePairPayoff D (physicalFork S q T) i) ζ q p
      =ᵐ[physicalLaw D] fun ω => terminalIncrement D q p (ω,sideSpin D S ζ x) := by
  let _ : DecidableEq (Name O) := Classical.decEq _
  let W := (.fork q (indexedForest T) : CompactTree (Name O))
  let c := expectedSelfOverlap D ((S.plug W).sharedLevel (markLeft i) (markRight i))
  have hT := (physical_frame_order S p T ho).2.2 r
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

theorem productMoment_mixed (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (ho : (physicalFork S q T).orderedForks) (ho' : (physicalFork S p T).orderedForks)
    (hn : (physicalFork S q T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    {L : ℝ} (hL : ∀ ζ, |G ζ| ≤ L)
    {i j : ℕ} {r s : Fin k} (hrs : r ≠ s)
    {x : Name O} (he : OutsideOne S T i r x) (hl : Inside T j s) :
    productMoment D hρ G {i,j} (physicalFork S p T) - productMoment D hρ G {i,j} (physicalFork S q T) =
      mixedArmPairing D hN hρ (exteriorDeparture 0 S x) q p
        (sideExteriorWeight D S x (fun ζ => G (old (sideSpin D S ζ)))) (internalTime (T s) j) := by
  have hFork := forest_nodup hn
  have hSide := ((clockOrdered_plug S 0 _).mp
    (Sites.forward 0 (physicalFork S q T) (Deletion.from_strict ho))).2.1
  have hI := he.evidence hn
  have hUsed : TwoUsed T markLeft markRight i j r s := ⟨hI.1,hl.child hFork,hrs⟩
  have hC : Compatible T {i,j} markLeft markRight := by
    intro m hm t ht
    rcases Finset.mem_insert.mp hm with rfl|hm
    · obtain rfl := Option.some.inj (ht.symm.trans hI.1)
      exact ⟨hI.2.1,hI.2.2.1⟩
    · obtain rfl := Finset.mem_singleton.mp hm
      obtain rfl := Option.some.inj (ht.symm.trans (hl.child hFork))
      exact ⟨Or.inr ((activeChild_some T hFork _ _).mpr hl.first),
        Or.inr ((activeChild_some T hFork _ _).mpr hl.second)⟩
  have hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S q T).labels ∧
      markRight m∈(physicalFork S q T).labels := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact hI.2.2.2
    · obtain rfl := Finset.mem_singleton.mp hm
      exact ⟨S.mem_plug _ ((mem_indexedForest_labels T _).mpr ⟨s,hl.first⟩),
        S.mem_plug _ ((mem_indexedForest_labels T _).mpr ⟨s,hl.second⟩)⟩
  rw [productMoment_compatible D hρ hqp ho ho' hn G hG hA hC hUsed]
  exact twoValue_eq_mixedArmPairing D hN hρ S hSide 0 T _ (G ∘ old)
    markLeft markRight i j r s q p (internalTime (T s) j) x (he.exterior_unique hn)
    (fun ζ => hL (old (sideSpin D S ζ))) (he.armDelta D hN hρ hqp ho' hn)
    (inside_forecast D hN hρ hqp ho' hn hl)

end
end SKSharp.Heat.Sites
