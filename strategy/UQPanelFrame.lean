module
public import UQBothExteriorSites
public import HeatTwoCombPrice
public import HeatTwoPanelResidualPoint

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Multiset SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.UpperFlank SKSharp.Scalar SKSharp.Moving SKSharp.Heat.Cubic
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree SKSharp.Heat.Spine SKSharp.Heat.Placement
open SKSharp.Thermal SKSharp.Cavity MarkedNames
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {O : Type} {k n : ℕ}
  {S : Spine (Name O)} {T : Fin k → CompactTree (Name O)} {a b : Name O}
  {A : CompactTree (Name O)} {R : Route (Name O)} {i j : ℕ} {r s : Fin k} {x y : Name O}
  {p p' : Level}

theorem OutsideOne.retime (h : OutsideOne S T i r x) (τ : Times) :
    OutsideOne (S.retimeClocks τ) (fun m => (T m).retimeClocks τ) i r x := by
  exact ⟨by rw [Spine.retime_labels]; exact h.exterior,by simpa only [CompactTree.retime_labels] using h.arms⟩

theorem Inside.retime (h : Inside T i r) (τ : Times) :
    Inside (fun m => (T m).retimeClocks τ) i r :=
  ⟨by rw [CompactTree.retime_labels]; exact h.first,by rw [CompactTree.retime_labels]; exact h.second,
    h.distinct,fun e => h.split ((retime_shareLeaf τ _ _ _).mp e)⟩

theorem exteriorDeparture_retime {X : Type} (S : Spine X) (τ : Times) (a b : Level)
    (x : X) (hx : x ∈ S.labels) :
    exteriorDeparture b (S.retimeClocks τ) x = τ (exteriorDeparture a S x) := by
  induction S generalizing a b with
  | hole => simp [Spine.labels] at hx
  | fork z l S r ih =>
    simp only [Spine.retimeClocks,exteriorDeparture,CompactForest.retime_labels]
    by_cases h : x ∈ forestLabels l ∨ x ∈ forestLabels r
    · rw [ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h]
      apply ih
      simp only [Spine.labels,Multiset.mem_add] at hx
      rcases hx with (hx|hx)|hx
      · exact (h (Or.inl hx)).elim
      · exact hx
      · exact (h (Or.inr hx)).elim

theorem frame_current_retime (hf : Frame R.tree p A a b S T) (σ : Times) :
    R.tree.retimeClocks σ = physicalFork (S.retimeClocks σ) (σ p) (fun m => (T m).retimeClocks σ) := by
  rw [hf.plug,Spine.retime_plug,CompactTree.retimeClocks,retime_indexedForest]

def commonPairCoefficient (D : Trial) (Q : CompactRow n) (a₀ b₀ : O)
    (R : Route (Name O)) (i j : ℕ) (p p' : Level) (σ : Times) : ℝ :=
  let τ := Function.update σ p p'
  if StrictAt 0 (R.tree.retimeClocks σ) ∧ StrictAt 0 (R.tree.retimeClocks τ) then
    panelCoefficient D Q a₀ b₀ {i,j} R τ else 0

theorem commonPairCoefficient_measurable (D : Trial) (Q : CompactRow n) (a₀ b₀ : O)
    (R : Route (Name O)) (i j : ℕ) (p p' : Level) :
    Measurable (commonPairCoefficient D Q a₀ b₀ R i j p p') := by
  let f (σ : Times) := Function.update σ p p'
  have hf : Measurable f := (measurable_update' (a := p)).comp (measurable_id.prodMk measurable_const)
  exact Measurable.ite ((measurableSet_strict_zero R.tree).inter
    ((measurableSet_strict_zero R.tree).preimage hf))
    ((panelCoefficient_measurable D Q a₀ b₀ {i,j} R).comp hf) measurable_const

theorem commonPairCoefficient_abs_le (D : Trial) (Q : CompactRow n) (a₀ b₀ : O)
    (R : Route (Name O)) (i j : ℕ) (p p' : Level)
    {K : ℝ} (hK : 0 ≤ K) (hBound : ∀ σ, |panelCoefficient D Q a₀ b₀ {i,j} R σ| ≤ K)
    (σ : Times) :
    |commonPairCoefficient D Q a₀ b₀ R i j p p' σ| ≤ K := by
  unfold commonPairCoefficient
  dsimp only
  split
  · exact hBound _
  · simpa only [abs_zero] using hK

theorem pairMovement_mixed_eq (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (Q : CompactRow n) (a₀ b₀ : O)
    (hf : Frame R.tree p A a b S T) (hp : p ∈ A.forkNodes)
    (σ : Times) (hpp : σ p≤p') (G : (O → Configuration D.N) → ℝ)
    (hG : SideTest D (S.retimeClocks σ) G) {L : ℝ} (hL : ∀ v, |G v| ≤ L)
    (hrs : r ≠ s) (he : OutsideOne S T i r x) (hl : Inside T j s) :
    pairMovement D ht Q a₀ b₀ G R i j p p' σ =
      commonPairCoefficient D Q a₀ b₀ R i j p p' σ *
        mixedArmPairing D hN ht (σ (exteriorDeparture 0 S x)) (σ p) p'
          (sideExteriorWeight D (S.retimeClocks σ) x (fun ζ => G (old (sideSpin D (S.retimeClocks σ) ζ))))
          (σ (internalTime (T s) j)) := by
  unfold pairMovement commonPairCoefficient
  dsimp only
  split_ifs with h
  · have e := frame_current_retime hf σ
    have e' : R.tree.retimeClocks (Function.update σ p p') =
        physicalFork (S.retimeClocks σ) p' (fun m => (T m).retimeClocks σ) := hf.single_move hp σ p'
    have hn : (physicalFork (S.retimeClocks σ) (σ p) (fun m => (T m).retimeClocks σ)).labels.Nodup := by
      rw [← e,CompactTree.retime_labels]
      exact hf.names
    rw [e,e']
    refine congrArg (_ * ·) ((productMoment_mixed D hN ht hpp (e ▸ h.1.2) (e' ▸ h.2.2)
      hn G hG hL hrs (he.retime σ) (hl.retime σ)).trans ?_)
    rw [exteriorDeparture_retime S σ 0 0 x he.exterior]
    rw [show internalTime ((T s).retimeClocks σ) j = σ (internalTime (T s) j) from hl.clock σ]
  rw [zero_mul]

theorem pairMovement_exterior_eq (D : Trial) (hN : 2≤D.N) (ht : 0<D.ρ)
    (Q : CompactRow n) (a₀ b₀ : O)
    (hf : Frame R.tree p A a b S T) (hp : p ∈ A.forkNodes)
    (σ : Times) (hpp : σ p≤p') (G : (O → Configuration D.N) → ℝ)
    (hG : SideTest D (S.retimeClocks σ) G) {L : ℝ} (hL : ∀ v, |G v| ≤ L)
    (hrs : r ≠ s) (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y) :
    pairMovement D ht Q a₀ b₀ G R i j p p' σ =
      commonPairCoefficient D Q a₀ b₀ R i j p p' σ *
        exteriorBothIncrement D (S.retimeClocks σ) x y (σ p) p'
          (fun ζ => G (old (sideSpin D (S.retimeClocks σ) ζ))) := by
  unfold pairMovement commonPairCoefficient
  dsimp only
  split_ifs with h
  · have e := frame_current_retime hf σ
    have e' : R.tree.retimeClocks (Function.update σ p p') =
        physicalFork (S.retimeClocks σ) p' (fun m => (T m).retimeClocks σ) := hf.single_move hp σ p'
    have hn : (physicalFork (S.retimeClocks σ) (σ p) (fun m => (T m).retimeClocks σ)).labels.Nodup := by
      rw [← e,CompactTree.retime_labels]
      exact hf.names
    rw [e,e']
    exact congrArg (_ * ·) (productMoment_exterior D hN ht hpp (e ▸ h.1.2) (e' ▸ h.2.2) hn G hG hL hrs
      (he.retime σ) (hl.retime σ))
  rw [zero_mul]

end
end SKSharp.Heat.Sites
