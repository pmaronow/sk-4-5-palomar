module
public import HeatTwoClassify
public import HeatTwoPanel
public import HeatCubicTemplateGeometry
public import HeatCubicPrescribedPanel

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

variable {a b : Name O} {A V : CompactTree (Name O)}
  {u v : Level} {σ : Times}

open SKSharp.Scalar

variable {R : Route (Name O)} {L M N : CompactForest (Name O)}
  {e f l z c d : Level}

variable {τ : Times} {hn : 0<n} {hρ : D.ρ∈Ioo (0:ℝ) 1}
  {clock : WeakClock D} {mass : VarianceClockMassTransport D}
  {a₀ b₀ : O} {G : (O → Configuration D.N) → ℝ}

theorem productMovement_inactive (ht : 0<D.ρ)
    (hn : R.tree.labels.Nodup) (hf : Frame R.tree p A a b S T) (hp : p∈A.forkNodes)
    (hpp : σ p≤p') (ho : (R.tree.retimeClocks σ).orderedForks)
    (ho' : (R.tree.retimeClocks (Function.update σ p p')).orderedForks)
    (hG : SideTest D (S.retimeClocks σ) G)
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
  refine productMoment_inactive D ht hpp (h₀ ▸ ho) (h₁ ▸ ho') (hL.symm ▸ hn) G hG ?_ ?_ ?_
  · rw [hL]
    exact hA
  · unfold Compatible Y
    simp only [pairChild_retime,activeChild_retime]
    exact hOff.compatible hf
  rintro ⟨r,s,hr⟩
  apply h
  exact ⟨r,s,(pairChild_retime _ _ _ _).symm.trans hr.left,
    (pairChild_retime _ _ _ _).symm.trans hr.right,hr.diff⟩

theorem pairMovement_inactive [Fintype O] (ht : 0<D.ρ) (Q : CompactRow n)
    (hN : R.tree.labels=(active {i,j}).val) (hf : Frame R.tree p A a b S T) (hp : p∈A.forkNodes)
    (hpp : σ p≤p') (hG : SideTest D (S.retimeClocks σ) G)
    (hOff : OffPair R.tree p {i,j}) (h : ¬∃ r s, TwoUsed T markLeft markRight i j r s) :
    pairMovement D ht Q a₀ b₀ G R i j p p' σ=0 := by
  have hA (m : ℕ) (hm : m∈({i,j}:Labels)) : markLeft m∈R.tree.labels ∧ markRight m∈R.tree.labels := by
    rw [hN]
    exact ⟨(active_mark _ _ _).mpr hm,(active_mark _ _ _).mpr hm⟩
  unfold pairMovement
  dsimp only
  split
  · rename_i e
    rw [productMovement_inactive D ht hf.names hf hp hpp e.1.2 e.2.2 hG hA hOff h,mul_zero]
  rfl

theorem pairMovement_shared (ht : 0<D.ρ) (Q : CompactRow n)
    {m : ℕ} (hm : m∈({i,j}:Labels)) (h : R.tree.shareLeaf (markLeft m) (markRight m)) :
    pairMovement D ht Q a₀ b₀ G R i j p p' σ=0 := by
  have he (π : Times) := productMoment_shareLeaf_zero D ht G (R.tree.retimeClocks π) {i,j} hm
    ((retime_shareLeaf π _ _ _).mpr h)
  simp only [pairMovement,he,sub_self,mul_zero,ite_self]

end
end SKSharp.Heat.Sites
