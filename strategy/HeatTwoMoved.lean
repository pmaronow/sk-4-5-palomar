module
public import HeatTwoPhysical
public import HeatTwoRetime
public import PlacementPairFrame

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

theorem productMoment_inside_pair (hN : 2≤D.N) (ht : 0<D.ρ)
    (hf : Frame V p A a b S T) (hp : p ∈ A.forkNodes)
    (huv : u≠v) (hpu : p≠u) (hpv : p≠v) (hS : S.avoidsWindow {u,v}) (hpp : σ p≤p')
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D (S.retimeClocks σ) G)
    (h : BothInside T i j r s) (hu : internalTime (T r) i=u) (hv : internalTime (T s) j=v)
    (x y : Level) (ho : (V.retimeClocks (pairTimes σ u v x y)).orderedForks)
    (ho' : (V.retimeClocks (pairTimes (Function.update σ p p') u v x y)).orderedForks) :
    productMoment D ht G {i,j} (V.retimeClocks (pairTimes (Function.update σ p p') u v x y)) -
      productMoment D ht G {i,j} (V.retimeClocks (pairTimes σ u v x y)) =
      laterCovariance D hN ht (σ p) p' (fun ω => rawPrefixRead D (S.retimeClocks σ) G ω) x y := by
  let τ := pairTimes σ u v x y
  let C (m : Fin k) := (T m).retimeClocks τ
  have hx : internalTime (C r) i=x := by
    change ((T r).retimeClocks τ).sharedLevel (markLeft i) (markRight i)=x
    rw [h.left.clock τ,show (T r).sharedLevel _ _=u from hu]
    exact pairTimes.left huv σ x y
  have hy : internalTime (C s) j=y := by
    change ((T s).retimeClocks τ).sharedLevel (markLeft j) (markRight j)=y
    rw [h.right.clock τ,show (T s).sharedLevel _ _=v from hv]
    exact pairTimes.right σ x y
  obtain ⟨e,e'⟩ := hf.pair_move hp hS hpu hpv σ x y p'
  change _ = physicalFork (S.retimeClocks σ) (σ p) C at e
  change _ = physicalFork (S.retimeClocks σ) p' C at e'
  have hnd : (physicalFork (S.retimeClocks σ) (σ p) C).labels.Nodup := by
    rw [← e,retime_labels]
    exact hf.names
  rw [e,e']
  exact (productMoment_inside D hN ht hpp (e ▸ ho) (e' ▸ ho') hnd G hG (h.retime τ)).trans
    (congrArg₂ _ hx hy)

end
end SKSharp.Heat.Sites
