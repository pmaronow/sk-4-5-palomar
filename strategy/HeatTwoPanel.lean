module
public import HeatTwoMoved
public import HeatTwoCoefficient
public import PlacementPairIntegral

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

def pairMovement (ht : 0<D.ρ) (Q : CompactRow n) (a₀ b₀ : O)
    (G : (O → Configuration D.N) → ℝ) (R : Route (Name O)) (i j : ℕ) (p p' : Level) (σ : Times) :=
  let τ := Function.update σ p p'
  if StrictAt 0 (R.tree.retimeClocks σ) ∧ StrictAt 0 (R.tree.retimeClocks τ) then
    panelCoefficient D Q a₀ b₀ {i,j} R τ *
      (productMoment D ht G {i,j} (R.tree.retimeClocks τ) - productMoment D ht G {i,j} (R.tree.retimeClocks σ))
  else 0

def boxCoefficient (Q : CompactRow n) (a₀ b₀ : O) (R : Route (Name O))
    (i j : ℕ) (σ : Times) (u v l z c d : Level) (x y : Level) : ℝ :=
  panelCoefficient D Q a₀ b₀ {i,j} R (pairTimes σ u v (clampLevel l z x) (clampLevel c d y))

theorem pairMovement_box (hN : 2≤D.N) (ht : 0<D.ρ)
    (hν : ∀ q, freeMeasure D {q}=0) (Q : CompactRow n) (a₀ b₀ : O)
    (hf : Frame R.tree p A a b S T) (hp : p∈A.forkNodes) (hpp : σ p≤p')
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D (S.retimeClocks σ) G)
    (h : BothInside T i j r s) (hu : internalTime (T r) i=u) (hv : internalTime (T s) j=v)
    (he : R.tree=scalarTwoArms S p L M N (T r) (T s)) (huv : u≠v)
    (hs : SplitSlots u v p S L M N (T r) (T s))
    (ho : StrictAt 0 (R.tree.retimeClocks (pairTimes σ u v e f)))
    (ho' : StrictAt 0 (R.tree.retimeClocks (pairTimes (Function.update σ p p') u v e f)))
    (hl : Window (domain p' (T r) (Function.update σ p p') u) l z)
    (hc : Window (domain p' (T s) (Function.update σ p p') v) c d) :
    integrateSlots (freeMeasure D) (pairMovement D ht Q a₀ b₀ G R i j p p') [v,u] σ =
      bothLater hN ht (freeMeasure D) (σ p) p' l z c d
        (boxCoefficient D Q a₀ b₀ R i j (Function.update σ p p') u v l z c d)
        (fun ω => rawPrefixRead D (S.retimeClocks σ) G ω) := by
  have he' := ho'
  rw [he] at he'
  have hx := hs.ae_rev he' (l:=l) (r:=z) (c:=c) (d:=d)
    (by rw [Function.update_self]; exact hl) (by rw [Function.update_self]; exact hc) hν
  rw [← he] at hx
  unfold bothLater mixedIntegral
  apply integrateSlots_pair huv
  filter_upwards [hx] with y hy
  filter_upwards [hy] with x hxy
  unfold pairMovement
  dsimp only
  rw [pairTimes.update hs.pu hs.pv]
  by_cases hD : x∈Ioc l z ∧ y∈Ioc c d
  · have hupp := hxy.mpr hD
    have hlow := hf.lower_pair hp hs.fixed hs.pu hs.pv hpp ho x y hupp
    rw [ite_eq_left ⟨hlow,hupp⟩,ite_eq_left hD,
      productMoment_inside_pair D hN ht hf hp huv hs.pu hs.pv hs.fixed hpp G hG h hu hv x y hlow.2 hupp.2]
    unfold boxCoefficient
    rw [clampLevel_eq (Ioc_subset_Icc_self hD.1),clampLevel_eq (Ioc_subset_Icc_self hD.2)]
    rfl
  rw [ite_eq_right (fun e => hD (hxy.mp e.2)),ite_eq_right hD]

end
end SKSharp.Heat.Sites
