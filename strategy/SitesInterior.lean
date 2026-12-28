module
public import WeakClock
public import SitesInsideRead
public import SitesCross

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
  (i : ℕ) (T U : CompactTree (Name O))

variable (b : Fin 4 → O)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (P : CompactForest FourNames) (H : PairSpin D → ℝ)

theorem guarded_prefix (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) (hb : Function.Injective b) (hxy : x ≠ y)
    (hx : ∀ k, x ≠ b k) (hy : ∀ k, y ≠ b k)
    (hp : CompactTree.forestLabels P = sixLabels)
    (ho : (CompactTree.fork p P).forward p) :
    let W := CompactTree.fork p P
    let V := (frame (.inl x) (.inl y) p q).plug (W.rename (sixIncl b i))
    guarded (ofTrial D hn hρ h) D hρ.1 (withSide b x y H) (pair (b 0) (b 1)) i V =
      prefixSixNameThermalCharge D h hρ.1 p
        (rawSidePair D p q H ∘ standardSKMarkedCompression) W := by
  intro W V
  let Q := ofTrial D hn hρ h
  let e := sixIncl b i
  let S : Spine (Name O) := side (.inl x) (.inl y) p q
  have hnd := six_side_nodup (p := p) (q := q) i b W hp hb hxy hx hy
  have he := six_mem i b W hp hb
  have hm : S.omitsOutside (e 5) := side_omits _ _ _ _ _ (by intro a; cases a) (by intro a; cases a)
  have hs : (S.plug (W.rename e)).shareLeaf (mark i false) (mark i true) ↔ W.shareLeaf 4 5 :=
    (S.shareLeaf_plug _ (e 4) (e 5) hm).trans (CompactTree.shareLeaf_rename e (sixIncl_injective i b hb) W 4 5)
  have hi (j : Bool) : mark i j ∈ (W.rename e).labels := by
    cases j
    · exact he 4
    · exact he 5
  refine (guarded_stable Q D hρ.1 (withSide b x y H) (pair (b 0) (b 1)) i
    (frame_side _ _ _ _ _)).trans ?_
  have hr := side_prefix D hρ.1 i b P H (by omega) hb hxy hx hy hp ho (q := q)
  have hc := (scalar_drop Q D.profile.val i (W.rename e) b (forward_rename e W p ho)
    hnd (he 0) (he 1) hi).trans (scalar_six D i b hn hN hρ h hb W hp)
  change guarded Q D hρ.1 _ _ i (S.plug (W.rename e)) = _
  rw [guarded,ite_eq_left hnd,prefixSixNameThermalCharge]
  simp only [hs]
  split_ifs
  · rfl
  · exact congrArg₂ (· * ·) hc hr

theorem interior_response (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (h : WeakClock D) (hb : Function.Injective b) (hxy : x ≠ y)
    (hx : ∀ k, x ≠ b k) (hy : ∀ k, y ≠ b k) (p q : Level) (w : CompactWeights) :
    let F := guarded (ofTrial D hn hρ h) D hρ.1 (withSide b x y H) (pair (b 0) (b 1)) i
    let V := frame (Sum.inl (β := ℕ × Bool) x) (Sum.inl y) p q
    interior w (mark i false) (mark i true) (starTree b p) p V F =
      (observedFour p).run w p [4,5] (prefixSixNameThermalCharge D h hρ.1 p
        (rawSidePair D p q H ∘ standardSKMarkedCompression)) := by
  intro F V
  refine (CompactTree.run_rename (sixIncl b i) w p [4,5] (observedFour p)
    (fun T => F (V.plug T))).trans ?_
  exact interior_congr w p _ _ (fun R ho hp => guarded_prefix D i b R H hn hN hρ h hb hxy hx hy hp ho)

end
end SKSharp.Heat.Sites
