module
public import SitesSideRead
public import SitesInsideOrder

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

lemma side_prefix (hN : 2 ≤ D.N) (hb : Function.Injective b) (hxy : x ≠ y)
    (hx : ∀ k, x ≠ b k) (hy : ∀ k, y ≠ b k)
    (hp : CompactTree.forestLabels P = sixLabels)
    (ho : (CompactTree.fork p P).forward p) :
    let W := CompactTree.fork p P
    let V := (side (.inl x) (.inl y) p q).plug (W.rename (sixIncl b i))
    clipped D ht (withSide b x y H) i V =
      prefixForestPhysicalResponse D ht p (W.sharedLevel 4 5)
        (rawSidePair D p q H ∘ standardSKMarkedCompression) P := by
  intro W V
  let e := sixIncl b i
  let S : Spine (Name O) := side (.inl x) (.inl y) p q
  have ei := sixIncl_injective i b hb
  have hn := six_side_nodup (p := p) (q := q) i b W hp hb hxy hx hy
  have he := six_mem i b W hp hb
  have hm : S.omitsOutside (e 5) := side_omits _ _ _ _ _ (by intro h; cases h) (by intro h; cases h)
  have hshare : V.sharedLevel (mark i false) (mark i true) = W.sharedLevel 4 5 :=
    (S.sharedLevel_plug _ (e 4) (e 5) (he 4) (he 5) hm).trans
      (CompactTree.sharedLevel_rename e ei W 4 5)
  have hv : V.forward 0 := side_forward _ _ p q _ (forward_rename e _ _ ho)
  let F := thermalSpinTest (n := D.N) (expectedSelfOverlap D (W.sharedLevel 4 5))
  have hread := side_read D ht hN p q (Sum.inl_injective.ne hxy) e (P.rename e) he hn H F
  rw [clipped_forward _ _ _ _ _ hv,response,hshare]
  refine Eq.trans ?_ (hread.trans ?_)
  · apply congrArg (CompactTree.namedEval _ _ _ _)
    funext z
    change _ * (H (z (.inl x),z (.inl y)) * delta b (old z)) = H (z (.inl x),z (.inl y)) * F (z ∘ e)
    rw [mul_left_comm]
    rfl
  · apply integral_congr_ae
    filter_upwards with z
    have hpn : (CompactTree.forestLabels P).Nodup := by rw [hp]; exact sixLabels_nodup
    exact congrArg (_ * ·) (forestValue_rename _ _ p P hpn e ei F _)

end
end SKSharp.Heat.Sites
