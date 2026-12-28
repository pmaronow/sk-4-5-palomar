module
public import EnergySpineVector
public import EnergySpinePhysical

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon SKUpper
open SKSharp.Heat.CompactShape SKSharp.Thermal
open scoped Classical

namespace SKSharp.Heat.Spine
noncomputable section

variable {X : Type}
variable (D : Trial)

def sideOrdered : Spine X → Prop
  | .hole => True
  | .fork q l s r => forestClockOrdered q (forestShapeOf l).1 (forestShapeOf l).2 ∧
    forestClockOrdered q (forestShapeOf r).1 (forestShapeOf r).2 ∧ s.sideOrdered

def trialSideKernel : (S : Spine X) → Kernel (Sample D) (SideOutcome D.N S)
  | .hole => Kernel.const _ (Measure.dirac ())
  | .fork q l s r =>
    trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ×ₖ
      (trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ×ₖ trialSideKernel s)

theorem trialSideKernel_markov (S : Spine X) : IsMarkovKernel (S.trialSideKernel D) := by
  induction S with
  | hole =>
    exact inferInstanceAs (IsMarkovKernel (Kernel.const (Sample D) (Measure.dirac ())))
  | fork q l s r hs =>
    let L := trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2
    let R := trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2
    let _ : IsMarkovKernel L := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel R := trialPathForest_markov D q _ _
    let _ : IsMarkovKernel (s.trialSideKernel D) := hs
    change IsMarkovKernel (L ×ₖ (R ×ₖ s.trialSideKernel D))
    exact Kernel.IsMarkovKernel.prod L (R ×ₖ s.trialSideKernel D)

theorem trialSideKernel_completed (hρ : 0 < D.ρ) (S : Spine X) (hS : S.sideOrdered)
    (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
    S.sideKernel (trialCompleted D hρ) D.profile.val z.1 =
      S.trialSideKernel D (standardSKMarkedCompression z) := by
  induction S with
  | hole => rfl
  | fork q l s r hs =>
    let L := forestKernel (trialCompleted D hρ) D.profile.val q (forestShapeOf l).1 (forestShapeOf l).2
    let R := forestKernel (trialCompleted D hρ) D.profile.val q (forestShapeOf r).1 (forestShapeOf r).2
    let _ : IsMarkovKernel L := forestKernel_markov _ _ q _ _
    let _ : IsMarkovKernel R := forestKernel_markov _ _ q _ _
    let _ := s.sideKernel_markov (trialCompleted D hρ) D.profile.val
    let _ := trialPathForest_markov D q (forestShapeOf l).1 (forestShapeOf l).2
    let _ := trialPathForest_markov D q (forestShapeOf r).1 (forestShapeOf r).2
    let _ := s.trialSideKernel_markov D
    let Xq := anisotropicNativeObservation (trialCompleted D hρ) D.profile.val q
    let hXq := measurable_anisotropicNativeObservation (trialCompleted D hρ) D.profile.val q
    change (L.comap Xq hXq ×ₖ (R.comap Xq hXq ×ₖ s.sideKernel (trialCompleted D hρ) D.profile.val)) z.1 =
      (trialPathForest D q (forestShapeOf l).1 (forestShapeOf l).2 ×ₖ
        (trialPathForest D q (forestShapeOf r).1 (forestShapeOf r).2 ×ₖ s.trialSideKernel D))
          (standardSKMarkedCompression z)
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply,
      Kernel.comap_apply, Kernel.comap_apply, hs hS.2.2]
    change (forestKernel (trialCompleted D hρ) D.profile.val q (forestShapeOf l).1 (forestShapeOf l).2 (Xq z.1)).prod
      ((forestKernel (trialCompleted D hρ) D.profile.val q (forestShapeOf r).1 (forestShapeOf r).2
        (Xq z.1)).prod _) = _
    rw [trialPathForest_completed D hρ q _ _ hS.1, trialPathForest_completed D hρ q _ _ hS.2.1]

def trialForkKernel (S : Spine X) (p : Level) (P : CompactForest X) :
    Kernel (Sample D) (SideOutcome D.N S × ForkOutcome D.N P) :=
  S.trialSideKernel D ×ₖ trialPathForest D p (forestShapeOf P).1 (forestShapeOf P).2

theorem trialForkKernel_markov (S : Spine X) (p : Level) (P : CompactForest X) :
    IsMarkovKernel (S.trialForkKernel D p P) := by
  let _ := S.trialSideKernel_markov D
  let _ := trialPathForest_markov D p (forestShapeOf P).1 (forestShapeOf P).2
  unfold trialForkKernel
  infer_instance

theorem trialForkKernel_completed (hρ : 0 < D.ρ) (S : Spine X) (hS : S.sideOrdered) (p : Level)
    (P : CompactForest X) (hP : forestClockOrdered p (forestShapeOf P).1 (forestShapeOf P).2)
    (z : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
    S.forkKernel (trialCompleted D hρ) D.profile.val p P z.1 =
      S.trialForkKernel D p P (standardSKMarkedCompression z) := by
  let _ := S.sideKernel_markov (trialCompleted D hρ) D.profile.val
  let _ := forestKernel_markov (trialCompleted D hρ) D.profile.val p (forestShapeOf P).1 (forestShapeOf P).2
  let _ := S.trialSideKernel_markov D
  let _ := trialPathForest_markov D p (forestShapeOf P).1 (forestShapeOf P).2
  rw [forkKernel, trialForkKernel, Kernel.prod_apply, Kernel.prod_apply, Kernel.comap_apply,
    S.trialSideKernel_completed D hρ hS, trialPathForest_completed D hρ p _ _ hP]

theorem trialFork_named_integral (hρ : 0 < D.ρ) (S : Spine X) (hS : S.ordered 0)
    (hSides : S.sideOrdered) {p : Level} (hp : S.cut 0 ≤ p)
    (P : CompactForest X) (hP : forestClockOrdered p (forestShapeOf P).1 (forestShapeOf P).2)
    (M : Finset X) (F : Assignment (Configuration D.N) M → ℝ)
    (hM : ∀ x ∈ M, (S.plug (.fork p P)).labels.count x = 1) :
    let U := shapeOf (S.plug (.fork p P))
    (∫ σ, F (readNames M U.1 σ) ∂spinLaw (trialCompleted D hρ) D.profile.val D.s U.1 U.2) =
      ∫ y, F (readNames M (S.continuationShape (.fork p P)) (S.readPhysicalFork D p P y))
        ∂(physicalLaw D ⊗ₘ S.trialForkKernel D p P) := by
  let _ := S.trialForkKernel_markov D p P
  exact S.trialNamedFork_integral D hρ hS hp P _ (.of_forall (S.trialForkKernel_completed D hρ hSides p P hP)) M F hM

end
end SKSharp.Heat.Spine
