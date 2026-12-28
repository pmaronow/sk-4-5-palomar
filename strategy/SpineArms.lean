module
public import SpineUnhit
public import SpineFrameTest
public import SpineFrameLinear
public import EnergyActiveForest
public import ShortThermalForkAlgebra

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

def attached (p : ClockLevel) (r m d c b : X) (u : Option ClockLevel) : CompactTree X :=
  .fork p (.cons (activeBranch r m u) (.cons (twig d) (two c b)))

theorem choose_ends (w : CompactWeights) (m : X) (p : ClockLevel)
    (z : Fin 4 → X) (hs : Rearranged.Stable f)
    (hz : ∀ L M, f (unhit p (z 0) (z 3) L M) = 0) :
    (star z p).choose w m p f =
      signedArm (w.free.restrict (Ioc p 1)) (fun u => f (attached p (z 0) m (z 3) (z 2) (z 1) u)) +
      signedArm (w.free.restrict (Ioc p 1)) (fun u => f (attached p (z 3) m (z 0) (z 2) (z 1) u)) := by
  let A := twig (z 0)
  let B := twig (z 1)
  let C := twig (z 2)
  let D := twig (z 3)
  let g (R S T U : CompactTree X) := f (.fork p (.cons R (.cons S (.cons T (.cons U .nil)))))
  have h₁ (V : CompactTree X) : g A V C D = 0 := hz .nil (.cons V (.cons C .nil))
  have h₂ (V : CompactTree X) : g A B V D = 0 := hz .nil (.cons B (.cons V .nil))
  have h₃ : f (.fork p (.cons (twig m) (four z))) = 0 :=
    hz (.cons (twig m) .nil) (.cons B (.cons C .nil))
  have h₄ (V : CompactTree X) : g V B C D = g V D C B :=
    hs (Rearranged.swapArms p (.cons V .nil) (.cons C .nil) .nil B D)
  have h₅ (V : CompactTree X) : g A B C V = g V A C B :=
    (hs (Rearranged.swapArms p .nil (.cons B (.cons C .nil)) .nil A V)).trans
      (hs (Rearranged.swapArms p (.cons V .nil) (.cons C .nil) .nil B A))
  have h₆ (r : X) : (CompactTree.leaf (m ::ₘ r ::ₘ 0)) = activeBranch r m none :=
    congrArg _ (Multiset.cons_swap ..)
  rw [star,choose_at,h₃,mul_zero,add_zero]
  change A.choose w m p (fun V => g V B C D) + (B.choose w m p (fun V => g A V C D) +
    (C.choose w m p (fun V => g A B V D) + (D.choose w m p (fun V => g A B C V) + 0))) = _
  simp only [h₁,h₂,h₄,h₅,choose_zero,zero_add,add_zero]
  simp only [A,D,twig,choose,h₆,signedArm]
  rfl

open TreeTests (birthShape birthClocks)

theorem attached_test (hf : Sites.Admissible f) (hs : Rearranged.Stable f)
    (t : ClockLevel) (K : CompactForest X) (k : X)
    (p : ClockLevel) (r m d c b : X) :
    FrameTest t K k (fun z : ClockLevel => fun S => f (S.plug (attached p r m d c b (some z)))) := by
  let L : CompactForestShape X :=
    .cons (.leaf (d ::ₘ 0)) (.cons (.leaf (c ::ₘ 0)) (.cons (.leaf (b ::ₘ 0)) .nil))
  let C : CompactShape X := .leaf (r ::ₘ 0)
  let P := CompactShape.fork (.cons (birthShape C m) L)
  let h (u : ClockLevel) : clocks P := (p,birthClocks C m () u,(),(),(),())
  have hm : Measurable h :=
    measurable_const.prodMk ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  exact frame_test hf hs t K k P h hm

end Spine

end
end SKSharp.Heat
