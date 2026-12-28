module
public import SpineArms
public import SitesSplit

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

def crossArm (w : CompactWeights) (p : ClockLevel) (r m d c b k : X) (V : Spine X)
    (f : CompactTree X → ℝ) :=
  signedArm (w.free.restrict (Ioc p 1))
    (fun u => V.exterior w k 0 p (fun S => f (S.plug (attached p r m d c b u))))

def fromArm (w : CompactWeights) (p : ClockLevel) (r m d c b : X)
    (f : CompactTree X → ℝ) (S : Spine X) :=
  signedArm (w.free.restrict (Ioc p 1)) (fun u => f (S.plug (attached p r m d c b u)))

lemma fromArm_single (w : CompactWeights) [IsFiniteMeasure w.free]
    (hf : Sites.Admissible f) (hs : Rearranged.Stable f)
    (t : ClockLevel) (K : CompactForest X) (k : X)
    (p : ClockLevel) (r m d c b : X) :
    Single t K k (fromArm w p r m d c b f) :=
  single_sub (frame_fixed hf hs t K k (attached p r m d c b none))
    (single_mean (attached_test hf hs t K k p r m d c b) (w.free.restrict (Ioc p 1)))

lemma fromArm_exterior (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hf : Sites.Admissible f) (hs : Rearranged.Stable f)
    (t : ClockLevel) (K : CompactForest X) (k : X)
    (p : ClockLevel) (r m d c b : X) :
    let w := CompactWeights.ofFree s ν
    (sideFrame t K).exterior w k 0 p (fromArm w p r m d c b f) =
      crossArm w p r m d c b k (sideFrame t K) f := by
  intro w
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hg := attached_test hf hs t K k p r m d c b
  have he := frame_sub (frame_fixed hf hs t K k (attached p r m d c b none))
    (single_mean hg (w.free.restrict (Ioc p 1))) s ν p
  exact he.trans (congrArg (fun a => _ - a) (hg.integral (w.free.restrict (Ioc p 1)) s ν p))

def crossed (w : CompactWeights) (m k : X) (z : Fin 4 → X) (p : ClockLevel)
    (V : Spine X) (f : CompactTree X → ℝ) :=
  crossArm w p (z 0) m (z 3) (z 2) (z 1) k V f +
  crossArm w p (z 3) m (z 0) (z 2) (z 1) k V f

lemma inner_first (w : CompactWeights) (m k : X) (z : Fin 4 → X) (p : ClockLevel) (V : Spine X)
    (hs : Rearranged.Stable f) (hz : ∀ S : Spine X, ∀ L M, f (S.plug (unhit p (z 0) (z 3) L M)) = 0) :
    Sites.innerFirst w m k (star z p) p V f = crossed w m k z p V f := by
  refine choose_ends w m p z (f := fun U => V.exterior w k 0 p (fun R => f (R.plug U))) ?_ ?_
  · intro T U e
    exact congrArg _ (funext fun R => hs (e.spine R))
  · intro L M
    simp only [hz,exterior_zero]

theorem outer_first (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (m k : X) (z : Fin 4 → X) (p t : ClockLevel) (K : CompactForest X)
    (hf : Sites.Admissible f) (hs : Rearranged.Stable f)
    (hz : ∀ S : Spine X, ∀ L M, f (S.plug (unhit p (z 0) (z 3) L M)) = 0) :
    let w := CompactWeights.ofFree s ν
    Sites.outerFirst w k m (star z p) p (sideFrame t K) f = crossed w m k z p (sideFrame t K) f := by
  intro w
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have e (S : Spine X) := choose_ends w m p z (hs.plug S) (hz S)
  refine (congrArg ((sideFrame t K).exterior w k 0 p) (funext e)).trans ?_
  refine (frame_add (fromArm_single w hf hs t K k p (z 0) m (z 3) (z 2) (z 1))
    (fromArm_single w hf hs t K k p (z 3) m (z 0) (z 2) (z 1)) s ν p).trans ?_
  exact congrArg₂ (· + ·) (fromArm_exterior s ν hf hs t K k p _ m _ _ _)
    (fromArm_exterior s ν hf hs t K k p _ m _ _ _)

end Spine

end
end SKSharp.Heat
