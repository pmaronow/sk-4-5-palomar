module
public import KClockPlateauEdges
public import KClockTiedReady

@[expose] public section

open MeasureTheory Set
open scoped Classical

namespace SKSharp.Heat
noncomputable section

variable {X : Type}

open CompactTree
local infixr:65 " +++ " => CompactForest.append

theorem Rearranged.branchLane (p : ClockLevel) (x : X) (T : CompactTree X) (L R : CompactForest X) :
    Rearranged (.fork p (L +++ .cons (T.branchAt p x) R))
      (.fork p (.cons (.twig x) (L +++ .cons T R))) := by
  let U : CompactForest X := .cons T .nil
  let V : CompactForest X := .cons (.twig x) .nil
  have h₁ := Rearranged.flat p L (U +++ V) R
  have h₂ := Rearranged.swap p .nil (L +++ U) V R
  change Rearranged (.fork p (L +++ .cons (.fork p (U +++ V)) R))
    (.fork p (V +++ L +++ .cons T R))
  refine h₁.trans ?_
  simpa only [CompactForest.append_assoc,CompactForest.append,U,V] using h₂

namespace ClockPlateau

variable (ν : Measure ClockLevel) [IsFiniteMeasure ν] (s : ℝ)
  (g : ClockLevel → ClockLevel) (hm : Monotone g)

include hm

private theorem Ready.edge_comp {f : CompactTree X → ℝ} (hf : Deletion.Ready f) (x : X) (T : CompactTree X) :
    Measurable (fun z => f (T.branchAt z x)) ∧ Integrable (fun r => f (T.branchAt (g r) x)) ν := by
  obtain ⟨C,_,hB⟩ := hf.bound (T.size+2)
  have hF : Measurable (fun z : ClockLevel => f (T.branchAt z x)) :=
    ((hf.meas.birth x).eval T).comp
      (show Measurable (fun z : ClockLevel => ((),z)) from measurable_const.prodMk measurable_id)
  refine ⟨hF,(integrable_const C).mono' (hF.comp hm.measurable).aestronglyMeasurable (.of_forall fun r => hB _ ?_)⟩
  simp only [branchAt,twig,CompactTree.size,CompactForest.size]
  omega

omit hm in
private theorem node_balance
    (C E n b₀ b₁ r₀ r₁ m₀ m₁ low high child edge : ℝ)
    (hL : b₀-high = b₁-m₀+low) (hR : r₁ = r₀+m₁)
    (hBoundary : (m₀-low)*(E-C) = 0) :
    (child-n*m₁*C)+(b₀-n*r₀)*C-(edge+low*E+high*C) =
      (child+(b₁-n*r₁)*C-edge)-m₀*E := by
  have he : b₀ = b₁-m₀+low+high := by linarith only [hL]
  rw [he,hR]
  linear_combination hBoundary

set_option maxHeartbeats 750000 in
set_option linter.unusedSectionVars false in
set_option backward.isDefEq.respectTransparency true in
mutual

  theorem choose (a : ClockLevel) (x : X) (T : CompactTree X)
      (ho : T.orderedForks) (ha : Sites.Before a T)
      (f : CompactTree X → ℝ) (hf : Deletion.Ready f) :
      T.choose (.ofFree s ν) x a (fun U => f (U.retimeClocks g)) =
        (T.retimeClocks g).chooseTied (.ofFree s (ν.map g)) x (g a) f -
          ν.real (tail g a)*f ((T.retimeClocks g).branchAt (g a) x) := by
    cases T with
    | leaf A =>
      have h := Ready.edge_comp ν g hm hf x (.leaf A)
      simp only [CompactTree.choose,CompactTree.retimeClocks,CompactTree.retimeBranch,
        CompactTree.chooseTied,CompactWeights.ofFree]
      rw [integral_terminal g ν hm a _ h.1 h.2]
      ring
    | fork b cs =>
      have hab : a < b := ha b cs rfl
      let B := CompactTree.fork (g b) (cs.retimeClocks g)
      let F (r : ClockLevel) := f (B.branchAt r x)
      let C := f (.fork (g b) (.cons (.twig x) (cs.retimeClocks g)))
      have h := Ready.edge_comp ν g hm hf x B
      have hfC : F (g b) = C := by
        unfold F C B branchAt
        exact (hf.stable (Rearranged.flat (g b) .nil (cs.retimeClocks g) (.cons (.twig x) .nil))).trans
          (by simpa only [CompactForest.append,CompactForest.append_nil] using
            hf.stable (Rearranged.swap (g b) .nil (cs.retimeClocks g) (.cons (.twig x) .nil) .nil))
      have hcs := chooseForest b x cs ho .nil .nil f hf
      have hcs' : chooseChildren (.ofFree s ν) x b cs
            (fun ds => f (.fork (g b) (ds.retimeClocks g))) =
          chooseTiedChildren (.ofFree s (ν.map g)) x (g b) (cs.retimeClocks g)
            (fun ds => f (.fork (g b) ds)) - (cs.length:ℝ)*ν.real (tail g b)*C := by
        simpa only [CompactForest.append,CompactForest.append_nil,C] using hcs
      simp only [CompactTree.choose,CompactTree.retimeClocks,CompactTree.retimeBranch,
        CompactTree.chooseTied,CompactForest.retimeClocks,CompactForest.retimeLength]
      rw [hcs']
      change _ - (∫ r in Ioo a b,F (g r) ∂ν) =
        _ - ν.real (tail g a)*F (g a)
      rw [integral_open g ν hm a b hab F h.1 h.2,hfC]
      have hr := right_mass g ν s hm b
      have hl := left_mass g ν s hm a b hab
      refine node_balance C (F (g a)) (cs.length:ℝ)
        _ _ _ _ _ _ _ _ _ _ hl hr ?_
      by_cases hb : g a < g b
      · rw [lower,ite_eq_left hb,sub_self,zero_mul]
      · have he : g a = g b := (hm hab.le).antisymm (le_of_not_gt hb)
        rw [show F (g a) = C by rw [he,hfC],sub_self,mul_zero]
  termination_by structural T

  theorem chooseForest (a : ClockLevel) (x : X) (cs : CompactForest X)
      (ho : CompactTree.orderedForest a cs) (L R : CompactForest X)
      (f : CompactTree X → ℝ) (hf : Deletion.Ready f) :
      chooseChildren (.ofFree s ν) x a cs
          (fun ds => f (.fork (g a) (L +++ ds.retimeClocks g +++ R))) =
        chooseTiedChildren (.ofFree s (ν.map g)) x (g a) (cs.retimeClocks g)
          (fun ds => f (.fork (g a) (L +++ ds +++ R))) -
            (cs.length:ℝ)*ν.real (tail g a)*
              f (.fork (g a) (.cons (.twig x) (L +++ cs.retimeClocks g +++ R))) := by
    cases cs with
    | nil => simp [chooseChildren,chooseTiedChildren,CompactForest.retimeClocks,CompactForest.length]
    | cons T ts =>
      let P := T.retimeClocks g
      let Q := ts.retimeClocks g
      have hT := choose a x T ho.2.1 ho.1
        (fun U => f (.fork (g a) (L +++ .cons U (Q +++ R))))
        (hf.inside (g a) L (Q +++ R))
      have hR := chooseForest a x ts ho.2.2 (L +++ .cons P .nil) R f hf
      let V := f (.fork (g a) (.cons (.twig x) (L +++ .cons P (Q +++ R))))
      have hGeom : f (.fork (g a) (L +++ .cons (P.branchAt (g a) x) (Q +++ R))) = V :=
        hf.stable (Rearranged.branchLane (g a) x P L (Q +++ R))
      have hR' : chooseChildren (.ofFree s ν) x a ts
          (fun ds => f (.fork (g a) (L +++ .cons P (ds.retimeClocks g +++ R)))) =
          chooseTiedChildren (.ofFree s (ν.map g)) x (g a) Q
            (fun ds => f (.fork (g a) (L +++ .cons P (ds +++ R)))) -
          (ts.length:ℝ)*ν.real (tail g a)*V := by
        simpa only [CompactForest.append_assoc,CompactForest.append,V,Q] using hR
      simp only [chooseChildren,chooseTiedChildren,CompactForest.retimeClocks,CompactForest.length,Nat.cast_add,Nat.cast_one]
      change CompactTree.choose (.ofFree s ν) x a T
          (fun U => f (.fork (g a) (L +++ .cons (U.retimeClocks g) (Q +++ R)))) +
        chooseChildren (.ofFree s ν) x a ts
          (fun ds => f (.fork (g a) (L +++ .cons P (ds.retimeClocks g +++ R)))) =
        chooseTied (.ofFree s (ν.map g)) x (g a) P
          (fun U => f (.fork (g a) (L +++ .cons U (Q +++ R)))) +
        chooseTiedChildren (.ofFree s (ν.map g)) x (g a) Q
          (fun ds => f (.fork (g a) (L +++ .cons P (ds +++ R)))) -
        (1+(ts.length:ℝ))*ν.real (tail g a)*V
      rw [hT,hR',hGeom]
      ring
  termination_by structural cs
end

theorem run (a : ClockLevel) (xs : List X) (T : CompactTree X) (ho : T.orderedForks)
    (ha : Sites.Before a T) (hTail : ν (tail g a) = 0) (f : CompactTree X → ℝ) (hf : Deletion.Ready f) :
    T.run (.ofFree s ν) a xs (fun U => f (U.retimeClocks g)) =
      (T.retimeClocks g).runTied (.ofFree s (ν.map g)) (g a) xs f := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    let w := CompactWeights.ofFree s (ν.map g)
    let _ : IsFiniteMeasure (ν.map g) := Measure.isFiniteMeasure_map ν g
    let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (ν.map g))
    let F (U : CompactTree X) := U.runTied w (g a) xs f
    have hF : Deletion.Ready F := hf.runTied w (CompactWeights.ofFree_bounded s _)
      (CompactWeights.ofFree_left_measurable s _) (CompactWeights.ofFree_right_measurable s _) _ xs
    simp only [CompactTree.run,CompactTree.runTied]
    calc
      _ = T.choose (.ofFree s ν) x a (fun U => F (U.retimeClocks g)) :=
        Sites.choice_keep (keep := fun _ => False) _ (by simp) a T ho _ _
          (fun U hU hMap _ => ih U hU (hMap ha))
      _ = _ := by
        rw [choose ν s g hm a x T ho ha _ hF,Measure.real,hTail,ENNReal.toReal_zero,zero_mul,sub_zero]

theorem run_strict (a : ClockLevel) (xs : List X) (T U : CompactTree X)
    (ho : T.orderedForks) (ha : Sites.Before a T) (hTail : ν (tail g a) = 0)
    (he : Rearranged (T.retimeClocks g) U) (hUo : U.orderedForks) (hUa : Sites.Before (g a) U)
    (f : CompactTree X → ℝ) (hf : Deletion.Ready f) :
    T.run (.ofFree s ν) a xs (fun V => f (V.retimeClocks g)) =
      U.run (.ofFree s (ν.map g)) (g a) xs f := by
  rw [run ν s g hm a xs T ho ha hTail f hf]
  have h := (hf.stable.runTied (.ofFree s (ν.map g)) (g a) xs) he
  exact h.trans (CompactTree.runTied_eq_run _ _ xs U hUo hUa f)

end ClockPlateau
end
end SKSharp.Heat
