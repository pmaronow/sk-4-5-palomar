module
public import HeatFarCandidates

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree

variable (D : Trial)

private theorem fourPayoff_continuous {Y : Type*} [TopologicalSpace Y] (w : ℝ) (m j : ℕ)
    (t q : Y → Level) (ht : Continuous t) (hq : Continuous q)
    (z : Assignment (Configuration D.N) (Finset.univ : Finset (Fin 4))) :
    Continuous (fun y => fourPayoff D w m j (t y) (q y) z) :=
  ((localPower_continuous D w m _).comp ht).mul ((localPower_continuous D 1 j _).comp hq)

set_option backward.isDefEq.respectTransparency false in
theorem pivotMoment_measurable (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) :
    Measurable (fun z : Level × Level => pivotMoment D hρ w m j z.1 z.2) := by
  let F (z : Level × Level) := fourPayoff D w m j z.1 z.2
  let A : Multiset (Fin 4) := 0 ::ₘ {2}
  let s : CompactShape (Fin 4) := .leaf {1}
  let t : CompactShape (Fin 4) := .leaf {3}
  have hF := fourPayoff_continuous D w m j (Prod.fst : Level×Level→Level) Prod.snd continuous_fst continuous_snd
  have h₁ : Continuous (fun z : Level×Level => namedTrialEndpoint D hρ Finset.univ (F z)
      ((twoSlots z.1 z.2 (twig (1:Fin 4)) (twig 3)).plug (.leaf A))) :=
    namedTwoSlots_continuous D hρ Finset.univ A s t Prod.fst Prod.snd continuous_fst continuous_snd
      (fun _ => ()) (fun _ => ()) continuous_const continuous_const F hF
  have h₂ : Continuous (fun z : Level×Level => namedTrialEndpoint D hρ Finset.univ (F z)
      ((twoSlots z.2 z.1 (twig (3:Fin 4)) (twig 1)).plug (.leaf A))) :=
    namedTwoSlots_continuous D hρ Finset.univ A t s Prod.snd Prod.fst continuous_snd continuous_fst
      (fun _ => ()) (fun _ => ()) continuous_const continuous_const F hF
  have hPick : Measurable (fun z : Level×Level => if z.1≤z.2 then
      namedTrialEndpoint D hρ Finset.univ (F z) ((twoSlots z.1 z.2 (twig (1:Fin 4)) (twig 3)).plug (.leaf A))
      else namedTrialEndpoint D hρ Finset.univ (F z) ((twoSlots z.2 z.1 (twig (3:Fin 4)) (twig 1)).plug (.leaf A))) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd) h₁.measurable h₂.measurable
  convert hPick using 1
  funext z
  unfold pivotMoment pivotPairSlots
  split_ifs <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem cutMoment_measurable (hρ : 0<D.ρ) (w : ℝ) (m j : ℕ) :
    Measurable (fun z : Levels3 => cutMoment D hρ w m j z.1 z.2.1 z.2.2) := by
  let t : Levels3 → Level := Prod.fst
  let q : Levels3 → Level := Prod.fst ∘ Prod.snd
  let u : Levels3 → Level := Prod.snd ∘ Prod.snd
  have ht : Continuous t := continuous_fst
  have hq : Continuous q := continuous_fst.comp continuous_snd
  have hu : Continuous u := continuous_snd.comp continuous_snd
  let F (z : Levels3) := fourPayoff D w m j (t z) (q z)
  have hF := fourPayoff_continuous D w m j t q ht hq
  let M : Finset (Fin 4) := Finset.univ
  let A : Multiset (Fin 4) := {2}
  let s : CompactShape (Fin 4) := .leaf {3}
  let b : CompactShape (Fin 4) := (shapeOf (pairSlot 0 0 1 : CompactTree (Fin 4))).1
  let B (z : Levels3) : clocks b := (t z,((),((),())))
  have hB : Continuous B := ht.prodMk continuous_const
  have h₁ : Continuous (fun z => namedTrialEndpoint D hρ M (F z)
      ((twoSlots (q z) (u z) (twig (3:Fin 4)) (pairSlot (t z) 0 1)).plug (.leaf A))) :=
    namedTwoSlots_continuous D hρ M A s b q u hq hu (fun _ => ()) B continuous_const hB F hF
  have h₂ : Continuous (fun z => namedTrialEndpoint D hρ M (F z)
      ((twoSlots (u z) (q z) (pairSlot (t z) (0:Fin 4) 1) (twig 3)).plug (.leaf A))) :=
    namedTwoSlots_continuous D hρ M A b s u q hu hq B (fun _ => ()) hB continuous_const F hF
  have h₃ := namedThreeTwigs_continuous D hρ M 3 0 1 2 q t u hq ht hu F hF
  have h₄ := namedThreeTwigs_continuous D hρ M 0 3 1 2 t q u ht hq hu F hF
  have h₅ := namedThreeTwigs_continuous D hρ M 0 1 3 2 t u q ht hu hq F hF
  have hU : Measurable (fun z => namedTrialEndpoint D hρ M (F z)
      ((pairBranchSlots (t z) (u z) (q z) (0:Fin 4) 1 3).plug (.leaf A))) := by
    have hPick : Measurable (fun z : Levels3 => if q z≤u z then
        namedTrialEndpoint D hρ M (F z) ((twoSlots (q z) (u z) (twig (3:Fin 4)) (pairSlot (t z) 0 1)).plug (.leaf A))
        else namedTrialEndpoint D hρ M (F z) ((twoSlots (u z) (q z) (pairSlot (t z) (0:Fin 4) 1) (twig 3)).plug (.leaf A))) :=
      Measurable.ite (measurableSet_le hq.measurable hu.measurable) h₁.measurable h₂.measurable
    convert hPick using 1
    funext z
    unfold pairBranchSlots
    split_ifs <;> rfl
  have hL : Measurable (fun z => namedTrialEndpoint D hρ M (F z)
      ((leafPairSlots (t z) (u z) (q z) (0:Fin 4) 1 3).plug (.leaf A))) := by
    have hPick : Measurable (fun z : Levels3 => if q z≤t z then
        namedTrialEndpoint D hρ M (F z) ((threeTwigs (q z) (t z) (u z) 3 0 1).plug (twig 2))
        else if q z≤u z then namedTrialEndpoint D hρ M (F z) ((threeTwigs (t z) (q z) (u z) 0 3 1).plug (twig 2))
        else namedTrialEndpoint D hρ M (F z) ((threeTwigs (t z) (u z) (q z) 0 1 3).plug (twig 2))) :=
      Measurable.ite (measurableSet_le hq.measurable ht.measurable) h₃.measurable
        (Measurable.ite (measurableSet_le hq.measurable hu.measurable) h₄.measurable h₅.measurable)
    convert hPick using 1
    funext z
    unfold leafPairSlots
    split_ifs <;> rfl
  have hPick : Measurable (fun z : Levels3 => if u z≤t z then
      namedTrialEndpoint D hρ M (F z) ((pairBranchSlots (t z) (u z) (q z) 0 1 3).plug (.leaf A))
      else namedTrialEndpoint D hρ M (F z) ((leafPairSlots (t z) (u z) (q z) 0 1 3).plug (.leaf A))) :=
    Measurable.ite (measurableSet_le hu.measurable ht.measurable) hU hL
  convert hPick using 1
  funext z
  unfold cutMoment
  dsimp only [t,u,Function.comp_apply]
  split_ifs <;> rfl

end
end SKSharp.Heat.Spine
