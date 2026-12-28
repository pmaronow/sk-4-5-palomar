module
public import SKUpper.Route.TaggedMixedChildRepeated
public import SKUpper.Route.TaggedMixedChildPruning
public import SKUpper.MarkedAdapters.NativeThermalDepartureV3
import all SKUpper.Assemblies.III.TaggedDisconnectedV3
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Ring

public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace SKUpper.Route

open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedDisconnectedV3

private theorem pairMeet_selfValue {k : ℕ} (G : OriginalTree k) (i : Fin k) :
    pairMeet G (i,i) = 1 := by
  simp [pairMeet,meetLevel,observationCommonLevel_self,G.schedule.2.1]

private theorem pairMeet_swapValue {k : ℕ} (G : OriginalTree k) (i j : Fin k) :
    pairMeet G (i,j) = pairMeet G (j,i) :=
  Marked.meetLevel_commV3 G.level G.tree (G.labels i) (G.labels j)

def fourSigns {k : ℕ} (i j a b : Fin k) (σ : Fin k → Configuration 1) : ℝ :=
  (Paper.spinSign (σ i 0) * Paper.spinSign (σ j 0)) *
  (Paper.spinSign (σ a 0) * Paper.spinSign (σ b 0))

private theorem fourSigns_swap {k : ℕ} (i j a b : Fin k) :
    fourSigns i j a b = fourSigns j i b a := by
  funext σ
  unfold fourSigns
  ring

private theorem useFourDistinctOrder {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    (G : OriginalTree k) (i j a b : Fin k) (s : Level) (hs : s < 1)
    (hia : i ≠ a) (hjb : j ≠ b)
    (hIJ : pairMeet G (i,j) = s) (hIB : pairMeet G (i,b) = s)
    (hAJ : pairMeet G (a,j) = s) (hAB : pairMeet G (a,b) = s)
    (hLeft : s ≤ pairMeet G (i,a)) (hOrder : pairMeet G (i,a) ≤ pairMeet G (j,b)) :
    taggedScalarSpinMoment D G (fourSigns i j a b) =
      ∫ g, ∫ x, taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s)
          (varianceMap D (pairMeet G (i,a))) x *
        taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s)
          (varianceMap D (pairMeet G (j,b))) x
        ∂edgeEndpoint (responseScalarRow D) g 0 (varianceMap D s) 0
        ∂rowRoot (responseScalarRow D) := by
  have ne {x y : Fin k} (h : pairMeet G (x,y) = s) : x ≠ y := by
    rintro rfl
    exact hs.ne ((pairMeet_selfValue G x).symm.trans h).symm
  have hij := ne hIJ
  have hib := ne hIB
  have haj := ne hAJ
  have hab := ne hAB
  let v : Fin 4 → Fin k := ![i,a,j,b]
  have hv : Function.Injective v := by
    intro x y eq
    fin_cases x <;> fin_cases y <;>
      simp [v,hia,Ne.symm hia,hjb,Ne.symm hjb,hij,Ne.symm hij,hib,Ne.symm hib,
        haj,Ne.symm haj,hab,Ne.symm hab] at eq ⊢
  let e : Fin 4 ↪ Fin k := ⟨v,hv⟩
  have hMeet (x y : Fin 4) : pairMeet G (e x,e y) =
      if x = y then 1 else if x < 2 ∧ y < 2 then pairMeet G (i,a)
        else if 2 ≤ x ∧ 2 ≤ y then pairMeet G (j,b) else s := by
    fin_cases x <;> fin_cases y
    · exact pairMeet_selfValue G i
    · rfl
    · exact hIJ
    · exact hIB
    · exact pairMeet_swapValue G a i
    · exact pairMeet_selfValue G a
    · exact hAJ
    · exact hAB
    · exact (pairMeet_swapValue G j i).trans hIJ
    · exact (pairMeet_swapValue G j a).trans hAJ
    · exact pairMeet_selfValue G j
    · rfl
    · exact (pairMeet_swapValue G b i).trans hIB
    · exact (pairMeet_swapValue G b a).trans hAB
    · exact pairMeet_swapValue G b j
    · exact pairMeet_selfValue G b
  exact taggedCrossedFourSpin_of_meets D hρ G e hLeft hOrder hMeet

theorem taggedFourSpin_twoPairs_at_cut {D : Trial} (hρ : 0 < D.ρ) {k : ℕ}
    (G : OriginalTree k) (i j a b : Fin k) (s : Level) (hs : s < 1)
    (hIJ : pairMeet G (i,j) = s) (hIB : pairMeet G (i,b) = s)
    (hAJ : pairMeet G (a,j) = s) (hAB : pairMeet G (a,b) = s)
    (hLeft : s ≤ pairMeet G (i,a)) (hRight : s ≤ pairMeet G (j,b)) :
    taggedScalarSpinMoment D G (fourSigns i j a b) =
      ∫ g, ∫ x, (if i = a then 1 else
          taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s)
            (varianceMap D (pairMeet G (i,a))) x) *
        (if j = b then 1 else
          taggedScalarPairFrom (responseScalarRow D) g (varianceMap D s)
            (varianceMap D (pairMeet G (j,b))) x)
        ∂edgeEndpoint (responseScalarRow D) g 0 (varianceMap D s) 0
        ∂rowRoot (responseScalarRow D) := by
  by_cases hi : i = a
  · subst a
    by_cases hj : j = b
    · subst b
      rw [show taggedScalarSpinMoment D G (fourSigns i j i j) = 1 from
        taggedCrossedFourSpin_reuseBoth D hρ G i j]
      let R := responseScalarRow D
      let p := varianceMap D s
      let hR := responseScalarRow_admissible D hρ
      have hP (g : Couplings 1) : IsProbabilityMeasure (edgeEndpoint R g 0 p 0) :=
        ((Marked.normalizedRowLawsV3.2.2 1 R hR).2 g 0 p 0 p.property.1).1
      let _ : IsProbabilityMeasure (rowRoot R) := (Marked.normalizedRowLawsV3.1 1 R hR).1
      have tail (g : Couplings 1) : (∫ _x : Fin 1 → ℝ, (1 : ℝ) ∂edgeEndpoint R g 0 p 0) = 1 := by
        let _ := hP g
        simp
      simp only [ite_true,one_mul]
      change (1 : ℝ) = ∫ g, ∫ _x : Fin 1 → ℝ, (1 : ℝ)
        ∂edgeEndpoint R g 0 p 0 ∂rowRoot R
      calc
        _ = ∫ _g : Couplings 1, (1 : ℝ) ∂rowRoot R := by simp
        _ = _ := (integral_congr_ae (Filter.Eventually.of_forall tail)).symm
    · simp only [ite_true,ite_eq_right hj,one_mul]
      exact taggedCrossedFourSpin_reuseLeft D hρ G i j b hj s hRight
  · by_cases hj : j = b
    · subst b
      rw [fourSigns_swap i j a j]
      simp only [ite_true,ite_eq_right hi,mul_one]
      exact taggedCrossedFourSpin_reuseLeft D hρ G j i a hi s hLeft
    · simp only [ite_eq_right hi,ite_eq_right hj]
      by_cases ho : pairMeet G (i,a) ≤ pairMeet G (j,b)
      · exact useFourDistinctOrder hρ G i j a b s hs hi hj hIJ hIB hAJ hAB hLeft ho
      · rw [fourSigns_swap i j a b]
        refine (useFourDistinctOrder hρ G j i b a s hs hj hi
          ((pairMeet_swapValue G j i).trans hIJ)
          ((pairMeet_swapValue G j a).trans hAJ)
          ((pairMeet_swapValue G b i).trans hIB)
          ((pairMeet_swapValue G b a).trans hAB) hRight (le_of_not_ge ho)).trans ?_
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun g => integral_congr_ae
          (Filter.Eventually.of_forall fun x => mul_comm _ _)

end SKUpper.Route
