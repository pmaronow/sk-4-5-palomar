module
public import UActualJet
public import SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.Main
import all SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Topology ContDiff

namespace SKSharp
noncomputable section

open private contDiffOn_of_deriv_chain sourceAxis_sourceFace_zero sourceAxis_sourceFace_one
  sourceFace_zero_coe sourceJet_nil_value probe_rep taylor_four_expansion taylor_two_expansion
  from SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.Main

private theorem actualJet_hasDerivWithinAt
    {D : Trial} (hJet : ActualRepeatedSourceJetOn D)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hFactors : ∀ X ∈ factors, 0 < X.arity)
    (moves : List (Fin 2)) (hMoves : moves.length < 4)
    (ζ : SourceParameters) (color : Fin 2) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt
      (fun t => sourceJet A (sourceAxis ζ color t) moves factors)
      (sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors)
      (Icc (0:ℝ) 1) x := by
  have h := hJet A hA factors hFactors moves ζ color hMoves
  obtain ⟨hw, hint, _⟩ := h
  have heq : ∀ t ∈ Icc (0:ℝ) 1,
      sourceJet A (sourceAxis ζ color t) moves factors =
        sourceJet A (sourceAxis ζ color 0) moves factors +
          ∫ u in (0:ℝ)..t, sourceJet A (sourceAxis ζ color u) (moves ++ [color]) factors := by
    intro t ht
    have hi : sourceJet A (sourceAxis ζ color t) moves factors -
        sourceJet A (sourceAxis ζ color 0) moves factors =
          ∫ u in (0:ℝ)..t, sourceJet A (sourceAxis ζ color u) (moves ++ [color]) factors :=
      hint 0 ⟨t, ht⟩ ht.1
    linarith
  have hFTC : HasDerivWithinAt
      (fun t => ∫ u in (0:ℝ)..t, sourceJet A (sourceAxis ζ color u) (moves ++ [color]) factors)
      (sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors) (Icc (0:ℝ) 1) x := by
    have hxFact : Fact (x ∈ Icc (0:ℝ) 1) := ⟨hx⟩
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · exact (hw.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
    · exact hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    · exact hw.continuousWithinAt hx
  exact (hFTC.const_add (sourceJet A (sourceAxis ζ color 0) moves factors)).congr_of_mem
    (fun t ht => heq t ht) hx

private theorem actualJet_contDiffOn
    {D : Trial} (hJet : ActualRepeatedSourceJetOn D)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hFactors : ∀ X ∈ factors, 0 < X.arity)
    (ζ : SourceParameters) (color : Fin 2) (pre : List (Fin 2)) (n : ℕ)
    (hPre : pre.length < 4) (hLen : pre.length + n ≤ 4) :
    ContDiffOn ℝ n
      (fun x => sourceJet A (sourceAxis ζ color x) pre factors)
      (Icc (0:ℝ) 1) := by
  let f : ℕ → ℝ → ℝ := fun k x =>
    sourceJet A (sourceAxis ζ color x) (pre ++ List.replicate k color) factors
  have hlast : ContinuousOn (f n) (Icc (0:ℝ) 1) := by
    by_cases hn : n = 0
    · subst n
      have hderiv : ∀ x ∈ Icc (0:ℝ) 1,
          HasDerivWithinAt (f 0) (f 1 x) (Icc (0:ℝ) 1) x := by
        intro x hx
        have hmoves : (pre ++ List.replicate 0 color).length < 4 := by simpa using hPre
        have hh := actualJet_hasDerivWithinAt hJet A hA
          factors hFactors (pre ++ List.replicate 0 color) hmoves ζ color x hx
        simpa [f, List.replicate_succ'] using hh
      exact HasDerivWithinAt.continuousOn hderiv
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      let moves := pre ++ List.replicate (n-1) color
      have hmoves : moves.length < 4 := by
        simp [moves]
        omega
      have hcall := hJet A hA factors hFactors moves ζ color hmoves
      obtain ⟨hcont, _, _⟩ := hcall
      have heq : moves ++ [color] = pre ++ List.replicate n color := by
        cases n with
        | zero => omega
        | succ m => simp [moves, List.replicate_succ']
      exact hcont.congr (fun x hx => by
        change sourceJet A (sourceAxis ζ color x) (pre ++ List.replicate n color) factors =
          sourceJet A (sourceAxis ζ color x) (moves ++ [color]) factors
        rw [← heq])
  have hderiv : ∀ k, k < n → ∀ x ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (f k) (f (k+1) x) (Icc (0:ℝ) 1) x := by
    intro k hk x hx
    have hmoves : (pre ++ List.replicate k color).length < 4 := by
      simp
      omega
    have hh := actualJet_hasDerivWithinAt hJet A hA
      factors hFactors (pre ++ List.replicate k color) hmoves ζ color x hx
    simpa [f, List.replicate_succ'] using hh
  have hCD := contDiffOn_of_deriv_chain f n hlast hderiv
  exact hCD.congr (fun x hx => by simp [f])

private theorem actualRawRegularity
    {D : Trial} (hJet : ActualRepeatedSourceJetOn D)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (X : RawTreeTest D) (hX : 0 < X.arity) :
    ContDiffOn ℝ 4 (fun x => X.value (sourceFace x 0)) (Icc (0:ℝ) 1) ∧
    (∀ y : ℝ, HasDerivWithinAt (fun x => X.value (sourceFace x y))
      (sourceJet A (sourceFace 0 y) [0] [X]) (Icc (0:ℝ) 1) 0) ∧
    ContDiffOn ℝ 3 (fun y => sourceJet A (sourceFace 0 y) [0] [X]) (Icc (0:ℝ) 1) ∧
    ContDiffOn ℝ 3 (fun y => X.value (sourceFace 0 y)) (Icc (0:ℝ) 1) := by
  have hFac : ∀ Y ∈ [X], 0 < Y.arity := by
    intro Y hY
    rw [List.mem_singleton.1 hY]
    exact hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (fun x => X.value (sourceFace x 0)) =
        fun x => sourceJet A (sourceAxis (sourceFace 0 0) 0 x) [] [X] := by
      funext x
      rw [sourceJet_nil_value, sourceAxis_sourceFace_zero]
    rw [e]
    exact actualJet_contDiffOn hJet A hA [X] hFac (sourceFace 0 0) 0 [] 4
      (by simp) (by simp)
  · intro y
    have hd := hJet A hA [X] hFac [] (sourceFace 0 y) 0 (by simp)
    obtain ⟨-, -, hd⟩ := hd
    simp only [sourceFace_zero_coe, sourceAxis_sourceFace_zero, List.nil_append,
      sourceJet_nil_value] at hd
    exact hd
  · have e : (fun y => sourceJet A (sourceFace 0 y) [0] [X]) =
        fun y => sourceJet A (sourceAxis (sourceFace 0 0) 1 y) [0] [X] := by
      funext y
      rw [sourceAxis_sourceFace_one]
    rw [e]
    exact actualJet_contDiffOn hJet A hA [X] hFac (sourceFace 0 0) 1 [0] 3
      (by simp) (by simp)
  · have e : (fun y => X.value (sourceFace 0 y)) =
        fun y => sourceJet A (sourceAxis (sourceFace 0 0) 1 y) [] [X] := by
      funext y
      rw [sourceJet_nil_value, sourceAxis_sourceFace_one]
    rw [e]
    exact actualJet_contDiffOn hJet A hA [X] hFac (sourceFace 0 0) 1 [] 3
      (by simp) (by simp)

theorem actualPureTaylor
    (hHist : PrescribedHistoryExistenceStatement)
    (D : Trial) (hJet : ActualRepeatedSourceJetOn D)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (tag : MarkedTest) (p q : Level) (hOrig : activeOriginalDomain D tag p q) :
    let J := activePureRow D tag p q
    let L := activeMixedRow D tag p q
    let I := Icc (0 : ℝ) 1
    let j := fun n => iteratedDerivWithin n J I
    let l := fun n => iteratedDerivWithin n L I
    ContDiffOn ℝ 4 J I ∧ ContDiffOn ℝ 3 L I ∧ L 0 = j 1 0 ∧
    J 1 - J 0 - L 1 = j 2 0 / 2 - l 1 0 + (j 3 0 / 6 - l 2 0 / 2) +
      fourthTaylorTerms (j 4) (l 3) := by
  obtain ⟨X1, X2, X3, h1, h2, h3, hrep⟩ := probe_rep hHist D tag p q hOrig
  obtain ⟨a1, b1, c1, d1⟩ := actualRawRegularity hJet A hA X1 h1
  obtain ⟨a2, b2, c2, d2⟩ := actualRawRegularity hJet A hA X2 h2
  obtain ⟨a3, b3, c3, d3⟩ := actualRawRegularity hJet A hA X3 h3
  have hJeq : activePureRow D tag p q = fun x =>
      X1.value (sourceFace x 0) - X2.value (sourceFace x 0) * X3.value (sourceFace x 0) :=
    funext fun x => hrep (sourceFace x 0)
  have hJc : ContDiffOn ℝ 4 (activePureRow D tag p q) (Icc (0:ℝ) 1) := by
    rw [hJeq]
    exact a1.sub (a2.mul a3)
  have hLfun : ∀ y : ℝ, activeMixedRow D tag p q y =
      sourceJet A (sourceFace 0 y) [0] [X1] -
        (sourceJet A (sourceFace 0 y) [0] [X2] * X3.value (sourceFace 0 y) +
          X2.value (sourceFace 0 y) * sourceJet A (sourceFace 0 y) [0] [X3]) := by
    intro y
    have hfun : (fun x => activeRowValue D tag p q x y) =
        fun x => X1.value (sourceFace x y) - X2.value (sourceFace x y) * X3.value (sourceFace x y) :=
      funext fun x => hrep (sourceFace x y)
    have hd := (b1 y).sub ((b2 y).mul (b3 y))
    unfold activeMixedRow
    rw [hfun]
    exact hd.derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) 0 (left_mem_Icc.2 (by norm_num)))
  have hLeq : activeMixedRow D tag p q = fun y =>
      sourceJet A (sourceFace 0 y) [0] [X1] -
        (sourceJet A (sourceFace 0 y) [0] [X2] * X3.value (sourceFace 0 y) +
          X2.value (sourceFace 0 y) * sourceJet A (sourceFace 0 y) [0] [X3]) :=
    funext hLfun
  have hLc : ContDiffOn ℝ 3 (activeMixedRow D tag p q) (Icc (0:ℝ) 1) := by
    rw [hLeq]
    exact c1.sub ((c2.mul d3).add (d2.mul c3))
  have hL0 : activeMixedRow D tag p q 0 =
      iteratedDerivWithin 1 (activePureRow D tag p q) (Icc (0:ℝ) 1) 0 := by
    rw [iteratedDerivWithin_one]
    rfl
  refine ⟨hJc, hLc, hL0, ?_⟩
  have tJ := taylor_four_expansion _ hJc
  have tL := taylor_two_expansion _ hLc
  rw [hL0] at tL
  simp only [fourthTaylorTerms]
  linarith

end
end SKSharp
