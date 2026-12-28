module
public import SKUpper.Statements.III.ActiveRowCornersParts
public import SKUpper.Statements.III.CompensatedSourceParts
import all SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff

namespace SKUpper.Route

open private probe_rep raw_regularity taylor_four_expansion taylor_two_expansion
  from SKUpper.W.K_III_2_1_V2_d00a2ff3ffcd.Main

theorem activePureTaylorCorner_on
    (hHist : PrescribedHistoryExistenceStatement)
    (hJet : CompensatedSourceRepeatedSourceJetStatement)
    (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (hDomain : sourceTestDomain D K trial)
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
  obtain ⟨a1, b1, c1, d1⟩ := raw_regularity hJet D K trial hDomain A hA X1 h1
  obtain ⟨a2, b2, c2, d2⟩ := raw_regularity hJet D K trial hDomain A hA X2 h2
  obtain ⟨a3, b3, c3, d3⟩ := raw_regularity hJet D K trial hDomain A hA X3 h3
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

theorem activePureTaylorCorner
    (hAttachment : CompensatedSourceOldAndFreshAttachmentsStatement)
    (hJet : CompensatedSourceRepeatedSourceJetStatement) :
    ActiveRowCornersPureTaylorCornerStatement := by
  obtain ⟨hHistory,hRealize⟩ := hAttachment
  intro D K trial hDomain
  obtain ⟨A,hA⟩ := hRealize D K trial hDomain
  exact activePureTaylorCorner_on hHistory hJet D K trial hDomain A hA

end SKUpper.Route
