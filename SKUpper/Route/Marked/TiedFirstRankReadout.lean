module
public import SKUpper.Route.Marked.TiedFirstRankCenter
public import SKUpper.Route.Marked.TiedFirstRankGeometry
import all SKUpper.Assemblies.III.TaggedEarlierV3

@[expose] public section
noncomputable section
open FourPapersCommon
open scoped Classical

namespace SKUpper.Route.TiedFirstRank

open TaggedEarlierV3 TaggedLaterV3 TiedFourFirstEndpoint

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

variable {D : Trial} {p : Level}

abbrev rawJet (D : Trial) (p : Level) (x : ℝ) : ℝ × ℝ :=
  childJetAt (scalarColumnGradient D (varianceMap D p)) x

def oldJet (raw : ℝ × ℝ) (i : Fin 4) : ℝ × ℝ :=
  if i = 0 ∨ i = 1 then (1,0) else raw

def rankJet (D : Trial) (p : Level) (x : ℝ) (i : Fin 4) (w : ℝ) : ℝ × ℝ :=
  if i = 0 ∨ i = 1 then
    childJetAt (tiedFourPairContinuation D (varianceMap D p)
      (varianceMap D (freeQuantile D w))) x
  else rawJet D p x

def read (A : protectedAppendsChoice D p p) (x : ℝ) (u : A.val.FirstChoice) : ℝ :=
  if taggedTiedFirstBeforeGate A u then childPairCoefficient (tiedFourFirstChildJets A u x) else 0

theorem read_oldPair (A : protectedAppendsChoice D p p) (x : ℝ)
    (i j : Fin 4) (h : i ≠ j) :
    read A x (.oldPair i j h) = pairRow (rawJet D p x) i j
      (oldJet (rawJet D p x) i) (oldJet (rawJet D p x) j) := by
  simp only [read,taggedTiedFirstBeforeGate,ite_true,tiedFourFirstChildJets,tiedFourFirstEndpoints,
    rankAt,vertexJets,Option.or_none,List.append_nil,pairRow]
  congr 2
  funext k
  by_cases hki : k = i
  · subst k
    by_cases htest : i = 0 ∨ i = 1 <;>
      simp [oldAt,replaceArm,originalChildJet,oldJet,h,Ne.symm h,htest]
  · by_cases hkj : k = j
    · subst k
      by_cases htest : j = 0 ∨ j = 1 <;>
        simp [oldAt,replaceArm,originalChildJet,oldJet,hki,Ne.symm hki,htest]
    · by_cases htest : k = 0 ∨ k = 1 <;>
        simp [oldAt,replaceArm,originalChildJet,oldJet,hki,hkj,Ne.symm hki,Ne.symm hkj,htest]

theorem read_oldFresh_tag (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (x : ℝ) (i : Fin 4) :
    read A x (.oldFresh i (tagChoice A)) =
      oneTagRow (rawJet D p x) i (oldJet (rawJet D p x) i) := by
  simp only [read,gate_oldFresh_tag A hp i,ite_true,tiedFourFirstChildJets,tiedFourFirstEndpoints,
    tag_endpoint A hp,Option.map_some,rankAt,vertexJets,Option.or_none,List.append_nil,oneTagRow]
  apply congrArg childPairCoefficient
  apply congrArg (· ++ [rawJet D p x])
  apply congrArg List.ofFn
  funext k
  by_cases hki : k = i
  · subst k
    by_cases htest : i = 0 ∨ i = 1 <;>
      simp [oldAt,replaceArm,originalChildJet,oldJet,htest]
  · by_cases htest : k = 0 ∨ k = 1 <;>
      simp [oldAt,replaceArm,originalChildJet,oldJet,hki,Ne.symm hki,htest]

theorem read_oldFresh_rank (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (x : ℝ) (i j : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    read A x (.oldFresh i (rankChoice A j w)) =
      if i = j then 0 else pairRow (rawJet D p x) i j
        (oldJet (rawJet D p x) i) (rankJet D p x j w) := by
  by_cases h : i = j
  · have hm := (gate_oldFresh_rank A hp i j hw).not.mpr (not_not.mpr h)
    rw [read,ite_eq_right hm,ite_eq_left h]
  · have hm := (gate_oldFresh_rank A hp i j hw).mpr h
    simp only [read,hm,h,ite_false,ite_true,tiedFourFirstChildJets,tiedFourFirstEndpoints,
      rank_endpoint A hp j hw,Option.map_some,rankAt,vertexJets,Option.none_or,List.append_nil,pairRow]
    congr 2
    funext k
    by_cases hki : k = i
    · subst k
      by_cases htest : i = 0 ∨ i = 1 <;>
        simp [oldAt,replaceArm,originalChildJet,oldJet,rankJet,h,Ne.symm h,htest]
    · by_cases hkj : k = j
      · subst k
        by_cases htest : j = 0 ∨ j = 1 <;>
          simp [oldAt,replaceArm,originalChildJet,oldJet,rankJet,hki,Ne.symm hki,htest]
      · by_cases htest : k = 0 ∨ k = 1 <;>
          simp [oldAt,replaceArm,originalChildJet,oldJet,rankJet,hki,hkj,Ne.symm hki,Ne.symm hkj,htest]

theorem read_separate_tag_tag (A : protectedAppendsChoice D p p)
    (hp : p ∈ physicalInterior) (x : ℝ) :
    read A x (.separate (tagChoice A) (tagChoice A)) = twoTagRow (rawJet D p x) := by
  simp only [read,gate_separate_tag_tag A hp,ite_true,tiedFourFirstChildJets,tiedFourFirstEndpoints,
    tag_endpoint A hp,Option.map_some,Option.bind_some,oldAt,rankAt,vertexJets,Option.or_none,
    Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append,twoTagRow]
  apply congrArg childPairCoefficient
  apply congrArg (· ++ [rawJet D p x,rawJet D p x])
  apply congrArg List.ofFn
  funext k
  by_cases htest : k = 0 ∨ k = 1 <;> simp [originalChildJet,htest]

theorem read_same_tag (A : protectedAppendsChoice D p p)
    (hp : p ∈ physicalInterior) (x : ℝ) :
    read A x (.same (tagChoice A)) = twoTagRow (rawJet D p x) := by
  simp only [read,gate_same_tag A hp,ite_true,tiedFourFirstChildJets,tiedFourFirstEndpoints,
    tag_endpoint A hp,Option.map_some,oldAt,rankAt,vertexJets,Option.or_none,Nat.add_zero,
    List.append_assoc,List.cons_append,List.nil_append,twoTagRow]
  apply congrArg childPairCoefficient
  apply congrArg (· ++ [rawJet D p x,rawJet D p x])
  apply congrArg List.ofFn
  funext k
  by_cases htest : k = 0 ∨ k = 1 <;> simp [originalChildJet,htest]

theorem read_separate_tag_rank (A : protectedAppendsChoice D p p)
    (hp : p ∈ physicalInterior) (x : ℝ) (i : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    read A x (.separate (tagChoice A) (rankChoice A i w)) =
      oneTagRow (rawJet D p x) i (rankJet D p x i w) := by
  simp only [read,gate_separate_tag_rank A hp i hw,ite_true,tiedFourFirstChildJets,tiedFourFirstEndpoints,
    tag_endpoint A hp,rank_endpoint A hp i hw,Option.map_some,Option.bind_some,oldAt,rankAt,vertexJets,
    Option.none_or,Nat.add_zero,List.append_nil,oneTagRow]
  apply congrArg childPairCoefficient
  apply congrArg (· ++ [rawJet D p x])
  apply congrArg List.ofFn
  funext k
  by_cases hki : k = i
  · subst k
    by_cases htest : i = 0 ∨ i = 1 <;>
      simp [replaceArm,originalChildJet,rankJet,htest]
  · by_cases htest : k = 0 ∨ k = 1 <;>
      simp [replaceArm,originalChildJet,rankJet,hki,Ne.symm hki,htest]

theorem read_separate_rank_tag (A : protectedAppendsChoice D p p)
    (hp : p ∈ physicalInterior) (x : ℝ) (i : Fin 4) {w : ℝ} (hw : p < freeQuantile D w) :
    read A x (.separate (rankChoice A i w) (tagChoice A)) =
      oneTagRow (rawJet D p x) i (rankJet D p x i w) := by
  rw [← read_separate_tag_rank A hp x i hw]
  simp only [read,gate_separate_tag_rank A hp i hw,gate_separate_rank_tag A hp i hw,ite_true,
    tiedFourFirstChildJets,tiedFourFirstEndpoints,tag_endpoint A hp,rank_endpoint A hp i hw,
    Option.map_some,Option.bind_some,oldAt,rankAt,vertexJets,
    Option.none_or,Option.or_none,Nat.add_zero,List.append_nil]

theorem read_separate_rank_rank (A : protectedAppendsChoice D p p) (hp : p ∈ physicalInterior)
    (x : ℝ) (i j : Fin 4) {w z : ℝ} (hw : p < freeQuantile D w) (hz : p < freeQuantile D z) :
    read A x (.separate (rankChoice A i w) (rankChoice A j z)) =
      if i = j then 0 else pairRow (rawJet D p x) i j (rankJet D p x i w) (rankJet D p x j z) := by
  by_cases h : i = j
  · have hm := (gate_separate_rank_rank A hp i j hw hz).not.mpr (not_not.mpr h)
    rw [read,ite_eq_right hm,ite_eq_left h]
  · have hm := (gate_separate_rank_rank A hp i j hw hz).mpr h
    simp only [read,hm,h,ite_false,ite_true,tiedFourFirstChildJets,tiedFourFirstEndpoints,
      rank_endpoint A hp i hw,rank_endpoint A hp j hz,Option.map_some,Option.bind_some,
      oldAt,rankAt,vertexJets,Nat.add_zero,List.append_nil,pairRow]
    congr 2
    funext k
    by_cases hki : k = i
    · subst k
      by_cases htest : i = 0 ∨ i = 1 <;>
        simp [replaceArm,originalChildJet,rankJet,h,Ne.symm h,htest]
    · by_cases hkj : k = j
      · subst k
        by_cases htest : j = 0 ∨ j = 1 <;>
          simp [replaceArm,originalChildJet,rankJet,hki,Ne.symm hki,htest]
      · by_cases htest : k = 0 ∨ k = 1 <;>
          simp [replaceArm,originalChildJet,rankJet,hki,hkj,Ne.symm hki,Ne.symm hkj,htest]

end SKUpper.Route.TiedFirstRank
