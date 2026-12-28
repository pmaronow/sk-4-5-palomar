module
public import SKUpper.Route.Marked.TiedFirstRankAlgebra

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical BigOperators

namespace SKUpper.Route.TiedFirstRank

open TaggedLaterV3

set_option backward.isDefEq.respectTransparency false

def replaceArm (base : Fin 4 → ℝ × ℝ) (i : Fin 4) (u : ℝ × ℝ) (k : Fin 4) : ℝ × ℝ :=
  if k = i then u else base k

def pairRow (raw : ℝ × ℝ) (i j : Fin 4) (u v : ℝ × ℝ) : ℝ :=
  childPairCoefficient (List.ofFn (replaceArm (replaceArm (originalChildJet raw) j v) i u))

def oneTagRow (raw : ℝ × ℝ) (i : Fin 4) (u : ℝ × ℝ) : ℝ :=
  childPairCoefficient (List.ofFn (replaceArm (originalChildJet raw) i u) ++ [raw])

def twoTagRow (raw : ℝ × ℝ) : ℝ :=
  childPairCoefficient (List.ofFn (originalChildJet raw) ++ [raw,raw])

def subJet (u v : ℝ × ℝ) : ℝ × ℝ := (u.1-v.1,u.2-v.2)

theorem pairRow_swap (raw : ℝ × ℝ) {i j : Fin 4}
    (hij : i ≠ j) (u v : ℝ × ℝ) :
    pairRow raw i j u v = pairRow raw j i v u := by
  unfold pairRow
  congr 2
  funext k
  by_cases h : k = i
  · subst k
    simp [replaceArm,hij]
  · by_cases h' : k = j
    · subst k
      simp [replaceArm,h]
    · simp [replaceArm,h,h']

theorem pairRow_sub_left (raw : ℝ × ℝ) (i j : Fin 4) (u u' v : ℝ × ℝ) :
    pairRow raw i j (subJet u u') v = pairRow raw i j u v - pairRow raw i j u' v := by
  have h := coefficient_update_sub (replaceArm (originalChildJet raw) j v) i [] u u'
  simp only [List.append_nil] at h
  exact h

theorem pairRow_sub_right (raw : ℝ × ℝ) {i j : Fin 4} (hij : i ≠ j)
    (u v v' : ℝ × ℝ) :
    pairRow raw i j u (subJet v v') = pairRow raw i j u v - pairRow raw i j u v' := by
  rw [pairRow_swap raw hij u (subJet v v'),pairRow_sub_left,
    pairRow_swap raw (Ne.symm hij) v u,pairRow_swap raw (Ne.symm hij) v' u]

theorem oneTagRow_sub (raw : ℝ × ℝ) (i : Fin 4) (u v : ℝ × ℝ) :
    oneTagRow raw i (subJet u v) = oneTagRow raw i u - oneTagRow raw i v :=
  coefficient_update_sub (originalChildJet raw) i [raw] u v

theorem firstRows_eq_signed (m : ℝ) (raw tested introduced : ℝ × ℝ)
    (old avg : Fin 4 → ℝ × ℝ)
    (hCenter : ∀ i, subJet (old i) (avg i) = selectedChildJet tested introduced i) :
    (∑ i, ∑ j, if i = j then 0 else pairRow raw i j (old i) (old j)) -
      2 * ((3*m) * ∑ i, oneTagRow raw i (old i) +
        ∑ i, ∑ j, if i = j then 0 else pairRow raw i j (old i) (avg j)) +
      ((3*m)^2 * twoTagRow raw + 2*(3*m) * ∑ i, oneTagRow raw i (avg i) +
        ∑ i, ∑ j, if i = j then 0 else pairRow raw i j (avg i) (avg j)) +
      m*(3*m)*twoTagRow raw = firstRows m raw tested introduced := by
  classical
  have hlocal (i j : Fin 4) (h : i ≠ j) :
      childPairCoefficient (List.ofFn fun k : Fin 4 =>
        if k = i ∨ k = j then selectedChildJet tested introduced k else originalChildJet raw k) =
      pairRow raw i j (subJet (old i) (avg i)) (subJet (old j) (avg j)) := by
    unfold pairRow
    congr 2
    funext k
    by_cases hi : k = i
    · subst k
      simp [replaceArm,hCenter]
    · by_cases hj : k = j
      · subst k
        simp [replaceArm,hCenter,hi]
      · simp [replaceArm,hi,hj]
  have hTag (i : Fin 4) :
      childPairCoefficient (List.ofFn (fun k : Fin 4 =>
        if k = i then selectedChildJet tested introduced k else originalChildJet raw k) ++ [raw]) =
      oneTagRow raw i (subJet (old i) (avg i)) := by
    unfold oneTagRow
    apply congrArg childPairCoefficient
    apply congrArg (· ++ [raw])
    apply congrArg List.ofFn
    funext k
    by_cases h : k = i
    · subst k
      simp [replaceArm,hCenter]
    · simp [replaceArm,h]
  have hcross :
      (∑ i, ∑ j, if i = j then 0 else pairRow raw i j (avg i) (old j)) =
      ∑ i, ∑ j, if i = j then 0 else pairRow raw i j (old i) (avg j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [h,Ne.symm h,ite_false,pairRow_swap raw (Ne.symm h)]
  have hsum :
      (∑ i, ∑ j, if i = j then 0 else childPairCoefficient (List.ofFn fun k : Fin 4 =>
        if k = i ∨ k = j then selectedChildJet tested introduced k else originalChildJet raw k)) =
      (∑ i, ∑ j, if i = j then 0 else pairRow raw i j (old i) (old j)) -
      (∑ i, ∑ j, if i = j then 0 else pairRow raw i j (old i) (avg j)) -
      (∑ i, ∑ j, if i = j then 0 else pairRow raw i j (avg i) (old j)) +
      (∑ i, ∑ j, if i = j then 0 else pairRow raw i j (avg i) (avg j)) := by
    simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simp only [h,ite_false,hlocal i j h,pairRow_sub_left,pairRow_sub_right raw h]
      ring
  unfold firstRows
  simp only [hsum,hcross,hTag,oneTagRow_sub,Finset.sum_sub_distrib,twoTagRow]
  ring

end SKUpper.Route.TiedFirstRank
