module
public import SX.Errors.Statements.Run

namespace SKSharp.Errors.Proofs

open scoped Classical
open Multiset
open SKSharp.Heat SKSharp.Scalar

private theorem errNotBothCons {X : Type} (x a b : X) (hxa : x ≠ a) (hxb : x ≠ b)
    (T M : SKSharp.Heat.CompactTree X) (hT : ¬(a ∈ T.labels ∧ b ∈ T.labels))
    (hM : M.labels = x ::ₘ T.labels) : ¬(a ∈ M.labels ∧ b ∈ M.labels) := by
  rintro ⟨h1, h2⟩
  rw [hM, Multiset.mem_cons] at h1 h2
  exact hT ⟨h1.resolve_left (fun e => hxa e.symm), h2.resolve_left (fun e => hxb e.symm)⟩

private theorem errChooseSepCongr {X : Type} (w : SKSharp.Heat.CompactWeights) (x a b : X)
    (p : SKSharp.Heat.ClockLevel) (hxa : x ≠ a) (hxb : x ≠ b)
    (P : SKSharp.Heat.CompactForest X) :
    separatedAtFork a b P → ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X, separatedAtFork a b U → U.length = P.length → F U = G U) →
      SKSharp.Heat.CompactTree.chooseChildren w x p P F =
        SKSharp.Heat.CompactTree.chooseChildren w x p P G := by
  induction P using SKSharp.Heat.CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => intro _ F G _; rfl
  | cons T ts _ ih =>
    intro hP F G h
    have hT : ¬(a ∈ T.labels ∧ b ∈ T.labels) := hP.1
    have hts : separatedAtFork a b ts := hP.2
    rw [SKSharp.Heat.CompactTree.chooseChildren, SKSharp.Heat.CompactTree.chooseChildren]
    congr 1
    · apply SKSharp.Heat.CompactTree.choose_congr_on_labels
      intro U hU
      exact h (SKSharp.Heat.CompactForest.cons U ts)
        ⟨errNotBothCons x a b hxa hxb T U hT hU, hts⟩ rfl
    · exact ih hts (fun us => F (SKSharp.Heat.CompactForest.cons T us))
        (fun us => G (SKSharp.Heat.CompactForest.cons T us))
        (fun us hus hlen => h (SKSharp.Heat.CompactForest.cons T us) ⟨hT, hus⟩ (by
          show 1 + us.length = 1 + ts.length
          rw [hlen]))

private theorem errSupportAnd {X : Type} (L : (SKSharp.Heat.CompactForest X → ℝ) → ℝ)
    (p q : SKSharp.Heat.CompactForest X → Prop)
    (hp : ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X, p U → F U = G U) → L F = L G)
    (hq : ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X, q U → F U = G U) → L F = L G) :
    ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X, p U ∧ q U → F U = G U) → L F = L G := by
  intro F G h
  have h1 : L F = L (fun U => if p U then F U else G U) := by
    apply hp
    intro U hU
    show F U = if p U then F U else G U
    exact (ite_eq_left hU).symm
  have h2 : L (fun U => if p U then F U else G U) = L G := by
    apply hq
    intro U hU
    show (if p U then F U else G U) = G U
    by_cases hpU : p U
    · exact (ite_eq_left hpU).trans (h U ⟨hpU, hU⟩)
    · exact ite_eq_right hpU
  exact h1.trans h2

public theorem InsideSupport : SKSharp.ErrInsideSupportStatement := by
  intro X w p u v x hxu hxv P hP f g hfg
  have hord : SKSharp.Heat.CompactTree.orderedForest p P := hP.ordered
  have hlater : SKSharp.Heat.CompactTree.forestAfter p P := hP.later
  have hsep : separatedAtFork u v P := hP.apart

  have hA : ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X,
        SKSharp.Heat.CompactTree.orderedForest p U ∧
          SKSharp.Heat.CompactTree.forestLabels U =
            x ::ₘ SKSharp.Heat.CompactTree.forestLabels P → F U = G U) →
      SKSharp.Heat.CompactTree.chooseChildren w x p P F =
        SKSharp.Heat.CompactTree.chooseChildren w x p P G :=
    fun F G h => SKSharp.Heat.CompactForest.chooseChildren_congr_ordered_labels w x p P hord F G
      (fun ds h1 h2 => h ds ⟨h1, h2⟩)

  have hB : ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X,
        SKSharp.Heat.CompactTree.forestAfter p U ∧
          SKSharp.Heat.CompactTree.forestLabels U =
            x ::ₘ SKSharp.Heat.CompactTree.forestLabels P → F U = G U) →
      SKSharp.Heat.CompactTree.chooseChildren w x p P F =
        SKSharp.Heat.CompactTree.chooseChildren w x p P G :=
    fun F G h => SKSharp.Heat.CompactTree.chooseForest_congr_after_labels w x p p le_rfl P hlater F G
      (fun ds h1 h2 => h ds ⟨h1, h2⟩)

  have hC : ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X, U.size ≤ P.size + 2 → F U = G U) →
      SKSharp.Heat.CompactTree.chooseChildren w x p P F =
        SKSharp.Heat.CompactTree.chooseChildren w x p P G :=
    fun F G h => SKSharp.Heat.CompactForest.choose_congr_on_size w x p P F G h

  have hD : ∀ F G : SKSharp.Heat.CompactForest X → ℝ,
      (∀ U : SKSharp.Heat.CompactForest X,
        (U.length = P.length ∧ separatedAtFork u v U) → F U = G U) →
      SKSharp.Heat.CompactTree.chooseChildren w x p P F =
        SKSharp.Heat.CompactTree.chooseChildren w x p P G :=
    fun F G h => errChooseSepCongr w x u v p hxu hxv P hsep F G
      (fun U h1 h2 => h U ⟨h2, h1⟩)
  have hAll := errSupportAnd _ _ _
    (errSupportAnd _ _ _ (errSupportAnd _ _ _ hA hB) hC) hD
  refine hAll f g (fun U hU => ?_)
  obtain ⟨⟨⟨hpA, hpB⟩, hpC⟩, hpD⟩ := hU
  obtain ⟨hpAord, hpAlab⟩ := hpA
  obtain ⟨hpBlat, _⟩ := hpB
  obtain ⟨hlen, hsepU⟩ := hpD
  have hE : SKSharp.errNext p u v x P U := by
    unfold SKSharp.errNext
    exact ⟨⟨hpAord, hpBlat, by rw [hlen]; exact hP.arity, hsepU⟩, hpAlab, hpC⟩
  exact hfg U hE hlen

end SKSharp.Errors.Proofs
