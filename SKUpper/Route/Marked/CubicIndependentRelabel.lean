module
public import SKUpper.Route.Marked.CubicIndependentRankChart
public import SKUpper.Assemblies.VI.ReservedSkeletonRankRelabelV7
public import SKUpper.Marked.SubdivisionPathOrder
import SKUpper.Joint.ContractedMeets
import all SKUpper.Assemblies.III.TaggedEarlierV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon
open scoped Classical

namespace SKUpper.Route.MarkedHeat

open private commonPointGeometry ancestryLevel_lt from SKUpper.Assemblies.III.TaggedEarlierV3

namespace IndependentRankCertificate

variable {H : HistoryTree 2} {q : Level} {w : ℝ} (P : IndependentRankCertificate H q w)

private theorem vertex_level_zero {i : Fin (H.vertices+1)} (hi : H.skeleton.level i = 0) :
    i = 0 := by
  by_contra hn
  have h := (H.skeleton.parentEarlier i hn).2
  rw [hi] at h
  exact h.not_ge (H.skeleton.level (H.skeleton.parent i)).property.1

private theorem terminus_ne_zero (i : Fin 2) : H.skeleton.terminal i ≠ 0 := by
  intro he
  have h := (H.skeleton.ends i).symm.trans ((congrArg H.skeleton.level he).trans H.skeleton.rootLevel)
  exact one_ne_zero h

theorem split_eq_zero : P.split = 0 ↔ q = 0 :=
  ⟨fun h => P.level.symm.trans ((congrArg H.skeleton.level h).trans H.skeleton.rootLevel),
    fun h => vertex_level_zero (P.level.trans h)⟩

include P in
private theorem terminalMeet_level :
    H.skeleton.level (H.testedVertex (0,1)) = q :=
  (commonPointGeometry H.contraction 0 1).1.trans
    ((sameOriginalTerminal_of_contraction _ _ _ _ ⟨H.contraction⟩ 0 1).trans P.meet)

include P in
theorem terminals_eq : H.skeleton.terminal 0 = H.skeleton.terminal 1 ↔ q = 1 := by
  constructor
  · intro he
    simpa only [addressMeet, he, ite_true, min_self] using P.meet.symm
  · intro hq
    have hl := P.terminalMeet_level.trans hq
    obtain ⟨_, h0, h1, _⟩ := commonPointGeometry H.contraction 0 1
    have e0 : H.testedVertex (0,1) = H.skeleton.terminal 0 := by
      by_contra hn
      exact (ancestryLevel_lt h0 hn).ne (hl.trans (H.skeleton.ends 0).symm)
    have e1 : H.testedVertex (0,1) = H.skeleton.terminal 1 := by
      by_contra hn
      exact (ancestryLevel_lt h1 hn).ne (hl.trans (H.skeleton.ends 1).symm)
    exact e0.symm.trans e1

theorem split_eq_terminal (i : Fin 2) : P.split = H.skeleton.terminal i ↔ q = 1 := by
  constructor
  · intro he
    exact P.level.symm.trans ((congrArg H.skeleton.level he).trans (H.skeleton.ends i))
  · intro h
    obtain ⟨j, hj⟩ := H.skeleton.occupied P.split (P.level.trans h)
    rw [← hj]
    have he := P.terminals_eq.2 h
    fin_cases i <;> fin_cases j <;> simp [he]

private theorem split_is_tested : P.split = H.testedVertex (0,1) := by
  have hl := P.terminalMeet_level
  rcases P.vertices (H.testedVertex (0,1)) with h|h|h|h
  · rw [h]
    exact P.split_eq_zero.2 (hl.symm.trans ((congrArg H.skeleton.level h).trans H.skeleton.rootLevel))
  · exact h.symm
  · rw [h]
    exact (P.split_eq_terminal 0).2 (hl.symm.trans ((congrArg H.skeleton.level h).trans (H.skeleton.ends 0)))
  · rw [h]
    exact (P.split_eq_terminal 1).2 (hl.symm.trans ((congrArg H.skeleton.level h).trans (H.skeleton.ends 1)))

theorem parent_split : H.skeleton.parent P.split = 0 := by
  by_cases h : P.split = 0
  · exact h ▸ H.skeleton.rootParent
  have hc := (H.skeleton.parentEarlier P.split h).2
  rcases P.vertices (H.skeleton.parent P.split) with e|e|e|e
  · exact e
  · exact (hc.ne (congrArg H.skeleton.level e)).elim
  · rw [e, H.skeleton.ends] at hc
    exact (hc.not_ge (H.skeleton.level P.split).property.2).elim
  · rw [e, H.skeleton.ends] at hc
    exact (hc.not_ge (H.skeleton.level P.split).property.2).elim

private theorem split_ancestry (i : Fin 2) : onAncestry H.skeleton P.split (H.skeleton.terminal i) := by
  rw [P.split_is_tested]
  obtain ⟨_, h0, h1, _⟩ := commonPointGeometry H.contraction 0 1
  fin_cases i
  · exact h0
  · exact h1

theorem parent_terminal (i : Fin 2) :
    H.skeleton.parent (H.skeleton.terminal i) = if q = 1 then 0 else P.split := by
  have hc := (H.skeleton.parentEarlier _ (terminus_ne_zero i)).2
  rw [H.skeleton.ends] at hc
  rcases P.vertices (H.skeleton.parent (H.skeleton.terminal i)) with e|e|e|e
  · rw [e]
    split_ifs with h
    · rfl
    · have ha := Subdivision.ancestry_parent_of_ne H.skeleton (P.split_ancestry i)
        (fun he => h ((P.split_eq_terminal i).1 he))
      rw [e] at ha
      have hl := Subdivision.ancestor_level H.skeleton ha
      rw [H.skeleton.rootLevel] at hl
      exact (vertex_level_zero (le_antisymm hl (H.skeleton.level P.split).property.1)).symm
  · rw [e]
    split_ifs with h
    · exact (hc.ne ((congrArg H.skeleton.level e).trans (P.level.trans h))).elim
    · rfl
  · rw [e, H.skeleton.ends] at hc
    exact (lt_irrefl _ hc).elim
  · rw [e, H.skeleton.ends] at hc
    exact (lt_irrefl _ hc).elim

private def roster : Fin 4 → Fin (H.vertices+1) := ![0,P.split,H.skeleton.terminal 0,H.skeleton.terminal 1]

private theorem roster_surjective : Function.Surjective P.roster := by
  intro i
  rcases P.vertices i with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

end IndependentRankCertificate

private theorem same_roster_equiv {A B : Type*} (a : Fin 4 → A) (b : Fin 4 → B)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (he : ∀ i j, a i = a j ↔ b i = b j) :
    ∃ f : A ≃ B, ∀ i, f (a i) = b i := by
  let f (x : A) := b (ha x).choose
  have hf (i : Fin 4) : f (a i) = b i := (he _ _).mp (ha (a i)).choose_spec
  have hi : Function.Injective f := by
    intro x y h
    exact (ha x).choose_spec.symm.trans (((he _ _).mpr h).trans (ha y).choose_spec)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨i, rfl⟩ := hb y
    exact ⟨a i, hf i⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩, hf⟩

theorem independentRankCertificate_relabel_exists {H J : HistoryTree 2} {q : Level} {w z : ℝ}
    (P : IndependentRankCertificate H q w) (Q : IndependentRankCertificate J q z) :
    ∃ R : ReservedSkeletonRelabelV7 H.skeleton J.skeleton,
      R.spin = Equiv.refl (Fin 2) ∧ R.vertex P.split = Q.split := by
  have hEq (i j : Fin 4) : P.roster i = P.roster j ↔ Q.roster i = Q.roster j := by
    have hP₀ := P.split_eq_zero
    have hP₁ i := P.split_eq_terminal i
    have hP₂ := P.terminals_eq
    have hQ₀ := Q.split_eq_zero
    have hQ₁ i := Q.split_eq_terminal i
    have hQ₂ := Q.terminals_eq
    have nP (i : Fin 2) : H.skeleton.terminal i ≠ 0 := IndependentRankCertificate.terminus_ne_zero i
    have nQ (i : Fin 2) : J.skeleton.terminal i ≠ 0 := IndependentRankCertificate.terminus_ne_zero i
    have nP' (i : Fin 2) : 0 ≠ H.skeleton.terminal i := (nP i).symm
    have nQ' (i : Fin 2) : 0 ≠ J.skeleton.terminal i := (nQ i).symm
    fin_cases i <;> fin_cases j <;>
      simp [IndependentRankCertificate.roster, hP₀, hP₁, hP₂, hQ₀, hQ₁, hQ₂, nP, nQ, nP', nQ', eq_comm]
  obtain ⟨e, he⟩ := same_roster_equiv P.roster Q.roster P.roster_surjective Q.roster_surjective hEq
  have er : e 0 = 0 := he 0
  have es : e P.split = Q.split := he 1
  have et (i : Fin 2) : e (H.skeleton.terminal i) = J.skeleton.terminal i := by
    fin_cases i
    · exact he 2
    · exact he 3
  refine ⟨⟨e, Equiv.refl _, er, ?_, ?_, et⟩, rfl, es⟩
  · intro i
    rcases P.vertices i with rfl|rfl|rfl|rfl
    · rw [H.skeleton.rootParent, er, J.skeleton.rootParent]
    · rw [P.parent_split, es, Q.parent_split, er]
    · rw [P.parent_terminal, et, Q.parent_terminal]
      split_ifs <;> assumption
    · rw [P.parent_terminal, et, Q.parent_terminal]
      split_ifs <;> assumption
  · intro i
    rcases P.vertices i with rfl|rfl|rfl|rfl
    · rw [er, H.skeleton.rootLevel, J.skeleton.rootLevel]
    · rw [es, P.level, Q.level]
    · rw [et, H.skeleton.ends, J.skeleton.ends]
    · rw [et, H.skeleton.ends, J.skeleton.ends]

end SKUpper.Route.MarkedHeat
