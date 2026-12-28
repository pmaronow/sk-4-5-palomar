module
public import SKUpper.Route.Marked.GraftObservation
public import SKUpper.Route.Marked.NativeContactTable
public import SKUpper.Route.Marked.RetainedOriginalRanks
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import Batteries.Tactic.OpenPrivate

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore MeasureTheory Set
open private appendLabel freshLabels_injective oldFresh_labelPattern from SKUpper.MarkedAdapters.RoundedRankLawV4
open private sourceMesh_fixes_vertex from SKUpper.MarkedAdapters.RetainedFiveGaussianV4

namespace SKUpper.Route.MarkedHeat

@[expose] public def graftMeetObservation (D : Trial) {k : ℕ} {H : HistoryTree k}
    (R : CascadeRow ((D.N-1)+2)) (B : AddressedAppend H) (G : OriginalTree B.arity)
    (F : Level → ((Fin k ⊕ Bool) → SourceSpin D) → ℝ) : ℝ :=
  labeledGraftObservation D R B G (F (meetLevel G.level (G.labels B.first) (G.labels B.second)))

private theorem observe {D : Trial} {k : ℕ} {H : HistoryTree k} {R : CascadeRow ((D.N-1)+2)}
    (hr : AdmissibleRow R) (A B : AddressedAppend H) (j : ℕ)
    (F : Level → ((Fin k ⊕ Bool) → SourceSpin D) → ℝ)
    (sameLabels : ∀ i l, testedLabel A i = testedLabel A l ↔ testedLabel B i = testedLabel B l)
    (meet : ∀ i l, retainedTestedMeet A j i l = nativeTestedMeet B i l) :
    graftMeetObservation D R A ((sourceMesh H.original).tree A.after.original j) F =
      graftMeetObservation D R B B.after.original F := by
  unfold graftMeetObservation
  let G := (sourceMesh H.original).tree A.after.original j
  have he : meetLevel G.level (G.labels A.first) (G.labels A.second) =
      meetLevel B.after.original.level (B.after.original.labels B.first) (B.after.original.labels B.second) :=
    meet (.inr false) (.inr true)
  rw [he]
  exact retainedGraftObservation_eq D R hr A B j _ _ sameLabels meet

private theorem label_eq {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (u : Fin k ⊕ Bool) :
    testedLabel B u = appendLabel B u := by rcases u with i | (_|_) <;> rfl

private theorem bothFresh {k : ℕ} {H : HistoryTree k} (A B : AddressedAppend H)
    {v z : Fin (A.after.vertices+1)} {v' z' : Fin (B.after.vertices+1)}
    (a₁ : FreshExit A v A.first) (a₂ : FreshExit A z A.second)
    (b₁ : FreshExit B v' B.first) (b₂ : FreshExit B z' B.second) (i l : Fin k ⊕ Bool) :
    testedLabel A i = testedLabel A l ↔ testedLabel B i = testedLabel B l := by
  simp only [label_eq]
  exact (freshLabels_injective A a₁ a₂).eq_iff.trans (freshLabels_injective B b₁ b₂).eq_iff.symm

public theorem addressChoice_retained {k : ℕ} (D : Trial) (H : HistoryTree k) (j : ℕ)
    (a : AddressChoice H.vertices) (ha : legalChoice D H.skeleton a) :
    retainedAddress H j (choiceAddress D H.skeleton a) =
      choiceAddress (roundedTrialV5 D (sourceMesh H.original) j) H.skeleton a := by
  cases a with
  | inl i =>
    simp only [choiceAddress,retainedAddress,sourceMesh_fixes_vertex]
  | inr z =>
    rcases z with ⟨i,w⟩
    have hw := ha.1
    simp only [choiceAddress,retainedAddress,freeQuantile_retained_original D H j w ⟨hw.1,hw.2.le⟩]

public theorem fiveNativeObservations (D : Trial) {k : ℕ} (H : HistoryTree k) (j : ℕ)
    (R : CascadeRow ((D.N-1)+2)) (hr : AdmissibleRow R)
    (A : AddressedSource D H) (ga : CanonicalAppendGeometry A)
    (B : AddressedSource (roundedTrialV5 D (sourceMesh H.original) j) H) (gb : CanonicalAppendGeometry B)
    (F : Level → ((Fin k ⊕ Bool) → SourceSpin D) → ℝ) :
    let M := sourceMesh H.original
    let onMesh := fun C : AddressedAppend H => graftMeetObservation D R C (M.tree C.after.original j) F
    let toNative := fun C : AddressedAppend H => graftMeetObservation D R C C.after.original F
    (∀ i l (ne : i ≠ l), onMesh (A.oldPair i l ne) = toNative (B.oldPair i l ne)) ∧
    (∀ i a, legalChoice D H.skeleton a → onMesh (A.oldFresh i a) = toNative (B.oldFresh i a)) ∧
    (∀ a b, legalChoice D H.skeleton a → legalChoice D H.skeleton b →
      onMesh (A.separate a b) = toNative (B.separate a b)) ∧
    (∀ a, legalChoice D H.skeleton a → onMesh (A.same a) = toNative (B.same a)) ∧
    (∀ a w, legalChoice D H.skeleton a → w ∈ Ioo 0 (1-D.s) →
      M.round j (choiceAddress D H.skeleton a).2 < M.round j (freeQuantile D w) →
      onMesh (A.branch a w) = toNative (B.branch a w)) := by
  let D' := roundedTrialV5 D (sourceMesh H.original) j
  have hlegal (a : AddressChoice H.vertices) := (retained_legalChoice_iff D H j a).mpr
  have haddr := addressChoice_retained D H j
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i l ne
    apply observe hr _ _ j F
    · let owner : Fin k ⊕ Bool → Fin k := Sum.elim id (fun b => if b then l else i)
      have role {d : Trial} (C : AddressedSource d H) (g : CanonicalAppendGeometry C)
          (w : Fin k ⊕ Bool) : testedLabel (C.oldPair i l ne) w = (C.oldPair i l ne).keep.spin (owner w) := by
        rcases w with w | (_|_)
        · rfl
        · exact (g.1 i l ne).1
        · exact (g.1 i l ne).2.1
      intro u v
      rw [role A ga,role A ga,role B gb,role B gb]
      exact (A.oldPair i l ne).keep.spin_injective.eq_iff.trans (B.oldPair i l ne).keep.spin_injective.eq_iff.symm
    · exact fun u v => (oldPair_retained_contacts D A ga j i l ne u v).trans
        (oldPair_native_contacts D' B gb i l ne u v).symm
  · intro i a ha
    apply observe hr _ _ j F
    · obtain ⟨_,_,fa,ea,_,_⟩ := ga.2.1 i a ha
      obtain ⟨_,_,fb,eb,_,_⟩ := gb.2.1 i a (hlegal a ha)
      intro u v
      simp only [label_eq]
      exact (oldFresh_labelPattern _ fa ea u v).trans (oldFresh_labelPattern _ fb eb u v).symm
    · intro u v
      simp only [oldFresh_retained_contacts D A ga j i a ha,haddr a ha,
        oldFresh_native_contacts D' B gb i a (hlegal a ha),D']
  · intro a b ha hb
    apply observe hr _ _ j F
    · obtain ⟨_,_,_,_,e₁,e₂,_,_,_⟩ := ga.2.2.1 a b ha hb
      obtain ⟨_,_,_,_,f₁,f₂,_,_,_⟩ := gb.2.2.1 a b (hlegal a ha) (hlegal b hb)
      exact bothFresh _ _ e₁ e₂ f₁ f₂
    · intro u v
      simp only [separate_retained_contacts D A ga j a b ha hb,haddr a ha,haddr b hb,
        separate_native_contacts D' B gb a b (hlegal a ha) (hlegal b hb),D']
  · intro a ha
    apply observe hr _ _ j F
    · obtain ⟨_,_,e₁,e₂,_,_,_⟩ := ga.2.2.2.1 a ha
      obtain ⟨_,_,f₁,f₂,_,_,_⟩ := gb.2.2.2.1 a (hlegal a ha)
      exact bothFresh _ _ e₁ e₂ f₁ f₂
    · intro u v
      simp only [same_retained_contacts D A ga j a ha,haddr a ha,same_native_contacts D' B gb a (hlegal a ha),D']
  · intro a w ha hw act
    have ht := ((sourceMesh H.original).monotone j).reflect_lt act
    have hq := freeQuantile_retained_original D H j w ⟨hw.1,hw.2.le⟩
    have ht' : (choiceAddress D' H.skeleton a).2 < freeQuantile D' w := by
      rw [← haddr a ha,hq]; exact act
    apply observe hr _ _ j F
    · obtain ⟨_,_,_,_,_,_,_,e₁,e₂,_,_,_⟩ := ga.2.2.2.2.1 a w ha hw ht
      obtain ⟨_,_,_,_,_,_,_,f₁,f₂,_,_,_⟩ := gb.2.2.2.2.1 a w (hlegal a ha) hw ht'
      exact bothFresh _ _ e₁ e₂ f₁ f₂
    · intro u v
      simp only [future_retained_contacts D A ga j a w ha hw act,haddr a ha,
        future_native_contacts D' B gb a w (hlegal a ha) hw ht',D',hq]

end SKUpper.Route.MarkedHeat
