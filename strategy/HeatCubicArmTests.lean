module
public import HeatCubicForkProduct

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {I X : Type} {k : ℕ} (D : Trial)

abbrev sideSpin (S : Spine X) (ζ : SideOutcome D.N S) (x : X) : Configuration D.N :=
  readName (.fork S.sideShape) ζ x

def pairChild (T : Fin k → CompactTree X) (x y : X) : Option (Fin k) :=
  match activeChild T x with | none => activeChild T y | some i => some i

def armSpin (S : Spine X) (T : Fin k → CompactTree X) (j : Fin k)
    (ζ : SideOutcome D.N S) (v : ForkChild D (T j)) (x : X) : Configuration D.N :=
  if activeChild T x=some j then readName (shapeOf (T j)).1 v x else sideSpin D S ζ x

abbrev fullForkSpin (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (z : Sample D × (SideOutcome D.N S × ForkOutcome D.N (indexedForest T))) (x : X) : Configuration D.N :=
  readName (S.continuationShape (.fork p (indexedForest T))) (S.readPhysicalFork D p (indexedForest T) z) x

theorem sideSpin_eq (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (z : Sample D × (SideOutcome D.N S × ForkOutcome D.N (indexedForest T)))
    (x : X) (hx : x∈S.labels) :
    fullForkSpin D S p T z x=sideSpin D S z.2.1 x :=
  S.readPhysicalFork_sideName D p _ x (S.sideShape_labels ▸ hx)
    (Multiset.nodup_iff_count_le_one.mp hN x) z

theorem sideSpin_eq_of_none (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (z : Sample D × (SideOutcome D.N S × ForkOutcome D.N (indexedForest T)))
    (x : X) (hx : x∈(S.plug (.fork p (indexedForest T))).labels)
    (hSide : activeChild T x=none) :
    fullForkSpin D S p T z x=sideSpin D S z.2.1 x := by
  apply sideSpin_eq D S p T hN z x
  rw [Spine.plug_labels,Multiset.mem_add] at hx
  exact hx.resolve_right ((activeChild_none T x).mp hSide)

theorem armSpin_eq (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (z : Sample D × (SideOutcome D.N S × ForkOutcome D.N (indexedForest T)))
    (x : X) (hx : x∈(S.plug (.fork p (indexedForest T))).labels)
    (j : Fin k) (hArm : activeChild T x=none ∨ activeChild T x=some j) :
    fullForkSpin D S p T z x=armSpin D S T j z.2.1 (forkChildOutcome D T z.2.2 j) x := by
  unfold armSpin
  rcases hArm with h|h
  · rw [h,ite_eq_right (show (none : Option (Fin k))≠some j by simp)]
    exact sideSpin_eq_of_none D S p T hN z x hx h
  · rw [ite_eq_left h]
    have hN' : (forestLabels (indexedForest T)).Nodup := by
      rw [Spine.plug_labels,Multiset.nodup_add] at hN
      exact hN.2.1
    exact indexedChild_readName D S p T hN x j ((activeChild_some T hN' x j).mp h) z

theorem pairChild_none (T : Fin k → CompactTree X) (x y : X) :
    pairChild T x y=none ↔ activeChild T x=none ∧ activeChild T y=none := by
  cases hx : activeChild T x <;> simp only [pairChild,hx,reduceCtorEq,false_and,true_and]

theorem pairChild_split_away (S : Spine X) (p : Level) (T : Fin k → CompactTree X)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (x y : X) (hp : (S.plug (.fork p (indexedForest T))).sharedLevel x y≠p)
    (j : Fin k) (hj : pairChild T x y=some j) :
    (activeChild T x=none ∨ activeChild T x=some j) ∧
      (activeChild T y=none ∨ activeChild T y=some j) := by
  cases he : activeChild T x with
  | none => exact ⟨Or.inl rfl,Or.inr (by simpa only [pairChild,he] using hj)⟩
  | some i =>
    have hei : i=j := by simpa only [pairChild,he,Option.some_inj] using hj
    subst i
    refine ⟨Or.inr rfl,?_⟩
    cases hf : activeChild T y with
    | none => exact Or.inl rfl
    | some r => exact Or.inr (congrArg some (activeChild_of_split_away S p T hN hp he hf).symm)

def exteriorProduct (S : Spine X) (T : Fin k → CompactTree X)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) (ζ : SideOutcome D.N S) : ℝ :=
  G (sideSpin D S ζ) *
    ∏ i ∈ A.filter (fun i => pairChild T (a i) (b i)=none),F i (sideSpin D S ζ (a i)) (sideSpin D S ζ (b i))

def armProduct (S : Spine X) (T : Fin k → CompactTree X)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (j : Fin k) (ζ : SideOutcome D.N S) (v : ForkChild D (T j)) : ℝ :=
  ∏ i ∈ A.filter (fun i => pairChild T (a i) (b i)=some j),
    F i (armSpin D S T j ζ v (a i)) (armSpin D S T j ζ v (b i))

theorem armProduct_eq_one (S : Spine X) (T : Fin k → CompactTree X)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (j : Fin k) (h : ∀ i∈A,pairChild T (a i) (b i)≠some j) :
    ∀ ζ v,armProduct D S T A a b F j ζ v=1 := by
  have H : A.filter (fun i => pairChild T (a i) (b i)=some j)=∅ := Finset.filter_eq_empty_iff.mpr h
  intro ζ v
  rw [armProduct,H,Finset.prod_empty]

end
end SKSharp.Heat.Cubic
