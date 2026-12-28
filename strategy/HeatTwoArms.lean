module
public import HeatTwoUsed

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

variable {S : Spine X} {T : Fin k → CompactTree X} {a b : I → X}
  {i j : I} {r s : Fin k} {p p' : Level}

variable (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ)

def armPair (S : Spine X) (T : Fin k → CompactTree X) (r : Fin k)
    (x y : X) (f : Configuration D.N → Configuration D.N → ℝ)
    (ζ : SideOutcome D.N S) (v : ForkChild D (T r)) : ℝ :=
  f (armSpin D S T r ζ v x) (armSpin D S T r ζ v y)

def armDelta (S : Spine X) (T : Fin k → CompactTree X) (r : Fin k)
    (x y : X) (f : Configuration D.N → Configuration D.N → ℝ)
    (ζ : SideOutcome D.N S) (p p' : Level) (ω : Sample D) : ℝ :=
  compactArm D p' (T r) (armPair D S T r x y f ζ) ω -
    compactArm D p (T r) (armPair D S T r x y f ζ) ω

theorem TwoUsed.swap (h : TwoUsed T a b i j r s) : TwoUsed T a b j i s r :=
  ⟨h.right,h.left,h.diff.symm⟩

theorem TwoUsed.exterior (h : TwoUsed T a b i j r s) (ζ : SideOutcome D.N S) :
    exteriorProduct D S T {i,j} a b F G ζ = G (sideSpin D S ζ) := by
  have he : ({i,j}:Finset I).filter (fun w => pairChild T (a w) (b w)=none)=∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    simp [h.left,h.right]
  rw [exteriorProduct,he,Finset.prod_empty,mul_one]

theorem TwoUsed.first (h : TwoUsed T a b i j r s) (ζ : SideOutcome D.N S) :
    armProduct D S T {i,j} a b F r ζ = armPair D S T r (a i) (b i) (F i) ζ := by
  have he : ({i,j}:Finset I).filter (fun w => pairChild T (a w) (b w)=some r)={i} := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨e|rfl,ht⟩
      · exact e
      exact (h.diff (Option.some.inj (ht.symm.trans h.right))).elim
    rintro rfl
    exact ⟨Or.inl rfl,h.left⟩
  funext z
  rw [armProduct,he,Finset.prod_singleton]
  rfl

theorem TwoUsed.second (h : TwoUsed T a b i j r s) (ζ : SideOutcome D.N S) :
    armProduct D S T {i,j} a b F s ζ = armPair D S T s (a j) (b j) (F j) ζ := by
  rw [Finset.pair_comm]
  exact h.swap.first D F ζ

theorem TwoUsed.summand (h : TwoUsed T a b i j r s) (ζ : SideOutcome D.N S)
    (p p' : Level) (ω : Sample D) :
    let u (t : Level) (m : Fin k) := compactArm D t (T m) (armProduct D S T {i,j} a b F m ζ)
    (trialSideMass D S ζ ω * exteriorProduct D S T {i,j} a b F G ζ) *
      incrementProduct (usedChildren T {i,j} a b) {r,s} (u p') (u p) ω =
    (trialSideMass D S ζ ω * G (sideSpin D S ζ)) *
      (armDelta D S T r (a i) (b i) (F i) ζ p p' ω * armDelta D S T s (a j) (b j) (F j) ζ p p' ω) := by
  intro u
  rw [h.used,two_increments h.diff,h.exterior D F G ζ]
  dsimp only [u]
  rw [h.first D F ζ,h.second D F ζ]
  rfl

end
end SKSharp.Heat.Cubic
