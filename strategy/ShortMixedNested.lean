module
public import ShortMixedGates
public import SitesMarginal

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule Thermal SKSharp.Scalar

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n : ℕ}

local instance : DecidableEq (Name O) := Classical.decEq _

def pairMask (i : ℕ) (x : Name O) : Prop := x=mark i false ∨ x=mark i true

theorem clockGate_true_mul (q : Level) (j : ℕ) (f : CompactTree (Name O) → ℝ) (U : CompactTree (Name O)) :
    clockGateFactor (hardClockGate q) (pairClockGate j true) U*f U =
      retainedSplitTest q (mark j false) (mark j true) f U := by
  by_cases h₁ : U.shareLeaf (mark j false) (mark j true)
  · simp [clockGateFactor,pairClockGate,retainedSplitTest,h₁]
  · by_cases h₂ : U.sharedLevel (mark j false) (mark j true)=q
    · simp [clockGateFactor,pairClockGate,hardClockGate,retainedSplitTest,h₁,h₂]
    · simp [clockGateFactor,pairClockGate,hardClockGate,retainedSplitTest,h₁,h₂]

theorem pairClockGateFactor_trim (q : Level) (i : ℕ) (b : Bool)
    {U V : CompactTree (Name O)} (ho : U.orderedForks) (hU : ∀ ε, U.labels.count (mark i ε)=1)
    (hT : U.trimKeep (pairMask i) = some V) :
    clockGateFactor (hardClockGate q) (pairClockGate i b) U =
      clockGateFactor (hardClockGate q) (pairClockGate i b) V := by
  obtain ⟨hs,hl⟩ := CompactTree.trim_pair_geometry (pairMask i) U V ho
    (Or.inl rfl) (Or.inr rfl) (hU false) (hU true) hT
  unfold clockGateFactor pairClockGate
  dsimp only
  rw [hs,hl]

theorem nestedRetainedRun (w : CompactWeights) (q : Level) (i j : ℕ) (hij : i≠j)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hi : ∀ b, mark i b∉T.labels)
    (f : CompactTree (Name O) → ℝ) :
    T.run w 0 (marks i++marks j) (fun V => clockGateProduct (hardClockGate q)
      [pairClockGate i false,pairClockGate j true] V * f V) =
    T.run w 0 (marks i) (fun U => clockGateFactor (hardClockGate q) (pairClockGate i false) U *
      U.run w 0 (marks j) (retainedSplitTest q (mark j false) (mark j true) f)) := by
  rw [CompactTree.run_append]
  apply run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T ho
  intro U hU _ hL
  have hc (b : Bool) : U.labels.count (mark i b) = 1 := by
    rw [hL,Multiset.count_add,Multiset.count_eq_zero.mpr (hi b),add_zero]
    cases b <;> simp [marks,mark]
  obtain ⟨V,hV⟩ := keep_member (pairMask i) (mark i false) (Or.inl rfl) U
    (Multiset.count_pos.mp (by rw [hc false]; decide))
  rw [← run_mul]
  refine run_congr (keep := pairMask i) w (xs := marks j) ?_ 0 U hU _ _ ?_
  · intro x hx
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [pairMask,mark,Ne.symm hij]
  · intro W hW hTr hWL
    have hcW (b : Bool) : W.labels.count (mark i b) = 1 := by
      rw [hWL,Multiset.count_add,hc b]
      cases b <;> simp [marks,mark,hij]
    have he := (pairClockGateFactor_trim q i false hW hcW (hTr.trans hV)).trans
      (pairClockGateFactor_trim q i false hU hc hV).symm
    change ((clockGateFactor (hardClockGate q) (pairClockGate i false) W) *
      (clockGateFactor (hardClockGate q) (pairClockGate j true) W * 1))*f W = _
    rw [mul_one,he,mul_assoc,clockGate_true_mul]

theorem gatedProductRun_mixed_nested (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (q : Level) (i j : ℕ) (hij : i≠j)
    (hi : ∀ b, mark i b∉T.labels) :
    let A := ({i,j}:Labels)
    let w := CompactWeights.ofFree D.s (freeMeasure D)
    let f (V : CompactTree (Name O)) := scalarFactor Q D.profile.val L A V * productMoment D ht G A V
    gatedProductRun D ht Q G L A q [pairClockGate i false,pairClockGate j true] T (marks i++marks j) =
      T.run w 0 (marks i) (fun U => clockGateFactor (hardClockGate q) (pairClockGate i false) U *
        U.run w 0 (marks j) (retainedSplitTest q (mark j false) (mark j true) f)) :=
  nestedRetainedRun (.ofFree D.s (freeMeasure D)) q i j hij T ho hi _

end
end SKSharp.Heat.Sites
