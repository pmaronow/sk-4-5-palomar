module
public import SX.Move.Statements.Seeds

public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank Thermal

theorem moveSeedEval_of_parts (hp : MovePoolStatement) (hc : MoveCenterChildStatement) :
    MoveSeedEvalStatement := by
  intro D n hn hN ht clock hm j x hx G hG T
  obtain ⟨A,Z,h,hpool⟩ := hp D n hn hN ht clock hm j
  refine ⟨hx,hG,A,Z,h,?_⟩
  intro k pool hk he
  obtain ⟨R,R',E,hR,hR',hE,hA⟩ := hpool k pool hk he
  refine ⟨R,R',E,hR,hR',hE,?_⟩
  intro w hw F
  refine ⟨hE.2.2.2 x hx G hG w hw,?_,?_⟩
  · intro v hv
    refine ⟨?_,fun hs => hA _ hs F _⟩
    rw [div_eq_mul_inv,mul_comm]
    exact (hc D ht.1 j x hx G hG v hv w⁻¹).2
  · intro l r hl hlr hr
    have ha := (h.2.2.2.2.2 x hx G hG w hw).2.2
    exact ⟨ha l hl (hlr.trans hr),ha r (hl.trans hlr.le) hr⟩

theorem moveSeed_of_parts (he : ClipSeedStatement) (htr : MoveClipTransportStatement)
    (ho : MoveCenterOldStatement) (hs : MoveSeedEvalStatement) : MoveSeedStatement := by
  intro D n hn hN ht hc hm Q q hq
  have hsize : 2 ≤ D.N := by omega
  constructor
  · have hx : moveMeanTimes q ∈ jointDomain D 0 (· ≤ ·) := by
      simpa [jointDomain,moveMeanTimes] using hq
    have hu : jointExpect D ht.1 (jointTree (moveMeanTimes q)) (fun _ => 1) = 1 := by
      let T := jointTree (moveMeanTimes q)
      let _ := CompactShape.spinLaw_probability (trialCompleted D ht.1) D.profile.val D.s
        (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
      simp only [jointExpect,CompactTree.namedEval,integral_const,probReal_univ,one_smul]
    have h1 := (ho D ht hsize hc hm 0 _ hx (fun _ => 1) (fun _ _ _ => rfl)).2
    have h := hs D n hn hN ht hc hm 0 _ hx (fun _ => 1) (fun _ _ _ => rfl)
    dsimp only at h
    rw [h1,hu,mul_one,sub_self] at h
    exact h
  · intro H hH p hp hqp
    have hx : moveClipTimes p q ∈ jointDomain D 1 (· ≤ ·) := by
      simpa [jointDomain,moveClipTimes,List.ofFn_succ,hqp] using And.intro hq hp
    have hi : IgnoresMovingPair (D := D) (moveClip D H q) (none,false) (none,true) := by
      intro z z' hz
      exact congrArg₂ (centeredPairClipAt D H q) (hz (some 0,false) (by simp) (by simp))
        (hz (some 0,true) (by simp) (by simp))
    obtain ⟨_,_,hy,hx'⟩ := he D ht hsize hc hm H hH q hq p hp hqp
    have hz : jointExpect D ht.1 (jointTree (moveClipTimes p q)) (moveClip D H q) = 0 :=
      (htr D ht.1 p q hqp _).trans hy
    have hcov : jointExpect D ht.1 (jointTree (moveClipTimes p q))
        (timesOverlap (moveClip D H q) (none,false) (none,true)) = clippedCovarianceAt D H p q :=
      (htr D ht.1 p q hqp _).trans hx'
    have h := hs D n hn hN ht hc hm 1 _ hx _ hi
    dsimp only at h
    rw [hcov,hz,mul_zero,sub_zero] at h
    exact ⟨hz,h⟩

end
end SKSharp
