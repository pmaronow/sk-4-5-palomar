module
public import SX.Move.Statements.Center
public import EnergyPhysicalWeak

public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Thermal
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

theorem moveCenterMarginal_of_parts (hn : MoveNamesStatement)
    (htm : MoveCenterTrimStatement) (hf : MoveCenterForwardStatement) :
    MoveCenterMarginalStatement := by
  intro D ht j x v hx hv F
  have hN (k : ℕ) (y : JointTimes k) : (jointTree y).labels.Nodup := by
    rw [hn k y]
    exact (active ∅).nodup
  have hm : ∀ o ∈ moveSideNames j, o ∈ (jointTree (moveStage x v)).labels := by
    intro o ho
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ho
    rw [hn]
    exact active_original ∅ (movePromote a)
  refine (CompactTree.eval_trim (trialCompleted D ht) D.profile.val D.s (hf j x v hx hv)
    (hN _ _) hm ((htm j).2 x v) (fun z => F (old z ∘ movePromote)) ?_).trans ?_
  · intro z z' hz
    exact congrArg F (funext fun a => hz _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))
  · exact CompactTree.namedEval_rename_on_range (trialCompleted D ht) D.profile.val D.s
      (jointTree x) (renameObserved movePromote) (renameObserved_injective (htm j).1)
      (hN _ _) (fun z => F (old z))

theorem moveCenterOld_of_spine (hs : SpineReadoutStatement) : MoveCenterOldStatement := by
  intro D ht hN hc hm j x hx F hF T
  have hr := hs D ht hN hc hm j
  constructor
  · intro r hr'
    exact (hr x hx F hF).2.1.trans (hr (x.1,r) hr' F hF).2.1.symm
  · have h := hr x hx (fun _ => 1) (fun _ _ _ => rfl)
    have hOne : jointSideAverage D x (fun _ => 1) = fun _ => 1 := by
      let _ := (comb (jointPast x.1)).trialSideKernel_markov D
      have hunit (ω : Sample D) :
          (∫ _, (1 : ℝ) ∂(comb (jointPast x.1)).trialSideKernel D ω) = 1 := by
        rw [integral_const, probReal_univ, one_smul]
      funext ω
      exact hunit ω
    have hY := h.2.1
    have hX := h.2.2
    rw [hOne] at hY hX
    have hzero : (∫ ω : Path.Point D, centeredSelf D x.2 ω ∂Path.law D) = 0 :=
      (Energy.integral_measure_completion (physicalLaw D) (centeredSelf D x.2)
        (mcq D x.2)).trans (c_mean D x.2)
    rw [hY] at hX
    simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul, hzero] at hX
    exact sub_eq_zero.mp hX

theorem moveCenterChild_of_parts (hp : MoveCenterMarginalStatement)
    (hl : MoveCenterLinearStatement) (hi : MoveChildIgnoreStatement) :
    MoveCenterChildStatement := by
  intro D ht j x hx G hG v hv c T J
  refine ⟨hi D j x G hG c, ?_⟩
  have hJ : J = fun z => (c • moveCurrentProduct D x G) (z ∘ movePromote) := by
    funext z
    have he : G ((z ∘ moveSend) ∘ jointInclusion (JointName j)) = G (z ∘ movePromote) := by
      apply hG
      rintro ⟨_|k, b⟩ ha hb
      · cases b
        · exact (ha rfl).elim
        · exact (hb rfl).elim
      · rfl
    exact congrArg (fun t => c * (t * centeredDrawOverlap D x.2
      (z (some (Fin.last j),false), z (some (Fin.last j),true)))) he
  rw [hJ]
  exact (hp D ht j x v hx.1 hv.1 _).trans (hl D ht j x G c).1

theorem moveCenterNormalized_of_parts (ho : MoveCenterOldStatement)
    (hc : MoveCenterChildStatement) (hl : MoveCenterLinearStatement) :
    MoveCenterNormalizedStatement := by
  intro D ht hN hclock hm j x hx F hF T Y G
  have hG : IgnoresMovingPair (D := D) G (none,false) (none,true) :=
    fun z z' hz => congrArg (· - Y) (hF z z' hz)
  have hLin := hl D ht.1 j x F Y
  have hzero : jointExpect D ht.1 T G = 0 := hLin.2.1.trans (sub_self Y)
  have hraw := (ho D ht hN hclock hm j x hx F hF).2
  refine ⟨hG, hzero, ?_⟩
  intro w _hw v hv J
  obtain ⟨hignore, hchild⟩ := hc D ht.1 j x hx G hG v hv w⁻¹
  refine ⟨hignore, ?_, ?_⟩
  · intro z
    rw [div_eq_inv_mul]
    exact congrArg (w⁻¹ * ·) (sub_mul _ _ _)
  · refine hchild.trans ?_
    rw [hzero, mul_zero, sub_zero, div_eq_inv_mul]
    refine congrArg (w⁻¹ * ·) (hLin.2.2.trans ?_)
    exact congrArg (jointExpect D ht.1 T (timesOverlap F (none,false) (none,true)) - ·)
      ((congrArg (Y * ·) hraw).trans (mul_comm Y _))

theorem moveCenter_of_parts (he : ExpandStatement) (hn : MoveNamesStatement)
    (hi : MoveChildIgnoreStatement) (hp : MoveCenterPartsStatement) : MoveCenterStatement := by
  have ho := moveCenterOld_of_spine he.2.2.1
  have hm := moveCenterMarginal_of_parts hn hp.1 hp.2.1
  have hc := moveCenterChild_of_parts hm hp.2.2 hi
  exact ⟨ho, hc, moveCenterNormalized_of_parts ho hc hp.2.2⟩

end
end SKSharp
