module
public import LowerForkEvents
public import LowerForkArithmetic
public import SKUpper.W.K_5_3c_marginals_bd8a030d69d3.Main

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal InnerProductSpace

namespace SKSharp.Path
noncomputable section

private theorem inner_spin_overlap (D : Trial) (p t : MomentBranch D) :
    ⟪branchSpin D p,branchSpin D t⟫_ℝ = overlap D.N p.2 t.2 := by
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  unfold branchSpin overlap
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow,Real.sq_sqrt hn.le]
  simp only [spinVector,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,mul_comm]
  ring

theorem replicaReplacement_tail {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a b : Level} (hab : a < b) {H : ℝ} (hH : 0 < H) (k : ℕ) {e e' : ℝ≥0∞}
    (hentr : (law D) {ω | H < |‖x D a ω‖^2-expectedSelfOverlap D a|} ≤ e)
    (hpair : (law D) {ω | atypicalMotion H (x D a ω) (x D b ω)} ≤ e') :
    (replicaLaw D a) {z | 6*H < |overlap D.N z.2.1 z.2.2-expectedSelfOverlap D a|} ≤
      e + 2*e' + 2*ENNReal.ofReal
        (10*k.factorial*(432/elapsedClock D a b)^k/((H/2)^2)^k) := by
  let P := momentForkLaw D a b
  let c := expectedSelfOverlap D a
  let X (w : ForkPoint D) := x D a w.1
  let Z₁ (w : ForkPoint D) := branchMean D b w.2.1
  let Z₂ (w : ForkPoint D) := branchMean D b w.2.2
  let Y₁ (w : ForkPoint D) := branchSpin D w.2.1
  let Y₂ (w : ForkPoint D) := branchSpin D w.2.2
  let A : Set (ForkPoint D) := {w | H < |‖X w‖^2-c|}
  let B₁ : Set (ForkPoint D) := {w | atypicalMotion H (X w) (Z₁ w)}
  let B₂ : Set (ForkPoint D) := {w | atypicalMotion H (X w) (Z₂ w)}
  let C₁ : Set (ForkPoint D) := {w | H < |⟪Y₂ w,Y₁ w-Z₁ w⟫_ℝ|}
  let C₂ : Set (ForkPoint D) := {w | H < |⟪Z₁ w,Y₂ w-Z₂ w⟫_ℝ|}
  let T : Set (ForkPoint D) := {w | 6*H < |⟪Y₁ w,Y₂ w⟫_ℝ-c|}
  let K := ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b)^k/((H/2)^2)^k)
  have hA : P A ≤ e := (fork_entrance_event hN hρ hab.le H).le.trans hentr
  have hb := fork_motion_events hN hρ hab.le H
  have hB₁ : P B₁ ≤ e' := hb.1.le.trans hpair
  have hB₂ : P B₂ ≤ e' := hb.2.le.trans hpair
  have hC₁ : P C₁ ≤ K := by
    have h := (siblingProjectionTail hN hρ hab (half_pos hH) k
      (branchSpin D) (branchSpin_measurable D) (fun z => le_of_eq (branchSpin_norm D z))).1
    rwa [mul_div_cancel₀ H (by norm_num : (2:ℝ) ≠ 0)] at h
  have hC₂ : P C₂ ≤ K := by
    have h := (siblingProjectionTail hN hρ hab (half_pos hH) k
      (branchMean D b) (branchMean_measurable D b) (branchMean_norm D b)).2
    rwa [mul_div_cancel₀ H (by norm_num : (2:ℝ) ≠ 0)] at h
  have hsub : T ⊆ A ∪ (B₁ ∪ B₂) ∪ (C₁ ∪ C₂) := by
    intro w hw
    by_contra h
    simp only [mem_union,not_or,mem_ofPred_eq,not_lt,A,B₁,B₂,C₁,C₂,atypicalMotion] at h
    have ht := LowerTruncation.overlap_replacement h.1.1 h.1.2.1.1 h.1.2.2.1
      h.1.2.1.2 h.1.2.2.2 h.2.1 h.2.2
    exact (not_lt.mpr ht) hw
  let f (w : ForkPoint D) := (w.1,w.2.1.2,w.2.2.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_snd.fst).prodMk
      (measurable_snd.comp measurable_snd.snd))
  have hm : P.map f = replicaLaw D a :=
    (SKUpper.W.K_5_3c_marginals_bd8a030d69d3.main native.spin vectorLawNative
      D hN hρ a b hab.le).2.1
  let S : Set (Sample D × (Configuration D.N × Configuration D.N)) :=
    {z | 6*H < |overlap D.N z.2.1 z.2.2-c|}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const
      ((measurable_of_finite (fun w : Configuration D.N × Configuration D.N =>
        overlap D.N w.1 w.2-c)).comp measurable_snd).abs
  have hpre : f ⁻¹' S = T := by
    ext w
    change (6*H < |overlap D.N w.2.1.2 w.2.2.2-c|) ↔
      (6*H < |⟪Y₁ w,Y₂ w⟫_ℝ-c|)
    change _ ↔ 6*H < |⟪branchSpin D w.2.1,branchSpin D w.2.2⟫_ℝ-c|
    rw [inner_spin_overlap]
  change (replicaLaw D a) S ≤ _
  rw [← hm,Measure.map_apply hf hS,hpre]
  calc
    _ ≤ P (A ∪ (B₁ ∪ B₂) ∪ (C₁ ∪ C₂)) := measure_mono hsub
    _ ≤ (e+(e'+e'))+(K+K) := (measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add hA
        ((measure_union_le _ _).trans (add_le_add hB₁ hB₂))))
        ((measure_union_le _ _).trans (add_le_add hC₁ hC₂)))
    _ = _ := by rw [two_mul,two_mul]

end
end SKSharp.Path
