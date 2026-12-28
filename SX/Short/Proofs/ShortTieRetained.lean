module
public import SX.Short.Statements.TiesPair

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

private theorem stp_speed_pos {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    0 < SKUpper.scalarSpeed D := by
  obtain ⟨_, _, hs, _⟩ := h
  exact hs

private theorem stp_varianceMap_continuous {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    Continuous (SKUpper.varianceMap D) := by
  obtain ⟨_, _, _, ⟨e, he⟩, _⟩ := h
  have hre : SKUpper.varianceMap D = e := funext fun p => (he p).symm
  rw [hre]
  exact e.continuous

private theorem stp_eso_continuous (D : SKUpper.Trial) :
    Continuous (SKUpper.expectedSelfOverlap D) :=
  QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
    (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)

private theorem stp_gamma_continuous {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    Continuous (fun p : SKUpper.Level => SKUpper.imageGamma D (SKUpper.varianceMap D p)) := by
  have hpos : 0 < Real.sqrt (SKUpper.scalarSpeed D) :=
    Real.sqrt_pos.2 (stp_speed_pos h)
  have hG : ContinuousOn (SKUpper.imageGamma D) (Set.Icc (0:ℝ) 1) :=
    FRSB.continuousOn_Gamma _ hpos.ne' (SKUpper.imageProfile D)
  have hval : Continuous (fun p : SKUpper.Level => ((SKUpper.varianceMap D p : SKUpper.Level) : ℝ)) :=
    continuous_subtype_val.comp (stp_varianceMap_continuous h)
  exact hG.comp_continuous hval (fun p => (SKUpper.varianceMap D p).property)

private theorem stp_mult_continuous {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    Continuous (fun p : SKUpper.Level => SKUpper.imageMultiplier D (SKUpper.varianceMap D p)) := by
  have hd : 0 < SKUpper.scalarSpeed D := stp_speed_pos h
  have hpos : 0 < Real.sqrt (SKUpper.scalarSpeed D) := Real.sqrt_pos.2 hd
  have hEq : SKUpper.imageMultiplier D =
      FRSB.GammaPrime (Real.sqrt (SKUpper.scalarSpeed D)) (SKUpper.imageProfile D) := by
    funext q
    exact HexagonPaper.scalarVarianceK_eq_GammaPrime _ hd _ q
  have hK : ContinuousOn (SKUpper.imageMultiplier D) (Set.Icc (0:ℝ) 1) := by
    rw [hEq]
    exact FRSB.continuousOn_GammaPrime _ hpos.ne' _
  have hval : Continuous (fun p : SKUpper.Level => ((SKUpper.varianceMap D p : SKUpper.Level) : ℝ)) :=
    continuous_subtype_val.comp (stp_varianceMap_continuous h)
  exact hK.comp_continuous hval (fun p => (SKUpper.varianceMap D p).property)

private theorem stp_slice {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {g : α × β → γ} {s : Set α} {B : Set β}
    (hg : ContinuousOn g (s ×ˢ B)) (b : β) (hb : ∀ a ∈ s, b ∈ B) :
    ContinuousOn (fun a => g (a, b)) s :=
  hg.comp (f := fun a => (a, b)) (ContinuousOn.prodMk continuousOn_id continuousOn_const)
    (fun a ha => ⟨ha, hb a ha⟩)

private noncomputable abbrev stpClipFam (D : SKUpper.Trial) (H : ℝ) (q : SKUpper.Level) (N : ℕ) :
    JointTest 1 N := fun z =>
  SKUpper.clip H (overlap N (z (some 0, false)) (z (some 0, true)) -
    SKUpper.expectedSelfOverlap D q) - UpperFlank.clipMeanAt D H q

private theorem stp_clip_casts (D : SKUpper.Trial) (H : ℝ) (q : SKUpper.Level) (m : ℕ)
    (hN : D.N = m + 1) :
    Heat.Sites.Casts D hN (stpClipFam D H q (m + 1)) (shortTieClip D H q) := by
  unfold Heat.Sites.Casts
  intro z
  simp only [stpClipFam, shortTieClip, UpperFlank.centeredPairClipAt, Function.comp_apply,
    Heat.CompactRow.overlap_cast]

private theorem stp_clip_inv (D : SKUpper.Trial) (H : ℝ) (q : SKUpper.Level) (N : ℕ) :
    Heat.Sites.Invariant (stpClipFam D H q N) := by
  unfold Heat.Sites.Invariant
  intro π z
  simp only [stpClipFam, Heat.Sites.overlap_eq]

private theorem stp_strict_terms (hS : StrictExpansionStatement) (d : ShortTieData)
    (H : ℝ) (q : SKUpper.Level) (x : JointTimes 1)
    (hx : x ∈ jointDomain d.D 1 (· < ·))
    (hign : shortTieIgnores d.D (shortTieClip d.D H q)) :
    jointTerms d.D d.ht.1 (CompactRow.ofTrial d.D d.hm d.ht d.hc) shortTiePool 4 x
        (shortTieClip d.D H q) 0 =
      SKUpper.imageGamma d.D (SKUpper.varianceMap d.D x.2) *
        jointExpect d.D d.ht.1 (jointTree x) (shortTieClip d.D H q) ∧
    jointTerms d.D d.ht.1 (CompactRow.ofTrial d.D d.hm d.ht d.hc) shortTiePool 4 x
        (shortTieClip d.D H q) 2 =
      blend d.D * SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D x.2) *
        (jointExpect d.D d.ht.1 (jointTree x)
            (timesOverlap (shortTieClip d.D H q) (none, false) (none, true)) -
          SKUpper.expectedSelfOverlap d.D x.2 *
            jointExpect d.D d.ht.1 (jointTree x) (shortTieClip d.D H q)) := by
  have hS' := hS d.D d.m d.hm d.hN d.ht d.hc d.mass 1 4 shortTiePool (by norm_num)
    (by simp [shortTiePool]) x hx (fun _ => 0) (stpClipFam d.D H q (d.m + 1))
    (shortTieClip d.D H q) (stp_clip_casts d.D H q d.m d.hN) (stp_clip_inv d.D H q (d.m + 1))
    hign
  obtain ⟨-, -, -, -, h0, -, h2, -, -⟩ := hS'
  exact ⟨h0, h2⟩

public theorem ShortTieRetained : SKSharp.ShortTieRetainedStatement := by
  unfold SKSharp.ShortTieRetainedStatement
  intro hS hO d T hT H W hH q u hmem hign hM
  obtain ⟨hY0, hX0, -⟩ := hM
  obtain ⟨hdense, hterms, -, -, -, hEq, -, -, -⟩ := hT 0
  have hUV : jointDomain d.D 1 (· < ·) ⊆ jointDomain d.D 1 (· ≤ ·) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    exact ⟨List.Pairwise.imp (fun h => le_of_lt h) h1, h2⟩
  obtain ⟨-, hYcont, -⟩ := hO d.D d.m d.hm d.hN d.ht d.hc d.mass 1 4 shortTiePool
    (by norm_num) (by simp [shortTiePool])
  have hYG : ∀ G : JointTest 1 d.D.N, ContinuousOn
      (fun y : JointTimes 1 => jointExpect d.D d.ht.1 (jointTree y) G)
      (jointDomain d.D 1 (· ≤ ·)) :=
    fun G => stp_slice hYcont G (fun _ _ => mem_univ _)
  have hterm : ∀ (i : Fin 8), ContinuousOn
      (fun y : JointTimes 1 => T.terms 1 (y, shortTieClip d.D H q) i)
      (jointDomain d.D 1 (· ≤ ·)) := fun i =>
    (continuous_apply i).comp_continuousOn
      (stp_slice hterms (shortTieClip d.D H q) (fun _ _ => mem_univ _))
  have hgam : Continuous (fun y : JointTimes 1 =>
      SKUpper.imageGamma d.D (SKUpper.varianceMap d.D y.2)) :=
    (stp_gamma_continuous d.hc).comp continuous_snd
  have hmul : Continuous (fun y : JointTimes 1 =>
      SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D y.2)) :=
    (stp_mult_continuous d.hc).comp continuous_snd
  have heso : Continuous (fun y : JointTimes 1 => SKUpper.expectedSelfOverlap d.D y.2) :=
    (stp_eso_continuous d.D).comp continuous_snd
  have hg0 : ContinuousOn (fun y : JointTimes 1 =>
      SKUpper.imageGamma d.D (SKUpper.varianceMap d.D y.2) *
        jointExpect d.D d.ht.1 (jointTree y) (shortTieClip d.D H q))
      (jointDomain d.D 1 (· ≤ ·)) :=
    hgam.continuousOn.mul (hYG (shortTieClip d.D H q))
  have hb : ContinuousOn (fun y : JointTimes 1 =>
      blend d.D * SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D y.2))
      (jointDomain d.D 1 (· ≤ ·)) :=
    (hmul.const_mul (blend d.D)).continuousOn
  have hsub : ContinuousOn (fun y : JointTimes 1 =>
      jointExpect d.D d.ht.1 (jointTree y)
          (timesOverlap (shortTieClip d.D H q) (none, false) (none, true)) -
        SKUpper.expectedSelfOverlap d.D y.2 *
          jointExpect d.D d.ht.1 (jointTree y) (shortTieClip d.D H q))
      (jointDomain d.D 1 (· ≤ ·)) :=
    (hYG (timesOverlap (shortTieClip d.D H q) (none, false) (none, true))).sub
      (heso.continuousOn.mul (hYG (shortTieClip d.D H q)))
  have hg2 : ContinuousOn (fun y : JointTimes 1 =>
      blend d.D * SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D y.2) *
        (jointExpect d.D d.ht.1 (jointTree y)
            (timesOverlap (shortTieClip d.D H q) (none, false) (none, true)) -
          SKUpper.expectedSelfOverlap d.D y.2 *
            jointExpect d.D d.ht.1 (jointTree y) (shortTieClip d.D H q)))
      (jointDomain d.D 1 (· ≤ ·)) :=
    hb.mul hsub
  have eq0 : Set.EqOn (fun y : JointTimes 1 => T.terms 1 (y, shortTieClip d.D H q) 0)
      (fun y : JointTimes 1 =>
        SKUpper.imageGamma d.D (SKUpper.varianceMap d.D y.2) *
          jointExpect d.D d.ht.1 (jointTree y) (shortTieClip d.D H q))
      (jointDomain d.D 1 (· < ·)) := by
    intro x hx
    exact (congrFun (hEq x hx (shortTieClip d.D H q)).1 0).trans
      (stp_strict_terms hS d H q x hx hign).1
  have eq2 : Set.EqOn (fun y : JointTimes 1 => T.terms 1 (y, shortTieClip d.D H q) 2)
      (fun y : JointTimes 1 =>
        blend d.D * SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D y.2) *
          (jointExpect d.D d.ht.1 (jointTree y)
              (timesOverlap (shortTieClip d.D H q) (none, false) (none, true)) -
            SKUpper.expectedSelfOverlap d.D y.2 *
              jointExpect d.D d.ht.1 (jointTree y) (shortTieClip d.D H q)))
      (jointDomain d.D 1 (· < ·)) := by
    intro x hx
    exact (congrFun (hEq x hx (shortTieClip d.D H q)).1 2).trans
      (stp_strict_terms hS d H q x hx hign).2
  have k0 : T.terms 1 ((![q], u), shortTieClip d.D H q) 0 =
      SKUpper.imageGamma d.D (SKUpper.varianceMap d.D u) *
        jointExpect d.D d.ht.1 (jointTree (![q], u)) (shortTieClip d.D H q) :=
    Set.EqOn.of_subset_closure eq0 (hterm 0) hg0 hUV hdense hmem
  have k2 : T.terms 1 ((![q], u), shortTieClip d.D H q) 2 =
      blend d.D * SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D u) *
        (jointExpect d.D d.ht.1 (jointTree (![q], u))
            (timesOverlap (shortTieClip d.D H q) (none, false) (none, true)) -
          SKUpper.expectedSelfOverlap d.D u *
            jointExpect d.D d.ht.1 (jointTree (![q], u)) (shortTieClip d.D H q)) :=
    Set.EqOn.of_subset_closure eq2 (hterm 2) hg2 hUV hdense hmem
  show T.terms 1 ((![q], u), shortTieClip d.D H q) 0 = 0 ∧
    T.terms 1 ((![q], u), shortTieClip d.D H q) 2 =
      blend d.D * SKUpper.imageMultiplier d.D (SKUpper.varianceMap d.D u) *
        clippedCovarianceAt d.D H u q
  refine ⟨?_, ?_⟩
  · rw [k0, hY0, mul_zero]
  · rw [k2, hX0, hY0, mul_zero, sub_zero]

end SKSharp.Short.Proofs
