module
public import SX.Short.Statements.Rows
public import SitesRead

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Topology
open SKUpper QuantitativePaper QuantitativeFollowup

private theorem wc_speed_pos {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    0 < SKUpper.scalarSpeed D := by
  obtain ⟨_, _, hs, _⟩ := h
  exact hs

private theorem wc_varianceMap_cont {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    Continuous (SKUpper.varianceMap D) := by
  obtain ⟨_, _, _, ⟨e, he⟩, _⟩ := h
  have hre : SKUpper.varianceMap D = e := funext fun p => (he p).symm
  rw [hre]
  exact e.continuous

private theorem wc_expectedSelfOverlap_cont (D : SKUpper.Trial) :
    Continuous (SKUpper.expectedSelfOverlap D) :=
  QuantitativeFollowup.continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β
    (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)

private theorem wc_imageGamma_cont {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    Continuous (fun p : SKUpper.Level => SKUpper.imageGamma D (SKUpper.varianceMap D p)) := by
  have hpos : 0 < Real.sqrt (SKUpper.scalarSpeed D) :=
    Real.sqrt_pos.2 (wc_speed_pos h)
  have hG : ContinuousOn (SKUpper.imageGamma D) (Set.Icc (0:ℝ) 1) :=
    FRSB.continuousOn_Gamma _ hpos.ne' (SKUpper.imageProfile D)
  have hval : Continuous (fun p : SKUpper.Level => ((SKUpper.varianceMap D p : SKUpper.Level) : ℝ)) :=
    continuous_subtype_val.comp (wc_varianceMap_cont h)
  exact hG.comp_continuous hval (fun p => (SKUpper.varianceMap D p).property)

private theorem wc_imageMultiplier_cont {D : SKUpper.Trial} (h : SKSharp.WeakClock D) :
    Continuous (fun p : SKUpper.Level => SKUpper.imageMultiplier D (SKUpper.varianceMap D p)) := by
  have hd : 0 < SKUpper.scalarSpeed D := wc_speed_pos h
  have hpos : 0 < Real.sqrt (SKUpper.scalarSpeed D) := Real.sqrt_pos.2 hd
  have hEq : SKUpper.imageMultiplier D =
      FRSB.GammaPrime (Real.sqrt (SKUpper.scalarSpeed D)) (SKUpper.imageProfile D) := by
    funext q
    exact HexagonPaper.scalarVarianceK_eq_GammaPrime _ hd _ q
  have hK : ContinuousOn (SKUpper.imageMultiplier D) (Set.Icc (0:ℝ) 1) := by
    rw [hEq]
    exact FRSB.continuousOn_GammaPrime _ hpos.ne' _
  have hval : Continuous (fun p : SKUpper.Level => ((SKUpper.varianceMap D p : SKUpper.Level) : ℝ)) :=
    continuous_subtype_val.comp (wc_varianceMap_cont h)
  exact hK.comp_continuous hval (fun p => (SKUpper.varianceMap D p).property)

private theorem slice_cont {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {V : Set X} {f : X × Y → Z} (hf : ContinuousOn f (V ×ˢ univ)) (y : Y) :
    ContinuousOn (fun x => f (x, y)) V :=
  hf.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const) (fun _ hx => ⟨hx, mem_univ y⟩)

private theorem eq_at_closure {X : Type} [TopologicalSpace X] {U V : Set X} (hUV : U ⊆ V)
    {x0 : X} (hx0 : x0 ∈ V) (hcl : x0 ∈ closure U) {f g : X → ℝ}
    (hf : ContinuousOn f V) (hg : ContinuousOn g V) (h : ∀ x ∈ U, f x = g x) :
    f x0 = g x0 := by
  have : (nhdsWithin x0 U).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hf' : Tendsto f (nhdsWithin x0 U) (nhds (f x0)) := (hf x0 hx0).mono hUV
  have hg' : Tendsto g (nhdsWithin x0 U) (nhds (g x0)) := (hg x0 hx0).mono hUV
  have heq : f =ᶠ[nhdsWithin x0 U] g := by
    filter_upwards [self_mem_nhdsWithin] with x hx using h x hx
  exact tendsto_nhds_unique hf' (hg'.congr' heq.symm)

private theorem cast_back {a b : ℕ} (e : a = b) (c : Fin a → Bool) :
    SKSharp.Heat.CompactRow.castConfiguration e.symm
      (SKSharp.Heat.CompactRow.castConfiguration e c) = c := by
  subst e
  rfl

private theorem cast_perm {a b : ℕ} (e : a = b) (π : Equiv.Perm (Fin b)) :
    ∃ π' : Equiv.Perm (Fin a), ∀ c : Fin b → Bool,
      SKSharp.Heat.CompactRow.castConfiguration e.symm (siteSpinPermutation π c) =
        siteSpinPermutation π' (SKSharp.Heat.CompactRow.castConfiguration e.symm c) := by
  subst e
  exact ⟨π, fun c => rfl⟩

private theorem cast_test {D : SKUpper.Trial} {m : ℕ} (hN : D.N = m + 1) {j : ℕ}
    (G : SKSharp.JointTest j D.N) (hG : SKSharp.Heat.Sites.Invariant G) :
    ∃ Gm : SKSharp.JointTest j (m + 1),
      SKSharp.Heat.Sites.Casts D hN Gm G ∧ SKSharp.Heat.Sites.Invariant Gm := by
  refine ⟨fun v => G (fun o => SKSharp.Heat.CompactRow.castConfiguration hN.symm (v o)), ?_, ?_⟩
  · intro w
    show G (fun o => SKSharp.Heat.CompactRow.castConfiguration hN.symm
      (SKSharp.Heat.CompactRow.castConfiguration hN (w o))) = G w
    exact congrArg G (funext fun o => cast_back hN (w o))
  · intro π v
    obtain ⟨π', hπ'⟩ := cast_perm hN π
    show G (fun o => SKSharp.Heat.CompactRow.castConfiguration hN.symm
        (siteSpinPermutation π (v o))) =
      G (fun o => SKSharp.Heat.CompactRow.castConfiguration hN.symm (v o))
    have hfun : (fun o => SKSharp.Heat.CompactRow.castConfiguration hN.symm
        (siteSpinPermutation π (v o))) =
        fun o => siteSpinPermutation π' (SKSharp.Heat.CompactRow.castConfiguration hN.symm (v o)) :=
      funext fun o => hπ' (v o)
    rw [hfun]
    exact hG π' _

private theorem inv_sub_const {N h : ℕ} (A : SKSharp.JointTest h N) (c : ℝ)
    (hA : SKSharp.Heat.Sites.Invariant A) :
    SKSharp.Heat.Sites.Invariant (fun w => A w - c) := by
  intro π w
  show A (fun o => siteSpinPermutation π (w o)) - c = A w - c
  rw [hA π w]

private theorem foldl_inv {N h : ℕ} {β : Type}
    (F : SKSharp.JointTest h N × β → Fin h → SKSharp.JointTest h N × β)
    (hF : ∀ (a : SKSharp.JointTest h N × β) (i : Fin h),
      SKSharp.Heat.Sites.Invariant a.1 → SKSharp.Heat.Sites.Invariant (F a i).1)
    (l : List (Fin h)) : ∀ (a : SKSharp.JointTest h N × β),
      SKSharp.Heat.Sites.Invariant a.1 → SKSharp.Heat.Sites.Invariant (l.foldl F a).1 := by
  induction l with
  | nil => intro a ha; exact ha
  | cons i l ih => intro a ha; exact ih (F a i) (hF a i ha)

private theorem growth_centered_invariant (D : SKUpper.Trial) (ht : 0 < D.ρ) {h : ℕ}
    (x : SKSharp.JointTimes h) (n seed : ℕ) (clipped : Bool) (H W L : ℝ) :
    SKSharp.Heat.Sites.Invariant (SKSharp.shortGrowthViews D ht x n seed clipped true H W L).1 := by
  unfold SKSharp.shortGrowthViews
  refine inv_sub_const _ _ (foldl_inv _ ?_ _ _ ?_)
  · intro a i ha π w
    simp only [SKSharp.Heat.Sites.overlap_eq]
    rw [ha π w]
  · intro π w
    rfl

private theorem ready_facts {D : SKUpper.Trial} {m : ℕ} {hm : 0 < m}
    {ht : D.ρ ∈ Set.Ioo (0:ℝ) 1} {hc : SKSharp.WeakClock D} {T : SKSharp.ShortTieCharts D}
    (hR : SKSharp.ShortTieReady D m hm ht hc T) {j : ℕ} (hj : 1 ≤ j) :
    SKSharp.jointDomain D j (· ≤ ·) ⊆ closure (SKSharp.jointDomain D j (· < ·)) ∧
    ContinuousOn (T.terms j) (SKSharp.jointDomain D j (· ≤ ·) ×ˢ univ) ∧
    ∀ x ∈ SKSharp.jointDomain D j (· < ·), ∀ G : SKSharp.JointTest j D.N,
      T.terms j (x, G) = SKSharp.jointTerms D ht.1
        (SKSharp.Heat.CompactRow.ofTrial D hm ht hc) SKSharp.shortTiePool 4 x G := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := hR n
  exact ⟨h.1, h.2.1, fun x hx G => (h.2.2.2.2.2.1 x hx G).1⟩

private theorem boundary_point {D : SKUpper.Trial} {m : ℕ} {T : SKSharp.ShortTieCharts D}
    {hm : 0 < m} {hN : D.N = m + 1} {ht : D.ρ ∈ Set.Ioo (0:ℝ) 1} {hc : SKSharp.WeakClock D}
    (hV : SKUpper.VarianceClockMassTransport D)
    (hR : SKSharp.ShortTieReady D m hm ht hc T)
    (hSE : SKSharp.StrictExpansionStatement) (hOT : SKSharp.OrderedTraceStatement)
    {j : ℕ} (hj : 1 ≤ j) {x0 : SKSharp.JointTimes j}
    (hx0 : x0 ∈ SKSharp.jointDomain D j (· ≤ ·))
    {G : SKSharp.JointTest j D.N} (hGinv : SKSharp.Heat.Sites.Invariant G)
    (hign : SKSharp.Heat.Sites.IgnoresMovingPair (D := D) G (none, false) (none, true))
    (hY : SKSharp.jointExpect D ht.1 (SKSharp.jointTree x0) G = 0) :
    T.terms j (x0, G) 0 = 0 ∧
      T.terms j (x0, G) 2 = blend D *
        SKUpper.imageMultiplier D (SKUpper.varianceMap D x0.2) *
        SKSharp.jointExpect D ht.1 (SKSharp.jointTree x0)
          (SKSharp.Heat.Sites.timesOverlap G (none, false) (none, true)) := by
  obtain ⟨hcl, hcont, hterms⟩ := ready_facts hR hj
  have hUV : SKSharp.jointDomain D j (· < ·) ⊆ SKSharp.jointDomain D j (· ≤ ·) := by
    intro x hx
    simp only [SKSharp.jointDomain, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨List.Pairwise.imp (fun h => le_of_lt h) hx.1, hx.2⟩
  obtain ⟨Gm, hcast, hGmInv⟩ := cast_test hN G hGinv
  obtain ⟨-, hOTcont, -⟩ := hOT D m hm hN ht hc hV j 4 SKSharp.shortTiePool
    (by norm_num) (by simp [SKSharp.shortTiePool])

  have hid : ∀ x ∈ SKSharp.jointDomain D j (· < ·),
      T.terms j (x, G) 0 = SKUpper.imageGamma D (SKUpper.varianceMap D x.2) *
          SKSharp.jointExpect D ht.1 (SKSharp.jointTree x) G ∧
      T.terms j (x, G) 2 = blend D * SKUpper.imageMultiplier D (SKUpper.varianceMap D x.2) *
          (SKSharp.jointExpect D ht.1 (SKSharp.jointTree x)
              (SKSharp.Heat.Sites.timesOverlap G (none, false) (none, true)) -
            SKUpper.expectedSelfOverlap D x.2 * SKSharp.jointExpect D ht.1 (SKSharp.jointTree x) G) := by
    intro x hx
    obtain ⟨-, -, -, -, hR0, -, hR2, -, -⟩ :=
      hSE D m hm hN ht hc hV j 4 SKSharp.shortTiePool (by norm_num)
        (by simp [SKSharp.shortTiePool]) x hx (fun _ => (0:ℝ)) Gm G hcast hGmInv hign
    rw [hterms x hx G]
    exact ⟨hR0, hR2⟩

  have hgam : ContinuousOn (fun x : SKSharp.JointTimes j => SKUpper.imageGamma D (SKUpper.varianceMap D x.2))
      (SKSharp.jointDomain D j (· ≤ ·)) :=
    ((wc_imageGamma_cont hc).comp continuous_snd).continuousOn
  have hmul : ContinuousOn (fun x : SKSharp.JointTimes j => SKUpper.imageMultiplier D (SKUpper.varianceMap D x.2))
      (SKSharp.jointDomain D j (· ≤ ·)) :=
    ((wc_imageMultiplier_cont hc).comp continuous_snd).continuousOn
  have hexp : ContinuousOn (fun x : SKSharp.JointTimes j => SKUpper.expectedSelfOverlap D x.2)
      (SKSharp.jointDomain D j (· ≤ ·)) :=
    ((wc_expectedSelfOverlap_cont D).comp continuous_snd).continuousOn
  have hT0 : ContinuousOn (fun x => T.terms j (x, G) 0) (SKSharp.jointDomain D j (· ≤ ·)) :=
    (continuous_apply 0).comp_continuousOn (slice_cont hcont G)
  have hT2 : ContinuousOn (fun x => T.terms j (x, G) 2) (SKSharp.jointDomain D j (· ≤ ·)) :=
    (continuous_apply 2).comp_continuousOn (slice_cont hcont G)
  have hY' : ContinuousOn (fun x => SKSharp.jointExpect D ht.1 (SKSharp.jointTree x) G)
      (SKSharp.jointDomain D j (· ≤ ·)) :=
    slice_cont hOTcont G
  have hX' : ContinuousOn
      (fun x => SKSharp.jointExpect D ht.1 (SKSharp.jointTree x)
        (SKSharp.Heat.Sites.timesOverlap G (none, false) (none, true)))
      (SKSharp.jointDomain D j (· ≤ ·)) :=
    slice_cont hOTcont _
  have hg0 : ContinuousOn
      (fun x : SKSharp.JointTimes j => SKUpper.imageGamma D (SKUpper.varianceMap D x.2) *
          SKSharp.jointExpect D ht.1 (SKSharp.jointTree x) G)
      (SKSharp.jointDomain D j (· ≤ ·)) :=
    hgam.mul hY'
  have hg2 : ContinuousOn
      (fun x : SKSharp.JointTimes j => blend D * SKUpper.imageMultiplier D (SKUpper.varianceMap D x.2) *
          (SKSharp.jointExpect D ht.1 (SKSharp.jointTree x)
              (SKSharp.Heat.Sites.timesOverlap G (none, false) (none, true)) -
            SKUpper.expectedSelfOverlap D x.2 * SKSharp.jointExpect D ht.1 (SKSharp.jointTree x) G))
      (SKSharp.jointDomain D j (· ≤ ·)) :=
    (continuousOn_const.mul hmul).mul (hX'.sub (hexp.mul hY'))
  have h0 := eq_at_closure hUV hx0 (hcl hx0) hT0 hg0 (fun x hx => (hid x hx).1)
  have h2 := eq_at_closure hUV hx0 (hcl hx0) hT2 hg2 (fun x hx => (hid x hx).2)
  refine ⟨?_, ?_⟩
  · simp only [hY, mul_zero] at h0
    exact h0
  · simp only [hY, mul_zero, sub_zero] at h2
    exact h2

public theorem ShortBoundary : SKSharp.ShortBoundaryStatement := by
  intro _hNorm hExp s n x Z _ u _hValid f w _hMarks hStage hHist
  dsimp only [SKSharp.ShortRun.Stage] at hStage
  unfold SKSharp.ShortRun.HistoryLaw at hHist
  unfold SKSharp.ShortRun.Boundary
  intro b
  have hseed : 1 ≤ u.seed := by
    unfold SKSharp.ShortRun.seed
    split <;> norm_num
  have hj : 1 ≤ u.len w := by
    unfold SKSharp.ShortRun.len
    omega
  have hVCMT : SKUpper.VarianceClockMassTransport x.D := x.geometry.2.2.1
  filter_upwards [hStage.2.2, hHist] with z hS hH
  obtain ⟨-, -, -, -, -, -, -, hVb⟩ := hS
  obtain ⟨-, hb⟩ := hH
  obtain ⟨hIgn, hY, hEq⟩ := hb b
  have hGinv : SKSharp.Heat.Sites.Invariant (u.centered f w z) := by
    rw [hEq]
    exact growth_centered_invariant _ _ _ _ _ _ _ _ _
  have hbp := boundary_point (hN := f.size) hVCMT f.ready hExp.2.2.2.1 hExp.2.2.2.2 hj (hVb b)
    hGinv hIgn hY
  obtain ⟨h0, h2⟩ := hbp
  have e1 : (1 - SKSharp.oneSpinGap x.D (u.p w.length b z)) =
      blend x.D * SKUpper.imageMultiplier x.D (SKUpper.varianceMap x.D (u.p w.length b z)) := by
    unfold SKSharp.oneSpinGap
    ring
  refine ⟨h0, ?_⟩
  unfold SKSharp.ShortRun.entry SKSharp.ShortRun.moment
  rw [e1]
  exact h2

end SKSharp.Short.Proofs
