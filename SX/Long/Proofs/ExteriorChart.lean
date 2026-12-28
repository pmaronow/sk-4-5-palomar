module
public import SX.Long.Statements.Exterior
public import UShortClip
public import SKUpper.W.K_S_SpinCovarianceProcessStatement_1_fe0c2b5bdc95.Main

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter Topology
open SKUpper SKSharp SKSharp.Long SKSharp.Long.Exterior
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Cavity UpperFlank LongTwig
open QuantitativePaper
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c
open scoped Classical

noncomputable section

private theorem clip_cont_p (H : ℝ) : Continuous (SKUpper.clip H) := by
  unfold SKUpper.clip
  fun_prop

private theorem expSelf_cont_p (D : Trial) : Continuous (expectedSelfOverlap D) :=
  QuantitativeFollowup.continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D)

private theorem jsw_cont_p (D : Trial) (hρ : 0 < D.ρ) (z : Sample D)
    (σ : Configuration D.N) :
    Continuous (fun q : Level => jointSpinWeight D q z σ) :=
  shiftedRestartSpinContinuity_of_deps D hρ z.1 σ

private theorem pairClip_cont_p (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (z : Sample D) :
    Continuous (fun q : Level => pairClipAt D H q z) := by
  unfold pairClipAt
  refine continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ => ?_
  have hc : Continuous (fun q : Level => overlap D.N σ τ - expectedSelfOverlap D q) :=
    continuous_const.sub (expSelf_cont_p D)
  exact ((jsw_cont_p D hρ z σ).mul (jsw_cont_p D hρ z τ)).mul ((clip_cont_p H).comp hc)

private theorem clipMean_cont_p (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H) :
    Continuous (clipMeanAt D H) := by
  have := P_prob D
  unfold clipMeanAt
  refine continuous_of_dominated (bound := fun _ => H) (fun q => ?_) (fun q => ?_)
    (integrable_const H) (ae_of_all _ fun z => pairClip_cont_p D hρ H z)
  · exact ((pairClipAt_joint D hρ H).comp measurable_prodMk_left).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]
    exact pairClipAt_abs_le D hH q z

private theorem centered_cont_p (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H)
    (σ τ : Configuration D.N) :
    Continuous (fun q : Level => centeredPairClipAt D H q σ τ) := by
  unfold centeredPairClipAt
  have hc : Continuous (fun q : Level => overlap D.N σ τ - expectedSelfOverlap D q) :=
    continuous_const.sub (expSelf_cont_p D)
  exact ((clip_cont_p H).comp hc).sub (clipMean_cont_p D hρ hH)

private def testOf (D : Trial) (H : ℝ) (s : Level) : JointTest 1 D.N :=
  fun w => centeredPairClipAt D H s (w (some 0, false)) (w (some 0, true))

private theorem testOf_cont_p (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H) :
    Continuous (testOf D H) :=
  continuous_pi fun _ => centered_cont_p D hρ hH _ _

private def xOf (z : LongList) : JointTimes 1 := (fun _ : Fin 1 => z.2, z.1)

private theorem phi_cont_p (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H) :
    Continuous (fun x : JointTimes 1 => (x, testOf D H (x.1 0))) :=
  continuous_id.prodMk ((testOf_cont_p D hρ hH).comp ((continuous_apply 0).comp continuous_fst))

private theorem args_zOf (D : Trial) (H : ℝ) (x : JointTimes 1) :
    args D H (x.2, x.1 0) = (x, testOf D H (x.1 0)) := by
  have h : (fun _ : Fin 1 => x.1 0) = x.1 := funext fun i => by
    fin_cases i
    rfl
  unfold args testOf
  simp only [h]

private theorem ofFn_one' (f : Fin 1 → Level) : List.ofFn f = [f 0] := by
  rw [List.ofFn_succ, List.ofFn_zero]

private theorem mem_joint_lt (D : Trial) (x : JointTimes 1) (hp : x.1 0 < x.2)
    (h0 : x.1 0 ∈ Ioo (0:Level) 1 ∩ freeSupport D) (h2 : x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D) :
    x ∈ jointDomain D 1 (· < ·) := by
  show (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
    ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D
  rw [ofFn_one']
  refine ⟨List.pairwise_pair.mpr hp, ?_⟩
  intro p hpm
  rcases List.mem_append.mp hpm with h | h
  · rw [List.mem_singleton] at h
    rw [h]
    exact h0
  · rw [List.mem_singleton] at h
    rw [h]
    exact h2

private theorem mem_joint_le (D : Trial) (x : JointTimes 1) (hp : x.1 0 ≤ x.2)
    (h0 : x.1 0 ∈ Ioo (0:Level) 1 ∩ freeSupport D) (h2 : x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D) :
    x ∈ jointDomain D 1 (· ≤ ·) := by
  show (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
    ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D
  rw [ofFn_one']
  refine ⟨List.pairwise_pair.mpr hp, ?_⟩
  intro p hpm
  rcases List.mem_append.mp hpm with h | h
  · rw [List.mem_singleton] at h
    rw [h]
    exact h0
  · rw [List.mem_singleton] at h
    rw [h]
    exact h2

private theorem joint_lt_facts (D : Trial) (x : JointTimes 1)
    (hx : x ∈ jointDomain D 1 (· < ·)) :
    x.1 0 < x.2 ∧ x.1 0 ∈ Ioo (0:Level) 1 ∩ freeSupport D ∧
      x.2 ∈ Ioo (0:Level) 1 ∩ freeSupport D := by
  have hx' : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D := hx
  rw [ofFn_one'] at hx'
  obtain ⟨hp, hall⟩ := hx'
  have h0 : x.1 0 ∈ [x.1 0] ++ [x.2] := by simp
  have h2 : x.2 ∈ [x.1 0] ++ [x.2] := by simp
  exact ⟨(List.pairwise_pair.mp hp), hall _ h0, hall _ h2⟩

private theorem U_sub_V (D : Trial) (x : JointTimes 1)
    (hx : x ∈ jointDomain D 1 (· < ·)) : x ∈ jointDomain D 1 (· ≤ ·) := by
  have hx' : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D := hx
  show (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
    ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D
  exact ⟨hx'.1.imp (fun {_ _} h => h.le), hx'.2⟩

private theorem offResponse_comm_p {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    {n : ℕ} (Q : CompactRow n) (a b : O) (G : (O → Configuration D.N) → ℝ) (i j : ℕ)
    (u : Level) (V : CompactTree (Name O)) :
    offResponse D ht Q a b G i j u V = offResponse D ht Q a b G j i u V := by
  unfold offResponse gatedProductRun
  rw [Finset.pair_comm i j]
  have hg : ∀ U : CompactTree (Name O),
      clockGateProduct (hardClockGate u) (offGates O i j) U =
        clockGateProduct (hardClockGate u) (offGates O j i) U := by
    intro U
    simp only [offGates, clockGateProduct, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil]
    ring
  simp only [hg]

private theorem offResponse_pair_p {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    {n : ℕ} (Q : CompactRow n) (a b : O) (G : (O → Configuration D.N) → ℝ)
    (b1 b2 c1 c2 : ℕ) (u : Level) (V : CompactTree (Name O))
    (hb : b1 ≠ b2) (h : ({b1, b2} : Finset ℕ) = {c1, c2}) :
    offResponse D ht Q a b G b1 b2 u V = offResponse D ht Q a b G c1 c2 u V := by
  have h1 : b1 ∈ ({c1, c2} : Finset ℕ) := by rw [← h]; simp
  have h2 : b2 ∈ ({c1, c2} : Finset ℕ) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hb
  · rw [h1, h2]
  · rw [h1, h2]
    exact offResponse_comm_p D ht Q a b G c2 c1 u V
  · exact absurd (h1.trans h2.symm) hb

private def Fz (d : Row) (z : LongList) (S : Finset ℕ) : ℝ :=
  offResponse d.D d.ht.1 d.Q SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b
    (testOf d.D d.H z.2) (combMark S) (combMark (S.erase (combMark S))) z.1
    (SKSharp.Long.Exterior.tree z.1 z.2)

private theorem jointTree_xOf (z : LongList) :
    jointTree (xOf z) = SKSharp.Long.Exterior.tree z.1 z.2 := by
  simp [jointTree, jointPast, xOf, SKSharp.Long.Exterior.tree, historyTree,
    SKSharp.Long.Exterior.history, side, current, SKSharp.Long.Exterior.a,
    SKSharp.Long.Exterior.b, List.ofFn_succ]

private theorem term3_strict (d : Row) (book : Selected → Panel) (hL : LabelsMatch book)
    (G : Selected → LongList → ℝ) (hE : ∀ I, Extends d (book I) (G I))
    (hP : PartitionStatement) (z : LongList) (hz : strict z)
    (h1 : z.1 ∈ freeSupport d.D) (h2 : z.2 ∈ freeSupport d.D) :
    d.term 3 z = weighted d book G z := by
  have hx : xOf z ∈ jointDomain d.D 1 (· < ·) :=
    mem_joint_lt d.D (xOf z) hz.2.1 ⟨⟨hz.1, lt_trans hz.2.1 hz.2.2⟩, h2⟩
      ⟨⟨lt_trans hz.1 hz.2.1, hz.2.2⟩, h1⟩
  have hT : d.term 3 z = combZeroCurrent d.D d.ht.1 d.Q SKSharp.Long.Exterior.a
      SKSharp.Long.Exterior.b (testOf d.D d.H z.2) (jointTree (xOf z)) z.1
      SKSharp.Long.pool := by
    show d.T (xOf z, testOf d.D d.H z.2) 3 = _
    rw [d.strict (xOf z) hx]
    rfl
  have hterm : ∀ I : Selected, G I z + block d (book I) z = Fz d z I.1 := by
    intro I
    have hreg : G I z = regular d (book I) z := (hE I).2 z hz
    have hresp : response d (book I) z = regular d (book I) z + block d (book I) z :=
      hP d (book I) z hz
    have hcard : I.1.card = 2 := (Finset.mem_powersetCard.mp I.2).2
    obtain ⟨_, heq⟩ : combMark I.1 ≠ combMark (I.1.erase (combMark I.1)) ∧
        I.1 = {combMark I.1, combMark (I.1.erase (combMark I.1))} :=
      combMark_pair hcard
    have hsym : ({(book I).i, (book I).j} : Finset ℕ) =
        {combMark I.1, combMark (I.1.erase (combMark I.1))} := (hL I).symm.trans heq
    have key := offResponse_pair_p d.D d.ht.1 d.Q SKSharp.Long.Exterior.a
      SKSharp.Long.Exterior.b (testOf d.D d.H z.2) (book I).i (book I).j (combMark I.1)
      (combMark (I.1.erase (combMark I.1))) z.1 (SKSharp.Long.Exterior.tree z.1 z.2)
      (book I).ne hsym
    have e : offResponse d.D d.ht.1 d.Q SKSharp.Long.Exterior.a SKSharp.Long.Exterior.b
        (testOf d.D d.H z.2) (book I).i (book I).j z.1 (SKSharp.Long.Exterior.tree z.1 z.2) =
        response d (book I) z := rfl
    show G I z + block d (book I) z = Fz d z I.1
    unfold Fz
    rw [← key, e, hresp, hreg]
  have hsum : ∑ I : Selected, (G I z + block d (book I) z) =
      ∑ S ∈ SKSharp.Long.pool.powersetCard 2, Fz d z S := by
    rw [← Finset.sum_coe_sort (SKSharp.Long.pool.powersetCard 2) (Fz d z)]
    exact Finset.sum_congr rfl fun I _ => hterm I
  have hC : combZeroCurrent d.D d.ht.1 d.Q SKSharp.Long.Exterior.a
      SKSharp.Long.Exterior.b (testOf d.D d.H z.2) (SKSharp.Long.Exterior.tree z.1 z.2) z.1
      SKSharp.Long.pool = d.Q.alpha ^ 2 / 8 * ((SKSharp.Long.pool.card.choose 2 : ℝ)⁻¹ *
        ∑ S ∈ SKSharp.Long.pool.powersetCard 2, Fz d z S) := rfl
  have hW : weighted d book G z = d.Q.alpha ^ 2 / 8 * ((SKSharp.Long.pool.card.choose 2 : ℝ)⁻¹ *
      ∑ I : Selected, (G I z + block d (book I) z)) := rfl
  rw [hT, jointTree_xOf, hC, hW, hsum]

private theorem block_cont_p (hTr : TraceTwigStatement) (d : Row) (hH : 0 < d.H) (f : Panel) :
    ContinuousOn (fun z : LongList => block d f z)
      {z : LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} := by
  unfold block SKSharp.Long.Exterior.groupedAt
  refine continuousOn_finsetSum _ fun u _ => ?_
  exact hTr d.D d.m d.hm d.size d.ht d.hc d.geo.mass d.H hH f.i f.j f.ne u

private theorem weighted_cont_p (hTr : TraceTwigStatement) (d : Row) (hH : 0 < d.H)
    (book : Selected → Panel) (G : Selected → LongList → ℝ) (hE : ∀ I, Extends d (book I) (G I)) :
    ContinuousOn (weighted d book G) {z : LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} := by
  unfold weighted
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
  refine continuousOn_finsetSum _ fun I _ => ?_
  exact ((hE I).1).add (block_cont_p hTr d hH (book I))

private theorem H_pos (d : Row) : 0 < d.H := by
  have hN0 : 0 < d.D.N := by
    rw [d.size]
    omega
  have hN : (0:ℝ) < (d.D.N : ℝ) := by exact_mod_cast hN0
  have hr : 0 < d.r := by
    unfold Row.r
    exact Real.rpow_pos_of_pos hN _
  have hA : 0 < d.A := by
    unfold Row.A hardStart endpointWidth
    exact div_pos d.ht.1 (pow_pos (Real.rpow_pos_of_pos hN _) 2)
  unfold Row.H rankWidth
  exact mul_pos hr (Real.rpow_pos_of_pos hA _)

private def Ftr (d : Row) (x : JointTimes 1) : ℝ := d.T (x, testOf d.D d.H (x.1 0)) 3

private def Gwt (d : Row) (book : Selected → Panel) (G : Selected → LongList → ℝ)
    (x : JointTimes 1) : ℝ := weighted d book G (x.2, x.1 0)

private theorem Ftr_cwa (d : Row) (x0 : JointTimes 1)
    (hx0 : x0 ∈ jointDomain d.D 1 (· ≤ ·)) :
    ContinuousWithinAt (Ftr d) (jointDomain d.D 1 (· < ·)) x0 := by
  have hH : 0 ≤ d.H := (H_pos d).le
  have hTc : ContinuousWithinAt d.T (jointDomain d.D 1 (· ≤ ·) ×ˢ univ)
      (x0, testOf d.D d.H (x0.1 0)) := d.cont _ (mk_mem_prod hx0 (mem_univ _))
  have hPhi : ContinuousWithinAt (fun x : JointTimes 1 => (x, testOf d.D d.H (x.1 0)))
      (jointDomain d.D 1 (· < ·)) x0 :=
    (phi_cont_p d.D d.ht.1 hH).continuousWithinAt
  have hmaps : MapsTo (fun x : JointTimes 1 => (x, testOf d.D d.H (x.1 0)))
      (jointDomain d.D 1 (· < ·)) (jointDomain d.D 1 (· ≤ ·) ×ˢ univ) :=
    fun x hx => mk_mem_prod (U_sub_V d.D x hx) (mem_univ _)
  have hc := ContinuousWithinAt.comp (f := fun x : JointTimes 1 => (x, testOf d.D d.H (x.1 0)))
    (x := x0) hTc hPhi hmaps
  exact (continuous_apply 3).continuousWithinAt.comp hc (mapsTo_univ _ _)

public theorem ExteriorChart : SKSharp.Long.Exterior.ChartStatement := by
  intro hExp hTr hPart d hS book hL G hE
  have hH : 0 < d.H := H_pos d
  have hcl := (hExp.2.2.2.2 d.D d.m d.hm d.size d.ht d.hc d.geo.mass 1 3
    SKSharp.Long.pool (le_refl 3) (by simp [SKSharp.Long.pool])).1
  filter_upwards [hS.good] with z hz
  obtain ⟨hstr, -, -, h1, h2, -⟩ := hz
  have hzz : z.2 ≤ z.2 := le_rfl
  have hx0 : xOf (z.2, z.2) ∈ jointDomain d.D 1 (· ≤ ·) :=
    mem_joint_le d.D _ hzz ⟨⟨hstr.1, lt_trans hstr.2.1 hstr.2.2⟩, h2⟩
      ⟨⟨hstr.1, lt_trans hstr.2.1 hstr.2.2⟩, h2⟩
  have hcx0 : xOf (z.2, z.2) ∈ closure (jointDomain d.D 1 (· < ·)) := hcl hx0
  have hNe : (𝓝[jointDomain d.D 1 (· < ·)] xOf (z.2, z.2)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcx0
  have hFc : ContinuousWithinAt (Ftr d) (jointDomain d.D 1 (· < ·)) (xOf (z.2, z.2)) :=
    Ftr_cwa d _ hx0
  have hGc : ContinuousWithinAt (Gwt d book G) (jointDomain d.D 1 (· < ·))
      (xOf (z.2, z.2)) := by
    have hW := weighted_cont_p hTr d hH book G hE
    have hzc : Continuous (fun x : JointTimes 1 => (x.2, x.1 0)) :=
      continuous_snd.prodMk ((continuous_apply 0).comp continuous_fst)
    have hmem0 : ((xOf (z.2, z.2)).2, (xOf (z.2, z.2)).1 0) ∈
        {z : LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} :=
      (⟨hstr.1, le_rfl, lt_trans hstr.2.1 hstr.2.2⟩ :
        0 < z.2 ∧ z.2 ≤ z.2 ∧ z.2 < 1)
    have hmapsW : MapsTo (fun x : JointTimes 1 => (x.2, x.1 0))
        (jointDomain d.D 1 (· < ·)) {z : LongList | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1} := by
      intro x hx
      obtain ⟨hlt, h0, h2'⟩ := joint_lt_facts d.D x hx
      exact (⟨h0.1.1, hlt.le, h2'.1.2⟩ : 0 < x.1 0 ∧ x.1 0 ≤ x.2 ∧ x.2 < 1)
    exact ContinuousWithinAt.comp (f := fun x : JointTimes 1 => (x.2, x.1 0))
      (x := xOf (z.2, z.2)) (hW _ hmem0) hzc.continuousWithinAt hmapsW
  have hagree : ∀ x ∈ jointDomain d.D 1 (· < ·), Ftr d x = Gwt d book G x := by
    intro x hx
    obtain ⟨hlt, h0, h2'⟩ := joint_lt_facts d.D x hx
    have hs : strict (x.2, x.1 0) := by
      unfold strict
      exact ⟨h0.1.1, hlt, h2'.1.2⟩
    have e := term3_strict d book hL G hE hPart (x.2, x.1 0) hs h2'.2 h0.2
    have e2 : Ftr d x = d.term 3 (x.2, x.1 0) := by
      show d.T (x, testOf d.D d.H (x.1 0)) 3 = d.T (args d.D d.H (x.2, x.1 0)) 3
      rw [args_zOf]
    rw [e2, e]
    rfl
  have hEq : Ftr d =ᶠ[𝓝[jointDomain d.D 1 (· < ·)] xOf (z.2, z.2)] Gwt d book G :=
    Filter.eventually_of_mem self_mem_nhdsWithin hagree
  have hFt : Tendsto (Ftr d) (𝓝[jointDomain d.D 1 (· < ·)] xOf (z.2, z.2))
      (𝓝 (Ftr d (xOf (z.2, z.2)))) := hFc
  have hGt : Tendsto (Gwt d book G) (𝓝[jointDomain d.D 1 (· < ·)] xOf (z.2, z.2))
      (𝓝 (Gwt d book G (xOf (z.2, z.2)))) := hGc
  have hdiag : Ftr d (xOf (z.2, z.2)) = Gwt d book G (xOf (z.2, z.2)) :=
    tendsto_nhds_unique (Filter.Tendsto.congr' hEq hFt) hGt
  have e1 := term3_strict d book hL G hE hPart z hstr h1 h2
  have hd : d.term 3 (z.2, z.2) = weighted d book G (z.2, z.2) := hdiag
  show d.term 3 (z.2, z.2) - d.term 3 z = weighted d book G (z.2, z.2) - weighted d book G z
  rw [hd, e1]

end

end SKSharp.Long.Proofs
