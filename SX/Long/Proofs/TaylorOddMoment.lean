module
public import SX.Long.Statements.TaylorParity
public import Spine
public import EnergyTrimClock
public import ShortThermalIncidence
public import KScalarSymbolicSlot
public import KCompactRetimingTrim
public import KCompactWindowSupport
public import HeatTrialExpansion
public import KScalarMask
public import KScalarMovingMoments
public import KScalarForkGate
public import KScalarSpineMask
public import KScalarSpineLift
public import KScalarSpineContraction
public import KContinuation
public import UQScalarOddBound
public import KSitesScalarMask

@[expose] public section

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter Paper SKUpper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar SKSharp.Thermal
open scoped Classical

variable {X : Type}

mutual
  private theorem tree_forward_retime (g : ClockLevel → ClockLevel) (hg : Monotone g) :
      ∀ (a : ClockLevel) (T : CompactTree X), T.forward a → (T.retimeClocks g).forward (g a)
    | _, .leaf _, _ => trivial
    | a, .fork q P, h => by
      change a ≤ q ∧ P.forward q at h
      change g a ≤ g q ∧ (P.retimeClocks g).forward (g q)
      exact ⟨hg h.1, forest_forward_retime g hg q P h.2⟩

  private theorem forest_forward_retime (g : ClockLevel → ClockLevel) (hg : Monotone g) :
      ∀ (a : ClockLevel) (P : CompactForest X), P.forward a → (P.retimeClocks g).forward (g a)
    | _, .nil, _ => trivial
    | a, .cons T P, h => by
      change T.forward a ∧ P.forward a at h
      change (T.retimeClocks g).forward (g a) ∧ (P.retimeClocks g).forward (g a)
      exact ⟨tree_forward_retime g hg a T h.1, forest_forward_retime g hg a P h.2⟩
end

private theorem forest_forward_append (q : ClockLevel) :
    ∀ (L M : CompactForest X), (L.append M).forward q ↔ L.forward q ∧ M.forward q
  | .nil, M => by
    change M.forward q ↔ True ∧ M.forward q
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | .cons T L, M => by
    change (T.forward q ∧ (L.append M).forward q) ↔ (T.forward q ∧ L.forward q) ∧ M.forward q
    rw [forest_forward_append q L M]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

private theorem indexedForest_forward {n : ℕ} (U : Fin n → CompactTree X) (q : ClockLevel)
    (h : (indexedForest U).forward q) (i : Fin n) : (U i).forward q := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    change (U 0).forward q ∧ (indexedForest fun j : Fin n => U j.succ).forward q at h
    cases i using Fin.cases with
    | zero => exact h.1
    | succ j => exact ih (fun k : Fin n => U k.succ) h.2 j

private theorem spine_plug_forward (S : Spine X) :
    ∀ (a : ClockLevel) (t : CompactTree X), (S.plug t).forward a →
      scalarSpineOrdered a S ∧ t.forward (S.cut a) := by
  induction S with
  | hole => intro a t h; exact ⟨trivial, h⟩
  | fork p L S R ih =>
    intro a t h
    change a ≤ p ∧ (L.append (CompactForest.cons (S.plug t) R)).forward p at h
    obtain ⟨hp, hF⟩ := h
    rw [forest_forward_append] at hF
    obtain ⟨_, hC⟩ := hF
    change (S.plug t).forward p ∧ R.forward p at hC
    obtain ⟨h1, h2⟩ := ih p t hC.1
    exact ⟨⟨hp, h1⟩, h2⟩

private theorem spine_retime_ordered (g : ClockLevel → ClockLevel) (hg : Monotone g) :
    ∀ (S : Spine X) (a : ClockLevel), scalarSpineOrdered a S →
      scalarSpineOrdered (g a) (S.retimeClocks g)
  | .hole, _, _ => trivial
  | .fork p L S R, a, h => by
    change a ≤ p ∧ scalarSpineOrdered p S at h
    change g a ≤ g p ∧ scalarSpineOrdered (g p) (S.retimeClocks g)
    exact ⟨hg h.1, spine_retime_ordered g hg S p h.2⟩

private theorem spine_cut_retime (g : ClockLevel → ClockLevel) :
    ∀ (S : Spine X) (a : ClockLevel), (S.retimeClocks g).cut (g a) = g (S.cut a)
  | .hole, _ => rfl
  | .fork p _ S _, _ => spine_cut_retime g S p

private theorem ct_abs_le (β : ℝ) (μ : Paper.ParisiMeasure) (a b : ClockLevel) {F H : ℝ → ℝ}
    (hM : Measurable H) {B : ℝ} (hB : ∀ y, ‖H y‖ ≤ B) (hF : ∀ y, |F y| ≤ H y) (x : ℝ) :
    |compactTransition β μ a b F x| ≤ compactTransition β μ a b H x := by
  unfold compactTransition scalarTransitionExpectation
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (compactTransition_integrable β μ a b hM hB x) (.of_forall fun _ => hF _))

private theorem abs_two_mul_le (a b r : ℝ) (hr : |r| ≤ 1) :
    |a * (b * r)| ≤ 1/2 * (a^2 + b^2) := by
  rw [abs_mul, abs_mul]
  have h1 : |b| * |r| ≤ |b| := mul_le_of_le_one_right (abs_nonneg _) hr
  have h2 : |a| * (|b| * |r|) ≤ |a| * |b| := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

private theorem sq_le_one_of_norm (x : ℝ) (h : ‖x‖ ≤ 1) : x^2 ≤ 1 := by
  rw [Real.norm_eq_abs] at h
  nlinarith [abs_nonneg x, sq_abs x]

private theorem norm_sq_le_one_of_norm (x : ℝ) (h : ‖x‖ ≤ 1) : ‖x^2‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h

private theorem fork_envelope (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (S : Spine X) (hS : scalarSpineOrdered 0 S) {q : ClockLevel} (hc : S.cut 0 ≤ q)
    {k : ℕ} (V : Fin k → CompactTree X) {i j : Fin k} (hij : i ≠ j) :
    |scalarSelected β μ keep (S.plug (indexedFork q V))| ≤
      (compactTransition β μ 0 q (fun y => maskedScalarTree β μ q keep (V i) y ^ 2) 0 +
        compactTransition β μ 0 q (fun y => maskedScalarTree β μ q keep (V j) y ^ 2) 0) / 2 := by
  have hfc : ∀ l, Continuous (maskedScalarTree β μ q keep (V l)) :=
    fun l => continuous_maskedScalarTree_field β μ q keep (V l)
  have hfb : ∀ l y, ‖maskedScalarTree β μ q keep (V l) y‖ ≤ 1 :=
    fun l y => norm_maskedScalarTree_le_one β μ q keep (V l) y
  have hgm : ∀ l, Measurable (fun y => maskedScalarTree β μ q keep (V l) y ^ 2) :=
    fun l => ((hfc l).pow 2).measurable
  have hgb : ∀ l y, ‖maskedScalarTree β μ q keep (V l) y ^ 2‖ ≤ 1 :=
    fun l y => norm_sq_le_one_of_norm _ (hfb l y)

  have hH0m : Measurable (fun y => 1/2 * (maskedScalarTree β μ q keep (V i) y ^ 2 +
      maskedScalarTree β μ q keep (V j) y ^ 2)) :=
    measurable_const.mul ((hgm i).add (hgm j))
  have hH0b : ∀ y, ‖1/2 * (maskedScalarTree β μ q keep (V i) y ^ 2 +
      maskedScalarTree β μ q keep (V j) y ^ 2)‖ ≤ 1 := by
    intro y
    have hi := sq_le_one_of_norm _ (hfb i y)
    have hj := sq_le_one_of_norm _ (hfb j y)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (maskedScalarTree β μ q keep (V i) y),
      sq_nonneg (maskedScalarTree β μ q keep (V j) y)]

  have hdom : ∀ y, |∏ l, maskedScalarTree β μ q keep (V l) y| ≤
      1/2 * (maskedScalarTree β μ q keep (V i) y ^ 2 + maskedScalarTree β μ q keep (V j) y ^ 2) := by
    intro y
    have hR : |∏ l ∈ (Finset.univ.erase i).erase j, maskedScalarTree β μ q keep (V l) y| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun l _ =>
        (Real.norm_eq_abs _).symm.trans_le (hfb l y)
    have hprod : ∏ l, maskedScalarTree β μ q keep (V l) y =
        maskedScalarTree β μ q keep (V i) y * (maskedScalarTree β μ q keep (V j) y *
          ∏ l ∈ (Finset.univ.erase i).erase j, maskedScalarTree β μ q keep (V l) y) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    rw [hprod]
    exact abs_two_mul_le _ _ _ hR

  have hsp : scalarSelected β μ keep (S.plug (indexedFork q V)) =
      scalarSpineLift β μ keep 0 S
        (compactTransition β μ (S.cut 0) q (fun y => ∏ l, maskedScalarTree β μ q keep (V l) y)) 0 := by
    have hfun : maskedScalarTree β μ (S.cut 0) keep (indexedFork q V) =
        compactTransition β μ (S.cut 0) q (fun y => ∏ l, maskedScalarTree β μ q keep (V l) y) := by
      funext y
      exact maskedTree_indexedFork_enter β μ (S.cut 0) q hc keep V y
    unfold scalarSelected
    rw [scalarSpineLift_plug β μ keep 0 S hS, hfun]
  have hF : ∀ y, |compactTransition β μ (S.cut 0) q (fun y => ∏ l, maskedScalarTree β μ q keep (V l) y) y| ≤
      compactTransition β μ (S.cut 0) q (fun y => 1/2 * (maskedScalarTree β μ q keep (V i) y ^ 2 +
        maskedScalarTree β μ q keep (V j) y ^ 2)) y := fun y =>
    ct_abs_le β μ (S.cut 0) q hH0m hH0b hdom y
  have hbound := SKSharp.UpperFlank.scalarSpineLift_abs_dom β hβ μ keep 0 S hS
    (measurable_compactTransition β hβ μ (S.cut 0) q hH0m)
    (compactTransition_bound β μ (S.cut 0) q hH0b) hF 0
  have hsg := compactTransition_semigroup β hβ μ 0 (S.cut 0) q
    (scalarSpineOrdered_le_cut 0 S hS) hc hH0m hH0b 0

  have hsum := compactTransition_add β μ 0 q (hgm i) (hgm j) (hgb i) (hgb j) 0
  have hmul := compactTransition_mulConst β μ 0 q
    (fun y => maskedScalarTree β μ q keep (V i) y ^ 2 + maskedScalarTree β μ q keep (V j) y ^ 2) (1/2) 0
  rw [hsp]
  calc |scalarSpineLift β μ keep 0 S
          (compactTransition β μ (S.cut 0) q (fun y => ∏ l, maskedScalarTree β μ q keep (V l) y)) 0|
      ≤ compactTransition β μ 0 (S.cut 0)
          (compactTransition β μ (S.cut 0) q (fun y => 1/2 * (maskedScalarTree β μ q keep (V i) y ^ 2 +
            maskedScalarTree β μ q keep (V j) y ^ 2))) 0 := hbound
    _ = compactTransition β μ 0 q (fun y => 1/2 * (maskedScalarTree β μ q keep (V i) y ^ 2 +
            maskedScalarTree β μ q keep (V j) y ^ 2)) 0 := hsg.symm
    _ = 1/2 * (compactTransition β μ 0 q (fun y => maskedScalarTree β μ q keep (V i) y ^ 2) 0 +
            compactTransition β μ 0 q (fun y => maskedScalarTree β μ q keep (V j) y ^ 2) 0) := by
          rw [hmul, hsum]
    _ = (compactTransition β μ 0 q (fun y => maskedScalarTree β μ q keep (V i) y ^ 2) 0 +
            compactTransition β μ 0 q (fun y => maskedScalarTree β μ q keep (V j) y ^ 2) 0) / 2 := by
          ring

theorem TaylorOddMoment : SKSharp.Long.Taylor.OddMomentStatement := by
  intro d _hd t ht hC
  unfold SKSharp.Long.Taylor.OddMoment
  intro T A hsize hfwd hlab o J hJ u hpair
  obtain ⟨q, S, k, U, i, j, hqu, hT, hij, hoi, hoj⟩ := hpair
  subst hT
  have hab : SKSharp.Long.Taylor.a ≠ SKSharp.Long.Taylor.b := by decide
  rw [SKSharp.Heat.Sites.m_pair_selected d.Q d.D.profile.val SKSharp.Long.Taylor.a
    SKSharp.Long.Taylor.b hab o hJ (S.plug (indexedFork q U)) hfwd hlab]

  obtain ⟨hS0, hfork⟩ := spine_plug_forward S 0 (indexedFork q U) hfwd
  change S.cut 0 ≤ q ∧ (indexedForest U).forward q at hfork
  have hcq : S.cut 0 ≤ q := hfork.1
  have hchild : ∀ l, (U l).forward q := indexedForest_forward U q hfork.2
  have hsz_child : ∀ l, (U l).size ≤ (indexedFork q U).size := by
    intro l
    have h1 : (indexedFork q U).size = 1 + ∑ l, (U l).size := by
      simp only [indexedFork, CompactTree.size, size_indexedForest]
    have h2 : (U l).size ≤ ∑ m, (U m).size :=
      Finset.single_le_sum (f := fun m => (U m).size) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    omega

  have hQr : d.Q.scalarRate = scalarSpeed d.D :=
    SKSharp.Heat.CompactRow.ofTrial_scalarRate d.D d.hm d.size d.ht d.hc
  have hQl : d.Q.levelClock = varianceMap d.D :=
    SKSharp.Heat.CompactRow.ofTrial_levelClock d.D d.hm d.ht d.hc
  have hspeed : 0 < scalarSpeed d.D := d.hc.2.2.1
  have hβ : Real.sqrt (scalarSpeed d.D) ≠ 0 := (Real.sqrt_pos.mpr hspeed).ne'
  have hgc := SKSharp.Heat.CompactRow.trialVarianceClock_properties d.D d.hc
  have hmono : Monotone (varianceMap d.D) := hgc.2.1.monotone
  have hzero : varianceMap d.D 0 = 0 := hgc.2.2.1
  have hμ : d.D.profile.val.map (varianceMap d.D) = imageProfile d.D := rfl
  have hretime : (S.plug (indexedFork q U)).retimeClocks (varianceMap d.D) =
      (S.retimeClocks (varianceMap d.D)).plug
        (indexedFork (varianceMap d.D q) (fun l => (U l).retimeClocks (varianceMap d.D))) := by
    rw [Spine.retime_plug]
    congr 1
    simp only [indexedFork, CompactTree.retimeClocks, retime_indexedForest]
  rw [hQr, hQl, hμ, hretime]

  have hS' : scalarSpineOrdered 0 (S.retimeClocks (varianceMap d.D)) := by
    have h := spine_retime_ordered (varianceMap d.D) hmono S 0 hS0
    rw [hzero] at h
    exact h
  have hc' : (S.retimeClocks (varianceMap d.D)).cut 0 ≤ varianceMap d.D q := by
    have h := spine_cut_retime (varianceMap d.D) S 0
    rw [hzero] at h
    rw [h]
    exact hmono hcq
  have hfin := fork_envelope (Real.sqrt (scalarSpeed d.D)) hβ (imageProfile d.D)
    (SKSharp.Heat.Sites.siteMask SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b o J)
    (S.retimeClocks (varianceMap d.D)) hS' hc' (fun l => (U l).retimeClocks (varianceMap d.D)) hij
  refine le_trans hfin ?_

  have hchildBound : ∀ l, SKSharp.Long.Taylor.oddOn
      (SKSharp.Heat.Sites.siteMask SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b o J) (U l) →
      compactTransition (Real.sqrt (scalarSpeed d.D)) (imageProfile d.D) 0 (varianceMap d.D q)
        (fun y => maskedScalarTree (Real.sqrt (scalarSpeed d.D)) (imageProfile d.D) (varianceMap d.D q)
          (SKSharp.Heat.Sites.siteMask SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b o J)
          ((U l).retimeClocks (varianceMap d.D)) y ^ 2) 0 ≤
        t * ((varianceMap d.D q : Level) : ℝ) := by
    intro l hodd
    have hsz : ((U l).retimeClocks (varianceMap d.D)).size ≤ 18 := by
      rw [CompactTree.retimeClocks_size]
      exact le_trans (hsz_child l) (le_trans (Spine.size_le_plug S (indexedFork q U)) hsize)
    have hfw : ((U l).retimeClocks (varianceMap d.D)).forward (varianceMap d.D q) :=
      tree_forward_retime (varianceMap d.D) hmono q (U l) (hchild l)
    have hod : SKSharp.Long.Taylor.oddOn
        (SKSharp.Heat.Sites.siteMask SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b o J)
        ((U l).retimeClocks (varianceMap d.D)) := by
      unfold SKSharp.Long.Taylor.oddOn at hodd ⊢
      rw [CompactTree.retime_labels]
      exact hodd
    exact hC ((U l).retimeClocks (varianceMap d.D)) (varianceMap d.D q)
      (SKSharp.Heat.Sites.siteMask SKSharp.Long.Taylor.a SKSharp.Long.Taylor.b o J) hsz hfw hod
  have hqu' : ((varianceMap d.D q : Level) : ℝ) ≤ ((varianceMap d.D u : Level) : ℝ) :=
    Subtype.coe_le_coe.mpr (hmono hqu)
  have hmul_t : t * ((varianceMap d.D q : Level) : ℝ) ≤ t * ((varianceMap d.D u : Level) : ℝ) :=
    mul_le_mul_of_nonneg_left hqu' ht
  have hi := hchildBound i hoi
  have hj := hchildBound j hoj
  linarith

end SKSharp.Long.Proofs
