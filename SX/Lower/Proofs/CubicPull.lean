module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

open MeasureTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites
open SKSharp.Low

private theorem sum_map_sub_abs_le {Y : Type} (l : List Y) (f g h : Y → ℝ)
    (hp : ∀ r ∈ l, |f r - g r| ≤ h r) : |(l.map f).sum - (l.map g).sum| ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hp r List.mem_cons_self)
      (ih fun q hq => hp q (List.mem_cons_of_mem _ hq)))

private theorem abs_clip_le {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : |SKUpper.clip b x| ≤ b := by
  unfold SKUpper.clip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem route_difference (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (P : Times → ℝ) (hP : Regular P) (p t : ClockLevel) (l : List ClockLevel) (hp : p ∉ l)
    (σ : Times) :
    |integrateSlots ν P l (Function.update σ p t) - integrateSlots ν P l σ| ≤
      integrateSlots ν (fun τ => |P (Function.update τ p t) - P τ|) l σ := by
  rw [← integrateSlots_update ν P l hp t σ]
  exact integrateSlots_abs_difference ν l _ _ (regular_update hP p t) hP σ

public theorem CubicPull : SKSharp.Low.CubicPullStatement := by
  intro hN hG' P X H B hBud Z _ μ f j D Y A hA S
  have hG := hG' hN
  have : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  have hcap : (0:ℝ) ≤ X.cubicCap := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpair : ∀ z : JointName Y.k → Bool, |pair (none, false) (none, true) z| ≤ 1 :=
    fun z => (pair_abs _ _ z).le
  have hw : X.cubicWeights.Bounded _ _ := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
  have hwL : Measurable X.cubicWeights.left :=
    CompactWeights.ofFree_left_measurable X.D.s (freeMeasure X.D)
  have hwR : Measurable X.cubicWeights.right :=
    CompactWeights.ofFree_right_measurable X.D.s (freeMeasure X.D)
  have route_bound : ∀ x : Z, ∀ R ∈ S.allRoutes,
      |X.cubicRoute (none, false) (none, true) (Y.screen x) A R
          (Function.update (rootPanelAt 0 S.tree (S.Ξ x) id) S.p (Y.t x)) -
        X.cubicRoute (none, false) (none, true) (Y.screen x) A R
          (rootPanelAt 0 S.tree (S.Ξ x) id)| ≤ S.amount R x := by
    intro x R hR
    have hpiv : S.p ∉ R.freeSlots := fun h =>
      freeSlots_disjoint S.panel.fresh hR h (Finset.mem_insert_of_mem S.motion.pivot)
    have hl : ∀ q ∈ R.freeSlots, q ∉ insert 0 S.tree.forkNodes ∧ q ≠ 1 := fun q hq =>
      ⟨freeSlots_disjoint S.panel.fresh hR hq,
        fun e => S.panel.route_top hR (by rw [← e]; exact hq)⟩
    have hf := endpointCubicTest_measurable X.D X.ht.1 X.Q id measurable_id
      (fun _ : Unit => Y.screen x) (fun _ => measurable_const) (pair (none, false) (none, true)) hpair A
    have hb : ∀ V, ‖endpointCubicTest X.D X.ht.1 X.Q id (Y.screen x)
        (pair (none, false) (none, true)) A V‖ ≤ cumulantBound A * (X.cubicCap * 2 ^ A.card) :=
      fun V => endpointCubicTest_bound X.D X.ht.1 X.Q id zero_le_two hcap (fun _ hx => hx)
        (Y.screen x) (fun z => abs_clip_le hcap (Y.G x z)) (pair (none, false) (none, true))
        hpair A V
    have hC : (0:ℝ) ≤ cumulantBound A * (X.cubicCap * 2 ^ A.card) :=
      mul_nonneg (by unfold cumulantBound; positivity) (mul_nonneg hcap (by positivity))
    set P := R.panel X.cubicWeights
      (endpointCubicTest X.D X.ht.1 X.Q id (Y.screen x) (pair (none, false) (none, true)) A)
      with hPdef
    have hreg : Regular P :=
      R.regular_panel (f := endpointCubicTest X.D X.ht.1 X.Q id (Y.screen x)
        (pair (none, false) (none, true)) A) hw hwL hwR hf hC hb hR
    have hd := route_difference (freeMeasure X.D) P hreg S.p (Y.t x) R.freeSlots hpiv
      (rootPanelAt 0 S.tree (S.Ξ x) id)
    have e1 := integrateSlots_rootPanelAt (freeMeasure X.D)
      (fun τ => |P (Function.update τ S.p (Y.t x)) - P τ|) 0 S.tree R.freeSlots hl (S.Ξ x) id
    have hgood : ∀ σ' ∈ goodAssignments R.freeSlots X.cubicRange,
        |P (Function.update (rootPanelAt 0 S.tree (S.Ξ x) σ') S.p (Y.t x)) -
            P (rootPanelAt 0 S.tree (S.Ξ x) σ')| =
          |signedShiftPanel X.D X.ht.1 X.Q X.cubicWeights Y.screen
            (pair (none, false) (none, true)) A 0 S.p S.tree R S.Ξ Y.t X.cubicRange (x, σ')| := by
      intro σ' hσ'
      have hm : (x, σ') ∈ Prod.snd ⁻¹' goodAssignments R.freeSlots X.cubicRange := hσ'
      rw [signedShiftPanel, Set.indicator_of_mem hm]
    have hcongr := integrateSlots_congr_good (freeMeasure X.D) R.freeSlots hBud.support _ _ hgood id
    exact hd.trans (le_of_eq (e1.symm.trans hcongr))
  have ht1 : ∀ᵐ x ∂μ, Y.t x < 1 := by
    filter_upwards [Y.valid] with x hx
    obtain ⟨-, hd⟩ := (hx.2.2.2.2.2 (Y.t x) (Set.mem_insert_of_mem _ (Set.mem_singleton _))).1
    have hmem : Y.t x ∈ List.ofFn (Y.u x) ++ [Y.t x] := by simp
    exact (hd (Y.t x) hmem).1.2
  filter_upwards [assigned_motion S.motion ht1 id, S.chart] with x hx hc
  obtain ⟨c1, c2⟩ := hc
  have e0 := hG P X (JointName Y.k) (none, false) (none, true) (Y.screen x) S.p 0 S.bs S.slots A
    hA S.panel _ hx.1
  have e1 := hG P X (JointName Y.k) (none, false) (none, true) (Y.screen x) S.p 0 S.bs S.slots A
    hA S.panel _ hx.2
  have hdiff : Y.diff Y.screen A x =
      (S.allRoutes.map fun R => if CubicFresh A R then X.cubicRoute (none, false) (none, true)
        (Y.screen x) A R (Function.update (rootPanelAt 0 S.tree (S.Ξ x) id) S.p (Y.t x)) else 0).sum -
      (S.allRoutes.map fun R => if CubicFresh A R then X.cubicRoute (none, false) (none, true)
        (Y.screen x) A R (rootPanelAt 0 S.tree (S.Ξ x) id) else 0).sum := by
    unfold CubicScan.diff
    rw [← c2, ← c1, e1, e0]
    rfl
  rw [hdiff]
  refine sum_map_sub_abs_le _ _ _ _ ?_
  intro R hR
  split_ifs with hf
  · exact route_bound x R hR
  · simp

end SKSharp.Lower.Proofs
