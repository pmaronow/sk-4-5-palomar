module
public import SX.EarlyLong.Statements.MixedCharts

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set
open SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.EL
open SKSharp.Thermal
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Heat.MarkedNames
open scoped Classical

private theorem overlap_comm' (n : ℕ) (σ τ : Configuration n) :
    overlap n σ τ = overlap n τ σ := by
  simp only [overlap]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem namedEval_eq_named {X : Type} (D : Trial) (hρ : 0 < D.ρ) (M : Finset X)
    (F : Assignment (Configuration D.N) M → ℝ) {T : CompactTree X} (hT : T.orderedForks)
    (g : (X → Configuration D.N) → ℝ) (hg : ∀ w, g w = F (fun x => w x.1)) :
    T.namedEval (trialCompleted D hρ) D.profile.val D.s g = namedTrialEndpoint D hρ M F T := by
  let t := (CompactShape.shapeOf T).1
  let c := (CompactShape.shapeOf T).2
  have he : CompactShape.realize t c = T := CompactShape.realize_shapeOf T
  have ho : CompactShape.clockOrdered 0 t c := Sites.forward 0 T (Deletion.from_strict hT)
  conv_lhs => rw [←he, CompactTree.namedEval_realize]
  conv_rhs => rw [←he, namedTrialEndpoint, endpointValue_ordered _ _ _ _ _ _ _ ho,
    CompactShape.mapClocks_id]
  congr 1
  funext z
  exact hg _

public theorem MixedPrune : SKSharp.EL.MixedPruneStatement := by
  intro s r T hr hT σ p hc f hf V hV
  unfold Trimmed at hT
  obtain ⟨-, hTnd, -, htrim⟩ := hT
  have hord : (r.tree σ p).orderedForks := by
    obtain ⟨-, ⟨-, h⟩⟩ := hc
    exact h
  have htrimf := (htrim σ p hc).2 f hf
  obtain ⟨fresh1, fresh2⟩ := r.fresh
  obtain ⟨cur1, cur2⟩ := r.current
  have hLi : ¬ (r.tree σ p).shareLeaf (mark r.i false) (mark r.i true) :=
    fun h => fresh1 ((CompactTree.retime_shareLeaf _ _ _ _).mp h)
  have hLj : ¬ (r.tree σ p).shareLeaf (mark r.j false) (mark r.j true) :=
    fun h => cur1 ((CompactTree.retime_shareLeaf _ _ _ _).mp h)
  have hSi : (r.tree σ p).sharedLevel (mark r.i false) (mark r.i true) = σ r.birth := by
    show (r.path.tree.retimeClocks (r.assign σ p)).sharedLevel _ _ = _
    rw [CompactTree.retime_sharedLevel _ (hr.top σ p), fresh2, hr.slot σ p]
  have hSj : (r.tree σ p).sharedLevel (mark r.j false) (mark r.j true) = p := by
    show (r.path.tree.retimeClocks (r.assign σ p)).sharedLevel _ _ = _
    rw [CompactTree.retime_sharedLevel _ (hr.top σ p), cur2, hr.stamp σ p]
  have hlabR : (r.tree σ p).labels = r.path.tree.labels := CompactTree.retime_labels _ _
  have hnodupR : (r.tree σ p).labels.Nodup := by
    rw [hlabR, hr.names]
    exact Finset.nodup _
  have hmemA : ∀ y ∈ f.labels, y ∈ active ({r.i, r.j} : Finset ℕ) := by
    intro y hy
    obtain ⟨⟨bj, haj, hbj⟩, ⟨bi, hxi, hyi⟩⟩ := hf
    simp only [Four.labels, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · rw [hxi]; exact (active_mark _ _ _).mpr (by simp)
    · rw [hyi]; exact (active_mark _ _ _).mpr (by simp)
    · rw [haj]; exact (active_mark _ _ _).mpr (by simp)
    · rw [hbj]; exact (active_mark _ _ _).mpr (by simp)
  have hcount : ∀ x ∈ f.labels, (r.tree σ p).labels.count x = 1 := by
    intro x hx
    apply Multiset.count_eq_one_of_mem hnodupR
    rw [hlabR, hr.names]
    exact Finset.mem_val.mpr (hmemA x hx)
  have hTnodup : (CompactTree.retimeClocks (r.assign σ p) T).labels.Nodup := by
    rw [CompactTree.retime_labels]
    exact hTnd
  let F : Assignment (Configuration s.D.N) f.labels → ℝ := fun v =>
    (overlap s.D.N (readAssignment v f.a) (readAssignment v f.b) - expectedSelfOverlap s.D p) *
      (overlap s.D.N (readAssignment v f.x) (readAssignment v f.y) -
        expectedSelfOverlap s.D (σ r.birth))
  have hbridge : ∀ w : MName → Configuration s.D.N,
      (fun _ => (1:ℝ)) (old w) *
        ∏ k ∈ ({r.i, r.j} : Finset ℕ), id (markedFluctuation s.D k (r.tree σ p) w)
        = F (fun x => w x.1) := by
    intro w
    obtain ⟨⟨bj, haj, hbj⟩, ⟨bi, hxi, hyi⟩⟩ := hf
    have hA : f.a ∈ f.labels := by simp [Four.labels]
    have hB : f.b ∈ f.labels := by simp [Four.labels]
    have hX : f.x ∈ f.labels := by simp [Four.labels]
    have hY : f.y ∈ f.labels := by simp [Four.labels]
    have hJ : ∀ b : Bool, overlap s.D.N (w (mark r.j b)) (w (mark r.j (!b))) =
        overlap s.D.N (w (mark r.j false)) (w (mark r.j true)) := by
      intro b
      cases b
      · rfl
      · exact overlap_comm' _ _ _
    have hI : ∀ b : Bool, overlap s.D.N (w (mark r.i b)) (w (mark r.i (!b))) =
        overlap s.D.N (w (mark r.i false)) (w (mark r.i true)) := by
      intro b
      cases b
      · rfl
      · exact overlap_comm' _ _ _
    dsimp only [F]
    rw [read_mem _ hA, read_mem _ hB, read_mem _ hX, read_mem _ hY, Finset.prod_pair r.diff]
    simp only [id, markedFluctuation, hLi, hLj, hSi, hSj, ↓reduceIte, atPair, one_mul]
    rw [haj, hbj, hxi, hyi, hJ bj, hI bi]
    ring
  calc r.phys s σ p
      = namedTrialEndpoint s.D s.time.1 f.labels F (r.tree σ p) := by
        unfold MixRoute.phys
        rw [endpointProductMoment_ordered s.D s.time.1 id (fun _ => (1:ℝ)) ({r.i, r.j} : Finset ℕ)
          (r.tree σ p) hord]
        exact namedEval_eq_named s.D s.time.1 f.labels F hord _ hbridge
    _ = namedTrialEndpoint s.D s.time.1 f.labels F (CompactTree.retimeClocks (r.assign σ p) T) :=
        trialNamedEndpoint_trim s.D s.hm s.size s.time (WeakClock.of_upper s.clock)
          (actualFree_atomless s.clock s.transport) f.labels F (r.tree σ p) _ hord
          (fun x hx => by convert hcount x hx) htrimf
    _ = namedTrialEndpoint s.D s.time.1 f.labels F V :=
        namedTrialEndpoint_rearranged s.D s.time.1 f.labels F hV hTnodup
    _ = f.pay s p (σ r.birth) V := rfl

end SKSharp.EarlyLong.Proofs
