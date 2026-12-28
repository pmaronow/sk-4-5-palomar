module
public import SX.Lower.Statements.Rows

namespace SKSharp.Lower.Proofs

private def e0 : SKSharp.JointName 0 → Fin 2 := fun x => if x.2 then 1 else 0

private theorem e0_inj : Function.Injective e0 := by
  rintro ⟨i, c⟩ ⟨j, d⟩ h
  cases i with
  | none =>
    cases j with
    | none => cases c <;> cases d <;> simp_all [e0]
    | some k => exact k.elim0
  | some k => exact k.elim0

private theorem ren_inj :
    Function.Injective (SKSharp.Heat.Sites.renameObserved e0) :=
  Sum.map_injective.mpr ⟨e0_inj, Function.injective_id⟩

private theorem pair_tree (u : Fin 0 → SKUpper.Level) (q : SKUpper.Level) :
    SKSharp.jointTree (u, q) = SKSharp.Heat.Placement.combTree
      (Sum.inl ((none, false) : SKSharp.JointName 0))
      (Sum.inl ((none, true) : SKSharp.JointName 0)) q [] := rfl

private theorem rename_pair (u : Fin 0 → SKUpper.Level) (q : SKUpper.Level) :
    (SKSharp.jointTree (u, q)).rename (SKSharp.Heat.Sites.renameObserved e0) =
      SKSharp.Heat.Placement.combTree (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) q [] := by
  rw [pair_tree u q, SKSharp.Heat.Placement.combTree_rename]
  rfl

private theorem nodup_pair (u : Fin 0 → SKUpper.Level) (q : SKUpper.Level) :
    (SKSharp.jointTree (u, q)).labels.Nodup := by
  rw [pair_tree u q]
  change (SKSharp.Scalar.scalarPairTree (Sum.inl ((none, false) : SKSharp.JointName 0))
    (Sum.inl ((none, true) : SKSharp.JointName 0)) q).labels.Nodup
  rw [SKSharp.Scalar.scalarPairTree_labels]
  simp

private theorem empty_pair_eq (ms : SKSharp.MeanSeedStatement) (D : SKUpper.Trial)
    (ht : D.ρ ∈ Set.Ioo (0:ℝ) 1) (hN : 2 ≤ D.N) (hc : SKSharp.WeakClock D)
    (mass : SKUpper.VarianceClockMassTransport D) (q : SKUpper.Level)
    (hq : q ∈ Set.Ioo (0 : SKUpper.Level) 1 ∩ SKUpper.freeSupport D)
    (u : Fin 0 → SKUpper.Level) :
    SKSharp.jointExpect D ht.1 (SKSharp.jointTree (u, q))
      (SKSharp.Heat.Sites.timesOverlap (fun _ => (1:ℝ))
        ((none, false) : SKSharp.JointName 0) (none, true)) =
      SKUpper.expectedSelfOverlap D q := by
  have h := ms D ht hN hc mass q hq
  dsimp only at h
  unfold SKSharp.jointExpect at h ⊢
  have key := SKSharp.Heat.CompactTree.namedEval_rename_on_range
    (SKSharp.Thermal.trialCompleted D ht.1) D.profile.val D.s (SKSharp.jointTree (u, q))
    (SKSharp.Heat.Sites.renameObserved e0) ren_inj (nodup_pair u q)
    (fun w => SKSharp.Heat.Sites.timesOverlap (fun _ => (1:ℝ))
      ((none, false) : SKSharp.JointName 0) (none, true) (SKSharp.Heat.Sites.old w))
  rw [← key, rename_pair u q]
  refine Eq.trans ?_ h
  congr 1
  funext σ
  simp [SKSharp.Heat.Sites.timesOverlap, SKSharp.Heat.Sites.old,
    SKSharp.Heat.Sites.renameObserved, e0]

private theorem pointwise {P : SKSharp.Low.Parameters} (I : SKSharp.Low.Inputs)
    (X : SKSharp.Low.Sample P) (C : X.Charts) (x : ℝ) (hx : x ∈ X.region) :
    X.obs [] false x = SKUpper.expectedSelfOverlap X.D (X.mark [] false x) ∧
      X.obs [] false x - SKUpper.imageGamma X.D (SKUpper.varianceMap X.D (X.mark [] false x)) =
        SKSharp.clockError X.D x := by
  have hn2 := X.hn
  have hN := X.hN
  have hdom := C.strict [] (Nat.zero_le _) false x hx
  obtain ⟨-, hall⟩ := hdom
  have hmk : X.mark [] false x ∈ Set.Ioo (0 : SKUpper.Level) 1 ∩ SKUpper.freeSupport X.D :=
    hall _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hv : ((X.mark [] false x : SKUpper.Level) : ℝ) = max 0 (min 1 (x + 0)) := rfl
  rw [add_zero] at hv
  have h0 : (0:ℝ) < ((X.mark [] false x : SKUpper.Level) : ℝ) := hmk.1.1
  have h1 : ((X.mark [] false x : SKUpper.Level) : ℝ) < 1 := hmk.1.2
  rw [hv] at h0 h1
  have hx0 : 0 ≤ x := by
    have := (lt_max_iff.mp h0).resolve_left (lt_irrefl 0)
    exact (lt_min_iff.mp this).2.le
  have hx1 : x ≤ 1 := by
    have := (min_lt_iff.mp (max_lt_iff.mp h1).2).resolve_left (lt_irrefl 1)
    exact this.le
  have hqx : ((X.mark [] false x : SKUpper.Level) : ℝ) = x := by
    rw [hv, min_eq_right hx1, max_eq_right hx0]
  have hrm : SKSharp.realMean X.D X.D.profile ((X.mark [] false x : SKUpper.Level) : ℝ) =
      SKUpper.expectedSelfOverlap X.D (X.mark [] false x) := by
    unfold SKSharp.realMean
    rw [Set.projIcc_of_mem _ (X.mark [] false x).property]
    rfl
  rw [hqx] at hrm
  have hobs : X.obs [] false x = SKUpper.expectedSelfOverlap X.D (X.mark [] false x) :=
    empty_pair_eq I.shared.expand.1 X.D X.ht (by omega) X.hc X.mass
      (X.mark [] false x) hmk (X.past [] x)
  have hvm : ((SKUpper.varianceMap X.D (X.mark [] false x) : SKUpper.Level) : ℝ) =
      SKSharp.clock X.D X.D.profile x := by
    have hpn := I.shared.norm.1 X.D (X.n - 1) (by omega) (by omega) X.ht X.hc X.mass
    have hfin := (hpn.2.2.2.2.2.2.2.2 _ hmk.2).1
    rw [hqx] at hfin
    exact hfin
  refine ⟨hobs, ?_⟩
  rw [hobs]
  unfold SKSharp.clockError SKUpper.imageGamma
  rw [hvm, hrm]

public theorem SeedReadout : SKSharp.Low.SeedReadoutStatement := by
  unfold SKSharp.Low.SeedReadoutStatement
  intro I P
  have hC := I.charts P
  unfold SKSharp.Low.Along at hC ⊢
  filter_upwards [hC] with b hb
  filter_upwards [hb] with n hn
  intro X h1 h2 x hx
  exact pointwise I X (hn X h1 h2) x hx

end SKSharp.Lower.Proofs
