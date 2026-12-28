module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.EL SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.MarkedNames
open SKSharp.Heat.CompactRow SKSharp.Cavity MeasureTheory Set
open scoped Classical BigOperators

noncomputable section

private theorem jt_size (p : Level) :
    (SKSharp.jointTree (emptyTimes p)).size = 3 := rfl

private theorem jt_retime (p : Level) :
    (SKSharp.jointTree (emptyTimes p)).retimeClocks id = SKSharp.jointTree (emptyTimes p) := rfl

private theorem jt_ordered (p : Level) :
    (SKSharp.jointTree (emptyTimes p)).orderedForks :=
  (SKSharp.Scalar.scalarPairTree_order_before (X := SKSharp.EL.CubicName) p
    (.inl (none, false)) (.inl (none, true))).1

private theorem abs_sum_le_length (c : ℝ) :
    ∀ l : List ℝ, (∀ x ∈ l, |x| ≤ c) → |l.sum| ≤ (l.length : ℝ) * c
  | [], _ => by simp
  | x :: l, h => by
    have h1 : |x| ≤ c := h x (by simp)
    have h2 := abs_sum_le_length c l (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons, List.length_cons]
    calc |x + l.sum| ≤ |x| + |l.sum| := abs_add_le _ _
      _ ≤ c + (l.length : ℝ) * c := add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ℝ) * c := by push_cast; ring

private theorem abs_div_factorial_le (x F : ℝ) (hF : 1 ≤ F) : |x / F| ≤ |x| := by
  rw [abs_div, abs_of_nonneg (by linarith : (0:ℝ) ≤ F)]
  exact div_le_self (abs_nonneg x) hF

private theorem alpha_bounds (s : SKSharp.EL.Site) :
    0 ≤ s.Q.alpha ∧ s.Q.alpha ≤ s.D.β ^ 2 := by
  have hα : s.Q.alpha = s.D.β ^ 2 * (1 - s.D.ρ) * (((s.D.N : ℝ) - 1) / (s.D.N : ℝ)) := by
    have h : s.Q.alpha = incidentVariance s.D :=
      SKSharp.Heat.CompactRow.ofTrial_alpha s.D s.hm s.size s.time _
    rw [h]
    unfold incidentVariance oldTime
    ring
  have hN : (s.D.N : ℝ) = (s.m : ℝ) + 1 := by
    rw [s.size]; push_cast; ring
  have hm : (1:ℝ) ≤ (s.m : ℝ) := by exact_mod_cast s.hm
  have hρ := Set.mem_Ioo.mp s.time
  have hx0 : 0 ≤ ((s.D.N : ℝ) - 1) / (s.D.N : ℝ) := by
    rw [hN]; apply div_nonneg <;> linarith
  have hx1 : ((s.D.N : ℝ) - 1) / (s.D.N : ℝ) ≤ 1 := by
    rw [hN, div_le_one (by linarith)]; linarith
  have hr0 : 0 ≤ 1 - s.D.ρ := by linarith [hρ.2]
  have hr1 : 1 - s.D.ρ ≤ 1 := by linarith [hρ.1]
  have hb2 : 0 ≤ s.D.β ^ 2 := sq_nonneg _
  have hrx : (1 - s.D.ρ) * (((s.D.N : ℝ) - 1) / (s.D.N : ℝ)) ≤ 1 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hx1)]
  rw [hα]
  constructor
  · exact mul_nonneg (mul_nonneg hb2 hr0) hx0
  · calc s.D.β ^ 2 * (1 - s.D.ρ) * (((s.D.N : ℝ) - 1) / (s.D.N : ℝ))
        = s.D.β ^ 2 * ((1 - s.D.ρ) * (((s.D.N : ℝ) - 1) / (s.D.N : ℝ))) := by ring
      _ ≤ s.D.β ^ 2 * 1 := mul_le_mul_of_nonneg_left hrx hb2
      _ = s.D.β ^ 2 := mul_one _

private theorem response_routes (s : SKSharp.EL.Site) (p : Level) (A : Labels)
    (l : List (SKSharp.EL.CubicName × Level))
    (hU : Unused 0 (SKSharp.jointTree (emptyTimes p)) l)
    (hN : l.map Prod.fst = tags marks A) :
    productResponse s.D s.time.1 s.Q (fun _ => 1) (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight)
        (SKSharp.jointTree (emptyTimes p)) A =
      ((routes 0 l (SKSharp.jointTree (emptyTimes p))).map fun R =>
        integrateSlots (CompactWeights.ofFree s.D.s (freeMeasure s.D)).free
          (R.panel (CompactWeights.ofFree s.D.s (freeMeasure s.D))
            (endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1)
              (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) A))
          R.freeSlots id).sum := by
  classical
  have hνFin : IsFiniteMeasure (freeMeasure s.D) := by
    unfold freeMeasure; infer_instance
  have : IsFiniteMeasure (CompactWeights.ofFree s.D.s (freeMeasure s.D)).free := hνFin
  have hLb : ∀ z, |(pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) z| ≤ 1 :=
    fun z => (pair_abs _ _ z).le
  obtain ⟨C, hb⟩ : ∃ C : ℝ, ∀ V,
      ‖endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1)
        (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) A V‖ ≤ C :=
    ⟨_, fun V => endpointCubicTest_bound s.D s.time.1 s.Q id zero_le_two zero_le_one
      (fun x hx => hx) (fun _ => 1) (fun _ => by simp) _ hLb A V⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb (SKSharp.jointTree (emptyTimes p)))
  have hf : TreeTestMeasurable (fun _ : Unit => endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1)
      (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) A) :=
    endpointCubicTest_measurable s.D s.time.1 s.Q id measurable_id (fun _ : Unit => fun _ => (1:ℝ))
      (fun _ => measurable_const) _ hLb A
  have key := run_panels (w := CompactWeights.ofFree s.D.s (freeMeasure s.D))
    (CompactWeights.ofFree_bounded s.D.s (freeMeasure s.D))
    (CompactWeights.ofFree_left_measurable s.D.s (freeMeasure s.D))
    (CompactWeights.ofFree_right_measurable s.D.s (freeMeasure s.D)) hf hC hb hU id
  rw [jt_retime, hN] at key
  rw [← endpointCubicTest_run s.D s.time.1 s.Q (fun _ => 1)
    (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) A (SKSharp.jointTree (emptyTimes p))
    (jt_ordered p)]
  exact key

public theorem CubicPool : SKSharp.EL.CubicPoolStatement := by
  intro β hβ
  refine ⟨(β ^ 2 / 2) ^ 3 * 30 ^ 6 * |SKSharp.EL.cubePanelCap β| * 49 + 1, ?_, ?_⟩
  · have : 0 ≤ (β ^ 2 / 2) ^ 3 * 30 ^ 6 * |SKSharp.EL.cubePanelCap β| * 49 := by positivity
    linarith
  intro s hs p hp Y hY H
  have hterm : s.term 6 p = poolAverage SKSharp.EL.pool 3 (fun A =>
      (s.Q.alpha / 2) ^ A.card * productResponse s.D s.time.1 s.Q (fun _ => 1)
        (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) (SKSharp.jointTree (emptyTimes p)) A) /
      ((Nat.factorial 3 : ℕ) : ℝ) := rfl
  have hbound : ∀ A ∈ (SKSharp.EL.pool).powersetCard 3,
      |(s.Q.alpha / 2) ^ A.card * productResponse s.D s.time.1 s.Q (fun _ => 1)
        (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) (SKSharp.jointTree (emptyTimes p)) A|
        ≤ (β ^ 2 / 2) ^ 3 * 30 ^ 6 * |SKSharp.EL.cubePanelCap β| * 49 * Y := by
    intro A hA
    have hA3 : A.card = 3 := (Finset.mem_powersetCard.mp hA).2
    obtain ⟨k, hk, hnd, hout⟩ := exists_slots_outside
      (insert 0 (SKSharp.jointTree (emptyTimes p)).forkNodes)
      (tags marks A : List SKSharp.EL.CubicName)
    have hlen : k.length = 6 := by
      have h := congrArg List.length hk
      rw [List.length_map, SKSharp.Heat.CompactRow.tags_card, hA3] at h
      omega
    have hU : Unused 0 (SKSharp.jointTree (emptyTimes p)) k :=
      ⟨hnd, fun z hz => ⟨fun h => hout z hz (Finset.mem_insert.mpr (Or.inl h)),
        fun h => hout z hz (Finset.mem_insert.mpr (Or.inr h))⟩⟩
    have hkey := response_routes s p A k hU hk
    have hlenR : (routes 0 k (SKSharp.jointTree (emptyTimes p))).length ≤ 30 ^ 6 := by
      have h := route_count 0 k (SKSharp.jointTree (emptyTimes p))
      rw [jt_size, hlen] at h
      exact h.trans (by norm_num)
    have hα := alpha_bounds s
    rw [hs] at hα
    have hc0 : 0 ≤ |SKSharp.EL.cubePanelCap β| * (49 * Y) :=
      mul_nonneg (abs_nonneg _) (by linarith)
    have hroute : ∀ R ∈ routes 0 k (SKSharp.jointTree (emptyTimes p)),
        |integrateSlots (CompactWeights.ofFree s.D.s (freeMeasure s.D)).free
          (R.panel (CompactWeights.ofFree s.D.s (freeMeasure s.D))
            (endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1)
              (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) A))
          R.freeSlots id| ≤ |SKSharp.EL.cubePanelCap β| * (49 * Y) := by
      intro R hR
      let r : SKSharp.EL.CubicRoute :=
        { p := p, A := A, tape := k, R := R, card := hA3, names := hk, unused := hU, placed := hR }
      have h := (H r rfl).2
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hP : |((routes 0 k (SKSharp.jointTree (emptyTimes p))).map fun R =>
        integrateSlots (CompactWeights.ofFree s.D.s (freeMeasure s.D)).free
          (R.panel (CompactWeights.ofFree s.D.s (freeMeasure s.D))
            (endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1)
              (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) A))
          R.freeSlots id).sum| ≤ 30 ^ 6 * (|SKSharp.EL.cubePanelCap β| * (49 * Y)) := by
      refine (abs_sum_le_length (|SKSharp.EL.cubePanelCap β| * (49 * Y)) _ ?_).trans ?_
      · intro x hx
        obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hx
        exact hroute R hR
      · rw [List.length_map]
        have hlenR' : ((routes 0 k (SKSharp.jointTree (emptyTimes p))).length : ℝ) ≤ 30 ^ 6 := by
          exact_mod_cast hlenR
        exact mul_le_mul_of_nonneg_right hlenR' hc0
    have h0 : 0 ≤ s.Q.alpha / 2 := by linarith [hα.1]
    have h1 : |(s.Q.alpha / 2) ^ A.card| ≤ (β ^ 2 / 2) ^ 3 := by
      rw [hA3, abs_pow, abs_of_nonneg h0]
      exact pow_le_pow_left₀ h0 (by linarith [hα.2]) 3
    rw [hkey, abs_mul]
    calc |(s.Q.alpha / 2) ^ A.card| * |((routes 0 k (SKSharp.jointTree (emptyTimes p))).map fun R =>
          integrateSlots (CompactWeights.ofFree s.D.s (freeMeasure s.D)).free
            (R.panel (CompactWeights.ofFree s.D.s (freeMeasure s.D))
              (endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1)
                (pair SKSharp.EL.cubeLeft SKSharp.EL.cubeRight) A))
            R.freeSlots id).sum|
        ≤ (β ^ 2 / 2) ^ 3 * (30 ^ 6 * (|SKSharp.EL.cubePanelCap β| * (49 * Y))) :=
          mul_le_mul h1 hP (abs_nonneg _) (by positivity)
      _ = (β ^ 2 / 2) ^ 3 * 30 ^ 6 * |SKSharp.EL.cubePanelCap β| * 49 * Y := by ring
  have hpool := abs_poolAverage_le SKSharp.EL.pool (by simp [SKSharp.EL.pool]) hbound
  have hF : (1:ℝ) ≤ ((Nat.factorial 3 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos 3)
  rw [hterm]
  calc _ ≤ _ := abs_div_factorial_le _ _ hF
    _ ≤ (β ^ 2 / 2) ^ 3 * 30 ^ 6 * |SKSharp.EL.cubePanelCap β| * 49 * Y := hpool
    _ ≤ ((β ^ 2 / 2) ^ 3 * 30 ^ 6 * |SKSharp.EL.cubePanelCap β| * 49 + 1) * Y := by
      linarith

end

end SKSharp.EarlyLong.Proofs
