module
public import SX.Lower.Statements.Prescribed

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Low

private def pgHit {O : Type} (A : Cavity.Labels) (T : CompactTree (Name O))
    (U : CompactTree (Name O)) : Prop :=
  ∃ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∈ T.forkNodes

private def pgFresh {O : Type} (A : Cavity.Labels) (T : CompactTree (Name O))
    (U : CompactTree (Name O)) : Prop :=
  ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes

private theorem pg_conditional_admissible {O : Type} {f : CompactTree O → ℝ}
    (hf : Admissible f) (P : CompactTree O → Prop)
    (hm : ∀ t, MeasurableSet {c : CompactShape.clocks t | P (CompactShape.realize t c)}) :
    Admissible (fun U => if P U then f U else 0) := by
  constructor
  · intro t
    exact Measurable.ite (hm t) (hf.meas t) measurable_const
  · obtain ⟨C, hC, hb⟩ := hf.bdd
    refine ⟨C, hC, fun U => ?_⟩
    by_cases h : P U
    · simpa [h] using hb U
    · simpa [h] using hC

private theorem pg_fresh_meas {O : Type} [Fintype O]
    (A : Cavity.Labels) (T : CompactTree (Name O)) (t : CompactShape (Name O)) :
    MeasurableSet {c : CompactShape.clocks t |
      pgFresh A T (CompactShape.realize t c)} := by
  let _ := CompactShape.clockBorel t
  have hs (i : ℕ) : Measurable fun c : CompactShape.clocks t =>
      (CompactShape.realize t c).sharedLevel (mark i false) (mark i true) :=
    (CompactShape.continuous_sharedLevel (mark i false) (mark i true) t).measurable
  have hEq : {c : CompactShape.clocks t |
      pgFresh A T (CompactShape.realize t c)} =
      ⋂ i ∈ A, (fun c : CompactShape.clocks t =>
        (CompactShape.realize t c).sharedLevel (mark i false) (mark i true)) ⁻¹'
          ((T.forkNodes : Set Level)ᶜ) := by
    ext c
    simp [pgFresh]
  rw [hEq]
  exact Finset.measurableSet_biInter A fun i _ => hs i (Finset.measurableSet _).compl

private theorem pg_hit_meas {O : Type} [Fintype O]
    (A : Cavity.Labels) (T : CompactTree (Name O)) (t : CompactShape (Name O)) :
    MeasurableSet {c : CompactShape.clocks t |
      pgHit A T (CompactShape.realize t c)} := by
  let _ := CompactShape.clockBorel t
  have hEq : {c : CompactShape.clocks t |
      pgHit A T (CompactShape.realize t c)} =
      {c | ¬ pgFresh A T (CompactShape.realize t c)} := by
    ext c
    simp [pgHit, pgFresh]
  rw [hEq]
  exact (pg_fresh_meas A T t).compl

private theorem pg_pair_abs {O : Type} (a b : O) (w : O → Bool) :
    |pair a b w| ≤ 1 := by
  rw [pair_abs]

private theorem pg_pool_congr (K : Cavity.Labels) (j : ℕ)
    {f g : Cavity.Labels → ℝ}
    (h : ∀ A, A.card = j → f A = g A) :
    Cavity.poolAverage K j f = Cavity.poolAverage K j g := by
  unfold Cavity.poolAverage
  congr 1
  exact Finset.sum_congr rfl (fun A hA => h A (Finset.mem_powersetCard.mp hA).2)

private theorem pg_pool_add (K : Cavity.Labels) (j : ℕ)
    (f g : Cavity.Labels → ℝ) :
    Cavity.poolAverage K j (fun A => f A + g A) =
      Cavity.poolAverage K j f + Cavity.poolAverage K j g := by
  simp only [Cavity.poolAverage, Finset.sum_add_distrib, mul_add]

private theorem pg_tree_ordered {D : Trial} {j : ℕ} (τ : JointTimes j)
    (h : τ ∈ jointDomain D j (· < ·)) : (jointTree τ).orderedForks := by
  simp only [jointDomain, Set.mem_ofPred_eq] at h
  obtain ⟨hpw, hmem⟩ := h
  have hlist : (jointPast τ.1).map Prod.fst ++ [τ.2] = List.ofFn τ.1 ++ [τ.2] := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have hS : Placement.StrictAt 0 (jointTree τ) := by
    unfold jointTree
    rw [comb_order, hlist]
    refine List.pairwise_cons.mpr ⟨?_, hpw⟩
    intro b hb
    exact (hmem b hb).1.1
  exact hS.2

public theorem PrescribedGate : SKSharp.Low.PrescribedGateStatement := by
  intro hI P
  have hCharts := hI.charts P
  unfold Along at hCharts ⊢
  filter_upwards [hCharts] with b hb
  filter_upwards [hb] with n hn
  intro X hXb hXn s hs e x hx
  have hX := hn X hXb hXn
  have hdepth : depth s ≤ X.d := by
    unfold depth
    omega
  have hdom := hX.strict s hdepth e x hx
  let T : CompactTree (PName s) := X.initial s e x
  have hT : T.orderedForks := pg_tree_ordered (X.times s e x) hdom
  let w := CompactWeights.ofFree X.D.s (freeMeasure X.D)
  let a : JointName s.length := (none, false)
  let b' : JointName s.length := (none, true)
  let L : (JointName s.length → Bool) → ℝ := pair a b'
  obtain ⟨M, hM⟩ := hX.bounded s
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hG : ∀ z : JointName s.length → QuantitativePaper.Configuration X.D.N, ‖X.test s x z‖ ≤ C := by
    intro z
    rw [Real.norm_eq_abs]
    exact (hM x z).trans (le_max_left _ _)
  have hL : ∀ z : JointName s.length → Bool, |L z| ≤ 1 := by
    intro z
    exact pg_pair_abs a b' z
  let Bf : Cavity.Labels → CompactTree (PName s) → ℝ := fun A U =>
    scalarFactor X.Q X.D.profile.val L A U *
      clippedProductMoment X.D X.ht.1 X.D.profile.val (X.test s x) A U
  have hfBase (A : Cavity.Labels) : Admissible (Bf A) :=
    (scalar_admissible X.Q X.D.profile.val L hL A).mul
      (clippedProductMoment_admissible X.D X.ht.1 X.D.profile.val (X.test s x) hC hG A)
  have hfin : IsFiniteMeasure (freeMeasure X.D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite X.D.profile.val X.D.s
  let _ : IsFiniteMeasure (freeMeasure X.D) := hfin
  let Hf : Cavity.Labels → CompactTree (PName s) → ℝ := fun A U =>
    if pgHit A T U then Bf A U else 0
  let Nf : Cavity.Labels → CompactTree (PName s) → ℝ := fun A U =>
    if pgFresh A T U then Bf A U else 0
  have hHitAd (A : Cavity.Labels) : Admissible (Hf A) := by
    apply pg_conditional_admissible (hfBase A) (pgHit A T)
    exact fun t => pg_hit_meas A T t
  have hFreshAd (A : Cavity.Labels) : Admissible (Nf A) := by
    apply pg_conditional_admissible (hfBase A) (pgFresh A T)
    exact fun t => pg_fresh_meas A T t
  have hRunFull (A : Cavity.Labels) :
      productResponse X.D X.ht.1 X.Q (X.test s x) L T A =
        T.run w 0 (Cavity.tags marks A) (Bf A) := by
    unfold productResponse
    apply run_congr (keep := fun _ => False) w (by intro z hz; simp) 0 T hT
    intro U hU _ _
    dsimp [Bf]
    rw [clippedProductMoment_eq X.D X.ht.1 (X.test s x) A U
      (forward 0 U (Deletion.from_strict hU))]
  have hRunPrescribed (A : Cavity.Labels) :
      X.pRun s e x A = T.run w 0 (Cavity.tags marks A) (Hf A) := by
    change T.run w 0 (Cavity.tags marks A)
      (fun U => if pgHit A T U then
        scalarFactor X.Q X.D.profile.val L A U *
          productMoment X.D X.ht.1 (X.test s x) A U else 0) = _
    apply run_congr (keep := fun _ => False) w (by intro z hz; simp) 0 T hT
    intro U hU _ _
    dsimp [Hf, Bf]
    rw [clippedProductMoment_eq X.D X.ht.1 (X.test s x) A U
      (forward 0 U (Deletion.from_strict hU))]
  have hRunFresh (A : Cavity.Labels) :
      (T.run w 0 (Cavity.tags marks A) (fun U =>
        if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes then
          scalarFactor X.Q X.D.profile.val L A U *
            productMoment X.D X.ht.1 (X.test s x) A U else 0)) =
        T.run w 0 (Cavity.tags marks A) (Nf A) := by
    apply run_congr (keep := fun _ => False) w (by intro z hz; simp) 0 T hT
    intro U hU _ _
    dsimp [Nf, Bf]
    by_cases hf : ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes
    · have hp : pgFresh A T U := hf
      rw [ite_eq_left hf, ite_eq_left hp]
      rw [clippedProductMoment_eq X.D X.ht.1 (X.test s x) A U
        (forward 0 U (Deletion.from_strict hU))]
    · have hp : ¬ pgFresh A T U := hf
      rw [ite_eq_right hf, ite_eq_right hp]
  have hSplit (A : Cavity.Labels) :
      productResponse X.D X.ht.1 X.Q (X.test s x) L T A =
        X.pRun s e x A + T.run w 0 (Cavity.tags marks A) (fun U =>
          if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes then
            scalarFactor X.Q X.D.profile.val L A U *
              productMoment X.D X.ht.1 (X.test s x) A U else 0) := by
    have hpoint : Bf A = fun U => Hf A U + Nf A U := by
      funext U
      by_cases hh : pgHit A T U
      · have hn : ¬ pgFresh A T U := by
          intro hf
          rcases hh with ⟨i, hi, hfork⟩
          exact hf i hi hfork
        change Bf A U = (if pgHit A T U then Bf A U else 0) +
          (if pgFresh A T U then Bf A U else 0)
        rw [ite_eq_left hh, ite_eq_right hn]
        ring
      · have hf : pgFresh A T U := by
          intro i hi hfork
          exact hh ⟨i, hi, hfork⟩
        change Bf A U = (if pgHit A T U then Bf A U else 0) +
          (if pgFresh A T U then Bf A U else 0)
        rw [ite_eq_right hh, ite_eq_left hf]
        ring
    calc
      productResponse X.D X.ht.1 X.Q (X.test s x) L T A
          = T.run w 0 (Cavity.tags marks A) (Bf A) := hRunFull A
      _ = T.run w 0 (Cavity.tags marks A) (fun U => Hf A U + Nf A U) := by rw [hpoint]
      _ = T.run w 0 (Cavity.tags marks A) (Hf A) + T.run w 0 (Cavity.tags marks A) (Nf A) :=
        SKSharp.Thermal.admissible_run_add (hHitAd A) (hFreshAd A) X.D.s
          (freeMeasure X.D) 0 (Cavity.tags marks A) T
      _ = X.pRun s e x A + T.run w 0 (Cavity.tags marks A) (fun U =>
          if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes then
            scalarFactor X.Q X.D.profile.val L A U *
              productMoment X.D X.ht.1 (X.test s x) A U else 0) := by
        rw [← hRunPrescribed A, ← hRunFresh A]
  have hSlot : X.slot s 6 e x =
      Cavity.poolAverage (Finset.range 4) 3
        (fun A => (X.Q.alpha / 2) ^ A.card *
          productResponse X.D X.ht.1 X.Q (X.test s x) L T A) /
        (Nat.factorial 3 : ℝ) := by
    simp [SKSharp.Low.Sample.slot, SKSharp.Low.Sample.terms, jointTerms,
      SKSharp.Heat.Sites.combCubic, SKSharp.Heat.Sites.combTaylorTerm,
      SKSharp.Low.Sample.initial, SKSharp.Low.Sample.times, T, a, b', L]
  have hFresh : X.fresh s e x =
      Cavity.poolAverage (Finset.range 4) 3
        (fun A => (X.Q.alpha / 2) ^ A.card * T.run w 0 (Cavity.tags marks A) (fun U =>
          if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes then
            scalarFactor X.Q X.D.profile.val (pair a b') A U *
              productMoment X.D X.ht.1 (X.test s x) A U else 0)) /
        (Nat.factorial 3 : ℝ) := by
    unfold SKSharp.Low.Sample.fresh
    dsimp [T, w, a, b', SKSharp.Low.Sample.initial, SKSharp.Low.Sample.times]
    rfl
  have hAvg : Cavity.poolAverage (Finset.range 4) 3
        (fun A => (X.Q.alpha / 2) ^ A.card *
          productResponse X.D X.ht.1 X.Q (X.test s x) L T A) =
      Cavity.poolAverage (Finset.range 4) 3
        (fun A => (X.Q.alpha / 2) ^ A.card * X.pRun s e x A) +
      Cavity.poolAverage (Finset.range 4) 3
        (fun A => (X.Q.alpha / 2) ^ A.card * T.run w 0 (Cavity.tags marks A) (fun U =>
          if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes then
            scalarFactor X.Q X.D.profile.val L A U *
              productMoment X.D X.ht.1 (X.test s x) A U else 0)) := by
    unfold Cavity.poolAverage
    calc
      Cavity.poolAverage (Finset.range 4) 3
          (fun A => (X.Q.alpha / 2) ^ A.card *
            productResponse X.D X.ht.1 X.Q (X.test s x) L T A)
        = Cavity.poolAverage (Finset.range 4) 3
          (fun A => (X.Q.alpha / 2) ^ A.card *
            (X.pRun s e x A + T.run w 0 (Cavity.tags marks A) (fun U =>
              if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes then
                scalarFactor X.Q X.D.profile.val L A U *
                  productMoment X.D X.ht.1 (X.test s x) A U else 0))) := by
            apply pg_pool_congr (Finset.range 4) 3
            intro A hA
            rw [hSplit A]
      _ = Cavity.poolAverage (Finset.range 4) 3
            (fun A => (X.Q.alpha / 2) ^ A.card * X.pRun s e x A) +
          Cavity.poolAverage (Finset.range 4) 3
            (fun A => (X.Q.alpha / 2) ^ A.card * T.run w 0 (Cavity.tags marks A) (fun U =>
              if ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ T.forkNodes then
                scalarFactor X.Q X.D.profile.val L A U *
                  productMoment X.D X.ht.1 (X.test s x) A U else 0)) := by
            unfold Cavity.poolAverage
            simp_rw [mul_add]
            simp only [Finset.sum_add_distrib]
            ring
  unfold SKSharp.Low.Sample.prescribed
  rw [hSlot, hFresh, hAvg]
  ring

end SKSharp.Lower.Proofs
