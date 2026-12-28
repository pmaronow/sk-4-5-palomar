module
public import SX.Lower.Statements.Secant
public import KSitesPhysicalIntegrated
public import KSitesAMoving
public import PlacementComb

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper
open QuantitativePaper QuantitativeFollowup
open scoped Classical Topology
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.MarkedNames
open SKSharp.Heat.Sites SKSharp.Scalar SKSharp.Low

private theorem retime_comb {X : Type} (g : ClockLevel → ClockLevel)
    (x y : X) (p : ClockLevel) (b : Placement.Observations X) :
    (Placement.combTree x y p b).retimeClocks g =
      Placement.combTree x y (g p) (b.map fun z => (g z.1, z.2.1, z.2.2)) := by
  induction b with
  | nil => rfl
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    rw [Placement.comb_cons, List.map_cons, Placement.comb_cons]
    simp only [CompactTree.retimeClocks, CompactForest.retimeClocks, ih]
    simp [CompactTree.retimeClocks, CompactTree.twig]

private theorem comb_ordered {X : Type} (a : ClockLevel) (B : Placement.Observations X)
    (h : List.Pairwise (· < ·) (a :: B.map Prod.fst)) :
    (Placement.comb B).ordered a := by
  induction B generalizing a with
  | nil => trivial
  | cons z B ih =>
    obtain ⟨q, c, d⟩ := z
    have hp := (List.pairwise_cons.mp h)
    have haq : a < q := hp.1 q (by simp)
    have ht : List.Pairwise (· < ·) (q :: B.map Prod.fst) := by
      simpa only [List.map_cons] using hp.2
    have htail := ih q ht
    exact ⟨haq.le, htail⟩

private theorem comb_past_le_cut {X : Type} (a : ClockLevel) (B : Placement.Observations X)
    (h : (Placement.comb B).ordered a) :
    ∀ q ∈ B.map Prod.fst, q ≤ (Placement.comb B).cut a := by
  induction B generalizing a with
  | nil => simp
  | cons z B ih =>
    obtain ⟨p, c, d⟩ := z
    change a ≤ p ∧ (Placement.comb B).ordered p at h
    intro q hq
    simp only [List.map_cons, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Spine.le_cut h.2
    · exact ih p h.2 q hq

private theorem comb_avoidsWindow {X : Type} (a : ClockLevel) (B : Placement.Observations X)
    (p₀ p₁ : ClockLevel)
    (hB : ∀ q ∈ B.map Prod.fst, q ≤ (Placement.comb B).cut a)
    (hcut : (Placement.comb B).cut a < p₀) :
    (Placement.comb B).avoidsWindow (Icc p₀ p₁) := by
  induction B generalizing a with
  | nil => trivial
  | cons z B ih =>
    obtain ⟨q, c, d⟩ := z
    have hq : q ≤ (Placement.comb ((q,c,d)::B)).cut a := hB q (by simp)
    have hqnot : q ∉ Icc p₀ p₁ := by
      intro hqwin
      exact (not_lt_of_ge (le_trans hqwin.1 hq)) hcut
    have htail : ∀ r ∈ B.map Prod.fst, r ≤ (Placement.comb B).cut q := by
      intro r hr
      have hr' := hB r (by simp [hr])
      exact hr'
    simp only [Placement.comb, Spine.avoidsWindow]
    refine ⟨hqnot, by simp [CompactForest.windowForks], ?_, by simp [CompactForest.windowForks]⟩
    exact ih q htail hcut

private theorem physicalPairChart_eq_comb {P : Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (x : ℝ) (q : Level) :
    physicalPairChart X.D X.hc (X.secSpine s x) (none,false) (none,true) q =
      Placement.combTree (.inl (none,false)) (.inl (none,true))
        ((trialClockEquiv X.D X.hc).symm q) (jointPast (X.past (row s) x)) := by
  have hψ (r : Level) : (trialClockEquiv X.D X.hc).symm (varianceMap X.D r) = r := by
    rw [← trialClockEquiv_eq X.D X.hc, Homeomorph.symm_apply_apply]
  unfold physicalPairChart
  change (Placement.combTree (.inl (none,false)) (.inl (none,true)) q
      (jointPast (fun i => varianceMap X.D (X.past (row s) x i)))).retimeClocks
        (trialClockEquiv X.D X.hc).symm = _
  rw [retime_comb]
  have hlist :
      (jointPast (fun i => varianceMap X.D (X.past (row s) x i))).map
          (fun z => ((trialClockEquiv X.D X.hc).symm z.1, z.2.1, z.2.2)) =
        jointPast (X.past (row s) x) := by
    simp only [jointPast, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [hψ]
  rw [hlist]

private def jointCombList {j : ℕ} (u : Fin j → Level) : List (Name (JointName j)) :=
  (jointPast u).flatMap (fun z => [z.2.1, z.2.2]) ++
    [Sum.inl (none,false), Sum.inl (none,true)]

private theorem jointPast_side_mem {j : ℕ} (u : Fin j → Level) (a : Name (JointName j))
    (h : a ∈ (jointPast u).flatMap (fun z => [z.2.1,z.2.2])) :
    ∃ i c, a = Sum.inl (some i,c) := by
  obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp h
  unfold jointPast at hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private theorem jointPast_side_nodup {j : ℕ} (u : Fin j → Level) :
    ((jointPast u).flatMap (fun z => [z.2.1,z.2.2])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro z hz
    unfold jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp
  · unfold jointPast
    rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hne : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private theorem jointCombList_nodup {j : ℕ} (u : Fin j → Level) :
    (jointCombList u).Nodup := by
  unfold jointCombList
  rw [List.nodup_append']
  refine ⟨jointPast_side_nodup u, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i, c, rfl⟩ := jointPast_side_mem u a ha
  simp at hb

private theorem jointCombList_mem {j : ℕ} (u : Fin j → Level) (a : Name (JointName j)) :
    a ∈ jointCombList u ↔ ∃ o, a = Sum.inl o := by
  constructor
  · intro h
    unfold jointCombList at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, c, rfl⟩ := jointPast_side_mem u a h
      exact ⟨_, rfl⟩
    · simp at h
      rcases h with rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨o, rfl⟩
    obtain ⟨i, c⟩ := o
    unfold jointCombList
    cases i with
    | none =>
      cases c
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_right _ (by simp)
    | some i =>
      have hz : (u i, Sum.inl (some i,false), Sum.inl (some i,true)) ∈ jointPast u := by
        unfold jointPast
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hz, by cases c <;> simp⟩)

private theorem emptyNames_mem_iff {j : ℕ} (a : Name (JointName j)) :
    a ∈ (Heat.Sites.emptyNames (JointName j)).val ↔ ∃ o, a = Sum.inl o := by
  rcases a with o | ⟨i,c⟩
  · exact ⟨fun _ => ⟨o,rfl⟩,
      fun _ => Finset.mem_val.mpr (active_original ∅ o)⟩
  · constructor
    · intro h
      have hm := (active_mark (O := JointName j) ∅ i c).mp (Finset.mem_val.mp h)
      simp at hm
    · rintro ⟨o,h⟩
      cases h

private theorem jointComb_labels {j : ℕ} (u : Fin j → Level) (q : Level) :
    (Placement.combTree (.inl (none,false)) (.inl (none,true)) q (jointPast u)).labels =
      (Heat.Sites.emptyNames (JointName j)).val := by
  have hlist : (Placement.combTree (.inl (none,false)) (.inl (none,true)) q (jointPast u)).labels =
      (jointCombList u : Multiset (Name (JointName j))) := by
    unfold jointCombList
    rw [Placement.comb_labels]
    rfl
  rw [hlist]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (jointCombList_nodup u))
    (Heat.Sites.emptyNames (JointName j)).nodup).2 ?_
  intro a
  rw [Multiset.mem_coe, jointCombList_mem, emptyNames_mem_iff]

public theorem SecantDerivative : SKSharp.Low.SecantDerivativeStatement := by
  intro norm P G X hGeo hCharts s hs x hx y hy
  let n₀ := X.n - 1
  have hn₀ : 0 < n₀ := by
    dsimp [n₀]
    have := X.hn
    omega
  have hN₀ : X.D.N = n₀ + 1 := by
    dsimp [n₀]
    rw [X.hN]
    have := X.hn
    omega
  have hρ : 0 < X.D.ρ := (Set.mem_Ioo.mp X.ht).1
  have hdepth : depth (row s) ≤ X.d := by
    unfold depth row
    simp only [List.length_append, List.length_singleton]
    omega
  have hdom := hCharts.strict (row s) hdepth true x hx
  have hpastpair : List.Pairwise (· < ·) (List.ofFn (X.past (row s) x)) :=
    (List.pairwise_append.mp hdom.1).1
  have hvar := (CompactRow.trialVarianceClock_properties X.D X.hc).2.1
  have hvar0 := (CompactRow.trialVarianceClock_properties X.D X.hc).2.2.1
  have hpastpos : ∀ p ∈ List.ofFn (X.past (row s) x), 0 < p := by
    intro p hp
    have hpdom := hdom.2 p (List.mem_append_left _ hp)
    exact hpdom.1.1
  have h0past : List.Pairwise (· < ·) (0 :: List.ofFn (X.past (row s) x)) := by
    rw [List.pairwise_cons]
    exact ⟨hpastpos, hpastpair⟩
  have hvarpair : List.Pairwise (· < ·)
      ((0 :: List.ofFn (X.past (row s) x)).map (varianceMap X.D)) :=
    List.pairwise_map.mpr (h0past.imp (by intro a b hab; exact hvar hab))
  rw [List.map_cons, hvar0] at hvarpair
  let B := jointPast (fun i => varianceMap X.D (X.past (row s) x i))
  have hBfst : B.map Prod.fst = List.map (varianceMap X.D) (List.ofFn (X.past (row s) x)) := by
    simp [B, jointPast, List.map_ofFn, Function.comp_def]
  have hBpair : List.Pairwise (· < ·) (0 :: B.map Prod.fst) := by
    rw [hBfst]
    exact hvarpair
  let S : Spine (Name (JointName (row s).length)) := Placement.comb B
  have hSdef : S = X.secSpine s x := rfl
  have hTdef : S.cut 0 = X.secCut s x := rfl
  have hWdef : descendantPairWeight X.D X.hc hρ (X.test (row s) x) 0 S = X.secPair s x := rfl
  have hLawdef : parisiFreeMeasure (imageProfile X.D) X.D.s = X.secLaw := rfl
  have hSordered : S.ordered 0 := by
    exact comb_ordered 0 B hBpair
  have hcutq : (S.cut 0 : ℝ) < y := hy.1
  have hy0 : 0 < y := lt_of_le_of_lt (X.secCut s x).property.1 hcutq
  have hy1 : y < 1 := by
    exact lt_of_lt_of_le hy.2 (X.secPos s x true).property.2
  have hqcoe : ((kernelLevel y : Level) : ℝ) = y := by
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hy0.le, hy1.le⟩)
  let q : Level := kernelLevel y
  have hcutq' : S.cut 0 < q := by
    change (S.cut 0 : ℝ) < (q : ℝ)
    rw [hqcoe]
    exact hcutq
  have hpastcut : ∀ r ∈ B.map Prod.fst, r ≤ S.cut 0 := by
    exact comb_past_le_cut 0 B hSordered
  let p₀ : Level := kernelLevel (((S.cut 0 : ℝ) + y) / 2)
  let p₁ : Level := kernelLevel ((y + 1) / 2)
  have hp₀coe : (p₀ : ℝ) = ((S.cut 0 : ℝ) + y) / 2 := by
    dsimp only [p₀, kernelLevel]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (by
      constructor
      · linarith [(S.cut 0).property.1]
      · linarith [hcutq, hy1]))
  have hp₁coe : (p₁ : ℝ) = (y + 1) / 2 := by
    dsimp only [p₁, kernelLevel]
    exact congrArg Subtype.val
      (projIcc_of_mem zero_le_one (by constructor <;> linarith [hy0, hy1]))
  have hcutp₀ : (S.cut 0 : ℝ) < p₀ := by rw [hp₀coe]; linarith
  have hp₀q : p₀ ≤ q := by
    change (p₀ : ℝ) ≤ (q : ℝ)
    rw [hp₀coe, hqcoe]
    linarith
  have hqp₁ : q ≤ p₁ := by
    change (q : ℝ) ≤ (p₁ : ℝ)
    rw [hqcoe, hp₁coe]
    linarith
  have hp₀pos : 0 < p₀ := by
    change (0:ℝ) < (p₀:ℝ)
    rw [hp₀coe]
    linarith [hy0, (S.cut 0).property.1]
  have hp₀p₁ : p₀ < p₁ := by
    change (p₀:ℝ) < (p₁:ℝ)
    rw [hp₀coe, hp₁coe]
    linarith [hcutq]
  have hp₁lt : p₁ < 1 := by
    change (p₁:ℝ) < 1
    rw [hp₁coe]
    linarith [hy1]
  have hAvoid : S.avoidsWindow (Icc p₀ p₁) := by
    exact comb_avoidsWindow 0 B p₀ p₁ hpastcut hcutp₀
  have hListAtP₀ : List.Pairwise (· < ·) (0 :: (B.map Prod.fst ++ [p₀])) := by
    rw [← List.cons_append]
    apply List.pairwise_append.mpr
    refine ⟨hBpair, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst b
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hp₀pos
    · exact (lt_of_le_of_lt (hpastcut a ha) hcutp₀)
  have hStrict : StrictAt 0 (S.pairChart (.inl (none,false)) (.inl (none,true)) p₀) := by
    change StrictAt 0 (Placement.combTree (.inl (none,false)) (.inl (none,true)) p₀ B)
    exact (Placement.comb_order _ _ _ _ _).mpr hListAtP₀
  have hReduced : (S.pairChart (.inl (none,false)) (.inl (none,true)) p₀).Reduced := by
    change (Placement.combTree (.inl (none,false)) (.inl (none,true)) p₀ B).Reduced
    exact Placement.comb_reduced (.inl (none,false)) (.inl (none,true)) B p₀
  have hGeo : LinearSpineGeometry S (none,false) (none,true) p₀ p₁ := by
    refine ⟨hp₀pos, hp₀p₁, hp₁lt, hAvoid, hStrict.2, hStrict.1, hReduced, ?_⟩
    change (Placement.combTree (.inl (none,false)) (.inl (none,true)) p₀ B).labels = _
    exact jointComb_labels (fun i => varianceMap X.D (X.past (row s) x i)) p₀
  have hα := CompactRow.ofTrial_alpha X.D hn₀ hN₀ X.ht X.hc
  have hQalpha : X.Q.alpha = incidentVariance X.D := by
    change (CompactRow.ofTrial X.D hn₀ X.ht X.hc).alpha = _
    exact hα
  have hβ : siteScalarBeta X.D ^ 2 = scalarSpeed X.D := by
    unfold siteScalarBeta
    exact Real.sq_sqrt (le_of_lt X.hc.2.2.1)
  have hμ : imageProfile X.D ∈ scalarFloor X.D.s := X.mass.2.1
  have hν : ∀ r, parisiFreeMeasure (imageProfile X.D) X.D.s {r} = 0 := by
    intro r
    rw [← X.mass.2.2.1]
    exact X.mass.2.2.2.2.2.1 r
  have hIgnore := hCharts.ignore (row s) x
  have hab : ((none,false) : JointName ((row s).length)) ≠ (none,true) := by
    intro h
    have h' : false = true := congrArg Prod.snd h
    cases h'
  have hEqAt : ∀ z ∈ Ioo (p₀:ℝ) p₁,
      X.secOff s x z = X.Q.alpha / 2 *
        scalarLinearKernelAlong X.D X.hc hρ (X.test (row s) x)
          (none,false) (none,true) 0 (imageProfile X.D) S z := by
    intro z hz
    have hz01 : z ∈ Icc (0:ℝ) 1 := ⟨le_trans p₀.property.1 hz.1.le,
      hz.2.le.trans p₁.property.2⟩
    have hzc : ((kernelLevel z : Level) : ℝ) = z :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz01)
    let qz : Level := kernelLevel z
    have hp₀qz : p₀ ≤ qz := by
      change (p₀:ℝ) ≤ (qz:ℝ)
      rw [hzc]
      exact hz.1.le
    have hqz₁ : qz < 1 := by
      change (qz:ℝ) < 1
      rw [hzc]
      exact lt_of_lt_of_le hz.2 p₁.property.2
    have hcutqz : S.cut 0 < qz := by
      change (S.cut 0:ℝ) < (qz:ℝ)
      rw [hzc]
      exact (hcutp₀.trans (show (p₀:ℝ) < z by exact hz.1))
    have hqzWin : qz ∈ Icc p₀ p₁ := ⟨hp₀qz, by
      change (qz:ℝ) ≤ (p₁:ℝ)
      rw [hzc]
      exact hz.2.le⟩
    have hEx : S.excludesClock qz :=
      S.excludesClock_of_avoidsWindow (Icc p₀ p₁) qz hqzWin hAvoid
    have hFacts := hGeo.at_least hp₀qz
    have hBridge := linearResponseOff_chart X.D hn₀ hN₀ X.ht X.hc X.mass
      (X.test (row s) x) hab 0 hGeo hp₀qz
    have hPhysical :
        X.secOff s x z = X.Q.alpha / 2 *
          linearResponseOff X.D hρ X.Q (X.test (row s) x) (none,false) (none,true)
            (physicalPairChart X.D X.hc S (none,false) (none,true) qz) 0
              ((trialClockEquiv X.D X.hc).symm qz) := by
      rw [hSdef, SKSharp.Low.Sample.secOff, SKSharp.jointOff, physicalPairChart_eq_comb]
    have hQ : X.Q = CompactRow.ofTrial X.D hn₀ X.ht X.hc := rfl
    rw [hQ] at hPhysical
    rw [hPhysical, hBridge]
    have hScalar := scalarLinearOff_eq_kernelAlong X.D X.hc hρ
      (X.test (row s) x) (none,false) (none,true)
      hab hIgnore 0 (imageProfile X.D) hμ hν
      S qz hqz₁ hcutqz hEx hFacts.1 hFacts.2.1 hFacts.2.2.1 hFacts.2.2.2
    change X.Q.alpha / 2 * scalarLinearOff X.D X.hc hρ
      (X.test (row s) x) (none,false) (none,true) 0 (imageProfile X.D)
        (S.pairChart (.inl (none,false)) (.inl (none,true)) qz) qz = _
    rw [hScalar, hzc]
  have hDer := scalarLinearKernelAlong_hasDerivAt X.D X.hc hρ
    (X.test (row s) x) (none,false) (none,true) 0 (imageProfile X.D) hμ hν S
    (show y ∈ Ioo (S.cut 0:ℝ) 1 from ⟨hcutq, hy1⟩)
  have hEq : (fun z => X.secOff s x z) =ᶠ[𝓝 y]
      (fun z => X.Q.alpha / 2 *
        scalarLinearKernelAlong X.D X.hc hρ (X.test (row s) x)
          (none,false) (none,true) 0 (imageProfile X.D) S z) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show y ∈ Ioo (p₀:ℝ) p₁ from
      ⟨by rw [hp₀coe]; linarith [hcutq], by rw [hp₁coe]; linarith [hy1]⟩)] with z hz
    exact hEqAt z hz
  have hDerScaled := hDer.const_mul (X.Q.alpha / 2)
  have hSlope : X.Q.alpha / 2 *
      scalarLinearKernelSlope X.D X.hc hρ (X.test (row s) x)
        (none,false) (none,true) 0 (imageProfile X.D) S y =
      X.secInside s x y + X.secOutside s x y := by
    rw [hQalpha]
    unfold SKSharp.Low.Sample.secInside SKSharp.Low.Sample.secOutside
      SKSharp.blend scalarLinearKernelSlope
    dsimp only
    rw [hTdef, hWdef, hLawdef, hSdef]
    rw [hβ]
    ring_nf
  rw [← hSlope]
  apply hDerScaled.congr_of_eventuallyEq
  exact hEq

end SKSharp.Lower.Proofs
