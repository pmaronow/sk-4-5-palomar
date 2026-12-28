module
public import SX.Short.Statements.MovingExterior
import ShortMixedScalarDelete
import KCompactWindowSupport
import KBinaryScalarPayoff
import KSitesLinearLimit
import KScalarPairMarginal
import KSitesImageClock
import KScalarNativeWeights
import SitesLinear
import PlacementComb

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Scalar SKSharp.Heat.CompactShape
open SKSharp.Heat.Sites (siteScalarBeta)
open scoped Classical

set_option maxHeartbeats 1000000

section Generic

variable {X : Type}

private noncomputable def gcov (β : ℝ) (μ : Paper.ParisiMeasure) (kA kB : X → Bool)
    (B : ClockLevel → ℝ) (g : ClockGate X) (T : CompactTree X) : ℝ :=
  if T.labels.Nodup then clockGateFactor B g T * scalarCovariance β μ kA kB T else 0

private theorem gcov_ready (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (kA kB : X → Bool)
    (B : ClockLevel → ℝ) (hB : Measurable B) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ r, |B r| ≤ C)
    (x y : X) : Deletion.Ready (gcov β μ kA kB B (x,y,true)) := by
  constructor
  · intro T U e
    unfold gcov
    rw [← e.labels]
    split_ifs with h
    · have h1 : clockGateFactor B (x,y,true) T = clockGateFactor B (x,y,true) U := by
        unfold clockGateFactor
        simp only [e.share x y, e.level x y h]
      have h2 : ∀ k, scalarSelected β μ k T = scalarSelected β μ k U := fun k =>
        maskedScalarTree_rearranged β hβ μ 0 k e 0
      simp only [scalarCovariance, h1, h2]
    · rfl
  · intro t
    have hg : Measurable (fun p : clocks t => clockGateFactor B (x,y,true) (CompactShape.realize t p)) := by
      have := measurable_clockGateProduct hB [(x,y,true)] t
      simpa only [clockGateProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one] using this
    have hs (k : X → Bool) := scalarSelected_measurable β μ k t
    simp only [gcov, labels_realize]
    refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    exact (hg.comp measurable_snd).mul
      ((hs _).sub ((hs _).mul (hs _)))
  · intro _
    refine ⟨C*2, by positivity, fun T _ => ?_⟩
    unfold gcov
    split_ifs
    · rw [norm_mul]
      have hf : ‖clockGateFactor B (x,y,true) T‖ ≤ C := by
        unfold clockGateFactor
        simp only [ite_true]
        split_ifs
        · simpa using hC0
        · exact hC _
      have hc : ‖scalarCovariance β μ kA kB T‖ ≤ 2 := by
        unfold scalarCovariance
        have h1 := scalarSelected_bound β μ (fun z => kA z || kB z) T
        have h2 := scalarSelected_bound β μ kA T
        have h3 := scalarSelected_bound β μ kB T
        calc _ ≤ ‖scalarSelected β μ (fun z => kA z || kB z) T‖ +
              ‖scalarSelected β μ kA T * scalarSelected β μ kB T‖ := norm_sub_le _ _
          _ ≤ 1 + 1*1 := by
              rw [norm_mul]
              gcongr
          _ = 2 := by norm_num
      exact mul_le_mul hf hc (norm_nonneg _) hC0
    · simpa using (by positivity : 0 ≤ C*2)

private theorem comb_trim (keep : X → Prop) (a b : X) (ha : keep a) (hb : keep b) (p : ClockLevel)
    (bs : Observations X) (hbs : ∀ z ∈ bs, ¬keep z.2.1 ∧ ¬keep z.2.2) :
    (combTree a b p bs).trimKeep keep = some (scalarPairTree a b p) := by
  induction bs with
  | nil =>
    rw [comb_empty]
    simp [scalarPairTree, CompactTree.trimKeep, CompactForest.trimKeep, CompactTree.twig, ha, hb]
  | cons z bs ih =>
    obtain ⟨r, c, e⟩ := z
    have h1 := hbs (r, c, e) List.mem_cons_self
    rw [comb_cons]
    have ih' := ih (fun z hz => hbs z (List.mem_cons_of_mem _ hz))
    simp only at h1
    simp [CompactTree.trimKeep, CompactForest.trimKeep, CompactTree.twig, h1.1, h1.2, ih']

end Generic

section Main

open SKSharp.MovingPlacement

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ}

private theorem project_eq (d : MovingProbe f h) (y : Level) :
    project d y = ∑ z ∈ Finset.univ.image d.v, if y = z then d.pair z else 0 := by
  rw [Finset.sum_ite_eq]
  unfold project
  congr 1
  simp

private theorem project_meas (d : MovingProbe f h) : Measurable (project d) := by
  rw [show project d = fun y => ∑ z ∈ Finset.univ.image d.v, if y = z then d.pair z else 0 from
    funext (project_eq d)]
  refine Finset.measurable_sum _ (fun z _ => ?_)
  exact Measurable.ite (measurableSet_singleton z) measurable_const measurable_const

private theorem project_bound (d : MovingProbe f h) (y : Level) :
    |project d y| ≤ ∑ z ∈ Finset.univ.image d.v, |d.pair z| := by
  unfold project
  split_ifs with hy
  · obtain ⟨i, rfl⟩ := hy
    exact Finset.single_le_sum (f := fun z => |d.pair z|) (fun _ _ => abs_nonneg _)
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · simpa using Finset.sum_nonneg (fun z (_ : z ∈ Finset.univ.image d.v) => abs_nonneg (d.pair z))

private theorem retained_zero (d : MovingProbe f h) (hstrict : d.strict) (q : Level)
    (hq : q ∈ Ioo d.t (1:Level)) : retained d q = 0 := by
  have mass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  have hc := f.hc
  have hmono : StrictMono (varianceMap x.D) := hc.2.2.2.2.1
  have hvm0 : varianceMap x.D 0 = 0 := hc.2.2.2.2.2.1
  have hvm1 : varianceMap x.D 1 = 1 := hc.2.2.2.2.2.2.1
  have hβ : siteScalarBeta x.D ≠ 0 := (Real.sqrt_pos.mpr hc.2.2.1).ne'
  have hs : x.D.s ∈ Icc (0:ℝ) 1 := ⟨x.D.floorRange.1.le, x.D.floorRange.2.trans (by norm_num)⟩
  have hμ : imageProfile x.D ∈ scalarFloor x.D.s := mass.2.1
  let ν := parisiFreeMeasure (imageProfile x.D) x.D.s
  have : IsFiniteMeasure ν := parisiFreeMeasure_finite (imageProfile x.D) x.D.s
  have hν : ∀ p, ν {p} = 0 := fun p => by
    change parisiFreeMeasure (imageProfile x.D) x.D.s {p} = 0
    rw [← mass.2.2.1]
    exact mass.2.2.2.2.2.1 p
  have hFree : x.D.s + ν.real univ = 1 := by
    rw [measureReal_def, show ν univ = ENNReal.ofReal (1 - x.D.s) from
      parisiFreeMeasure_univ (imageProfile x.D) x.D.s, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
    ring

  have hchart := d.chart
  simp only [jointDomain, mem_ofPred_eq] at hchart
  have hvt : ∀ i, d.v i ≤ d.t := fun i =>
    (List.pairwise_append.mp hchart.1).2.2 (d.v i) (List.mem_ofFn.mpr ⟨i, rfl⟩) d.t
      (List.mem_singleton_self _)
  have hv01 : ∀ i, d.v i ∈ Ioo (0:Level) 1 := fun i =>
    (hchart.2 (d.v i) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))).1
  have ht01 : d.t ∈ Ioo (0:Level) 1 :=
    (hchart.2 d.t (List.mem_append_right _ (List.mem_singleton_self _))).1
  have hstr : ∀ i j, i < j → d.v i < d.v j := List.pairwise_ofFn.mp hstrict

  let a : N h := .inl (none,false)
  let b : N h := .inl (none,true)
  let u : Fin h → Level := fun i => varianceMap x.D (d.v i)
  let p := varianceMap x.D q
  let T : Tree h := combTree a b p (jointPast u)
  let U0 : Tree h := scalarPairTree a b p
  have hp1 : p < 1 := hvm1 ▸ hmono hq.2
  have hup : ∀ i, u i < p := fun i => hmono ((hvt i).trans_lt hq.1)
  have hu1 : ∀ i, u i < 1 := fun i => (hup i).trans hp1
  have hstrictT : StrictAt 0 T := by
    rw [comb_order]
    have hmap : (jointPast u).map Prod.fst = List.ofFn u := by
      simp [jointPast, List.map_ofFn, Function.comp_def]
    rw [hmap]
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, ?_, ?_⟩⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
        exact hvm0 ▸ hmono (hv01 i).1
      · rw [List.mem_singleton.mp hz]
        exact hvm0 ▸ hmono (ht01.1.trans hq.1)
    · exact List.pairwise_ofFn.mpr (fun i j hij => hmono (hstr i j hij))
    · exact List.pairwise_singleton _ _
    · intro z hz w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
      rw [List.mem_singleton.mp hw]
      exact hup i
  have hTo : T.orderedForks := hstrictT.2
  have hTb : Sites.Before 0 T := hstrictT.1
  let keep : N h → Prop := fun z => ¬ old z
  have hka : keep a := by simp [keep, a, old]
  have hkb : keep b := by simp [keep, b, old]
  have hTrim : T.trimKeep keep = some U0 := by
    refine comb_trim keep a b hka hkb p (jointPast u) (fun z hz => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp [keep, old]
  have hTf := CompactTree.trimKeep_facts keep 0 T hTo U0 hTrim
  have hU0l : U0.labels = a ::ₘ b ::ₘ 0 := by
    simp [U0, scalarPairTree, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
  have hU0o : U0.orderedForks := hTf.ordered

  unfold retained
  change T.run (nativeScalarWeights (imageProfile x.D) x.D.s) 0 (MarkedNames.marks 0)
    (fun U => project d ((trialClockEquiv x.D f.hc).symm (level U)) *
      scalarCovariance (siteScalarBeta x.D) (imageProfile x.D) (A d)
        (keepPair (mark 0 false) (mark 0 true)) U) = 0
  rw [T.run_nativeScalar_eq_ofFree (imageProfile x.D) x.D.s hs hμ 0 _ hTo hTb]
  let w := CompactWeights.ofFree x.D.s ν
  let φ := trialClockEquiv x.D f.hc
  let B : ClockLevel → ℝ := fun r => project d (φ.symm r)
  have hBm : Measurable B := (project_meas d).comp φ.symm.continuous.measurable
  let C := ∑ z ∈ Finset.univ.image d.v, |d.pair z|
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun z _ => abs_nonneg (d.pair z))
  have hC : ∀ r, |B r| ≤ C := fun r => project_bound d _
  let m0 : N h := mark 0 false
  let m1 : N h := mark 0 true
  let kB : N h → Bool := keepPair m0 m1
  let F := gcov (siteScalarBeta x.D) (imageProfile x.D) (A d) kB B (m0, m1, true)
  have hready : Deletion.Ready F :=
    gcov_ready _ hβ _ _ _ B hBm C hC0 hC m0 m1
  have hk : ∀ z ∈ MarkedNames.marks (O := JointName h) 0, keep z := by
    intro z hz
    simp only [MarkedNames.marks, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp [keep, old, mark]
  have hφ1 : φ.symm 1 = 1 := by
    rw [φ.symm_apply_eq]
    change (1 : Level) = trialClockEquiv x.D f.hc 1
    rw [trialClockEquiv_eq]
    exact hvm1.symm
  have hB1 : B 1 = 0 := by
    change project d (φ.symm 1) = 0
    rw [hφ1]
    unfold project
    split_ifs with hmem
    swap
    · rfl
    exfalso
    obtain ⟨i, hi⟩ := hmem
    exact (ne_of_lt (hv01 i).2) hi

  have hstep1 : T.run w 0 (MarkedNames.marks 0)
      (fun U => project d (φ.symm (level U)) *
        scalarCovariance (siteScalarBeta x.D) (imageProfile x.D) (A d) kB U) =
      T.run w 0 (MarkedNames.marks 0) (fun V => F ((V.trimKeep keep).getD U0)) := by
    apply Sites.run_congr (keep := fun _ => False) w (fun _ _ => id) 0 T hTo
    intro V hv _ hl
    have hmV : m0 ∈ V.labels := by
      rw [hl]; simp [MarkedNames.marks, m0]
    obtain ⟨W, hW⟩ := Sites.keep_member keep m0 (by simp [keep, old, m0, mark]) V hmV
    have hWf := CompactTree.trimKeep_facts keep 0 V hv W hW
    have hWl : W.labels = ↑(MarkedNames.marks (O := JointName h) 0) + U0.labels := by
      rw [hWf.labels, hl, Multiset.filter_add, hTf.labels]
      congr 1
      convert (Multiset.filter_eq_self (p := keep)
        (s := ↑(MarkedNames.marks (O := JointName h) 0))).mpr
        (fun z hz => hk z (by simpa using hz))
    have hWn : W.labels.Nodup := by
      rw [hWl, hU0l]
      have e : (↑(MarkedNames.marks (O := JointName h) 0) + (a ::ₘ b ::ₘ 0) : Multiset (N h)) =
          ↑[m0, m1, a, b] := rfl
      rw [e, Multiset.coe_nodup]
      simp [m0, m1, a, b, mark]
    have hcount : ∀ z, keep z → z ∈ W.labels → V.labels.count z = 1 := by
      intro z hz hzW
      have e1 := Multiset.count_eq_one_of_mem hWn hzW
      rw [hWf.labels] at e1
      rw [← e1]
      convert (Multiset.count_filter_of_pos hz).symm
    have hm0W : m0 ∈ W.labels := by rw [hWl]; simp [MarkedNames.marks, m0]
    have hm1W : m1 ∈ W.labels := by rw [hWl]; simp [MarkedNames.marks, m1]
    have hkm0 : keep m0 := by simp [keep, old, m0, mark]
    have hkm1 : keep m1 := by simp [keep, old, m1, mark]
    have hgeo := CompactTree.trim_pair_geometry keep V W hv hkm0 hkm1
      (by convert hcount m0 hkm0 hm0W) (by convert hcount m1 hkm1 hm1W) hW
    have hord : Deletion.Ordered 0 V := Deletion.from_strict hv
    have hsel : ∀ k : N h → Bool, (∀ z, k z = true → keep z) →
        scalarSelected (siteScalarBeta x.D) (imageProfile x.D) k V =
          scalarSelected (siteScalarBeta x.D) (imageProfile x.D) k W := fun k hk' =>
      maskedScalarTree_trim_larger _ hβ _ k keep hk' 0 V W hord hW 0
    have hkA : ∀ z, A d z = true → keep z := by
      intro z hz
      have hz' := (keepPair_iff _ _ z).mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact hka
      · exact hkb
    have hkB : ∀ z, kB z = true → keep z := by
      intro z hz
      have hz' := (keepPair_iff _ _ z).mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl
      · exact hkm0
      · exact hkm1
    have hkAB : ∀ z, (A d z || kB z) = true → keep z := by
      intro z hz
      rcases Bool.or_eq_true_iff.mp hz with hz | hz
      · exact hkA z hz
      · exact hkB z hz
    have hcov : scalarCovariance (siteScalarBeta x.D) (imageProfile x.D) (A d) kB V =
        scalarCovariance (siteScalarBeta x.D) (imageProfile x.D) (A d) kB W := by
      unfold scalarCovariance
      rw [hsel _ hkAB, hsel _ hkA, hsel _ hkB]
    have hgate : project d (φ.symm (level V)) = clockGateFactor B (m0, m1, true) W := by
      unfold clockGateFactor
      simp only [ite_true]
      split_ifs with hsh
      · have h1 : W.sharedLevel m0 m1 = 1 := CompactTree.sharedLevel_eq_one_of_share m0 m1 W hWn hsh
        change B (V.sharedLevel m0 m1) = 0
        rw [hgeo.2, h1, hB1]
      · change B (V.sharedLevel m0 m1) = B (W.sharedLevel m0 m1)
        rw [hgeo.2]
    simp only [hW, Option.getD_some, F, gcov, hWn, ite_true]
    rw [hgate, hcov]
  rw [show (keepPair (mark 0 false) (mark 0 true) : N h → Bool) = kB from rfl]
  change T.run w 0 (MarkedNames.marks 0) _ = 0
  rw [hstep1, Deletion.run_trimKeep hFree hν (Deletion.from_strict hTo) hTrim hk hready U0]

  let J : Set ClockLevel := range u
  have hJ : w.free J = 0 := by
    change ν (range u) = 0
    rw [← Set.iUnion_singleton_eq_range]
    exact measure_iUnion_null (fun i => hν _)
  have hU0w : ∀ r, r ∉ U0.windowForks J := by
    intro r hr
    obtain ⟨⟨i, rfl⟩, hr2⟩ := (CompactTree.mem_windowForks J r U0).mp hr
    have : u i = p := by
      simpa [U0, scalarPairTree, CompactTree.forkNodes, CompactTree.forestForkNodes,
        CompactTree.twig] using hr2
    exact (ne_of_lt (hup i)) this
  have hZero : U0.run w 0 (MarkedNames.marks 0) F = U0.run w 0 (MarkedNames.marks 0) (fun _ => 0) := by
    apply CompactTree.run_congr_support w J hJ 0 _ U0 hU0o
    intro V hV
    unfold F gcov
    split_ifs with hn
    · unfold clockGateFactor
      simp only [ite_true]
      split_ifs with hsh
      · simp
      · have hB0 : B (V.sharedLevel m0 m1) = 0 := by
          change project d (φ.symm (V.sharedLevel m0 m1)) = 0
          unfold project
          split_ifs with hmem
          swap
          · rfl
          exfalso
          obtain ⟨i, hi⟩ := hmem
          have hlev : V.sharedLevel m0 m1 = u i := by
            have h1 : φ (d.v i) = u i := by
              change trialClockEquiv x.D f.hc (d.v i) = varianceMap x.D (d.v i)
              rw [trialClockEquiv_eq]
            rw [← h1, hi, Homeomorph.apply_symm_apply]
          have hnot : u i ∉ V.forkNodes := by
            intro hm
            have hw : u i ∈ V.windowForks J :=
              (CompactTree.mem_windowForks J (u i) V).mpr ⟨⟨i, rfl⟩, hm⟩
            rw [hV.2.1] at hw
            exact hU0w _ hw
          exact CompactTree.sharedLevel_ne_noClock (u i) (hu1 i) m0 m1 V hnot hlev
        rw [hB0, zero_mul]
    · rfl
  rw [hZero]
  simpa only [zero_mul] using Sites.run_mul w 0 (MarkedNames.marks 0) U0 0 (fun _ => 1)

end Main

public theorem MovingDelete : SKSharp.MovingPlacement.MovingDeleteStatement := by
  intro s
  refine Filter.Eventually.of_forall (fun k => ?_)
  refine Filter.Eventually.of_forall (fun n => ?_)
  intro x f h d hstrict q hq
  exact retained_zero d hstrict q hq

end SKSharp.Short.Proofs
