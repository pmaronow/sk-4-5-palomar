module
public import SX.Short.Statements.Local

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical ENNReal Topology
open SKSharp.UpperFlank SKSharp.BudgetScale SKSharp.Heat SKSharp.Heat.Sites
  SKSharp.Heat.MarkedNames SKSharp.Cavity SKSharp.History

private theorem shortSite_mass_le_one {s : SKSharp.ShortScope} {n : ℕ}
    {x : SKSharp.ShortCase s n} {Z : Type} [MeasurableSpace Z]
    (u : SKSharp.ShortRun x Z) (hu : u.Valid) : u.χ.real univ ≤ 1 := by
  have := hu.finite
  have := hu.listFinite
  have := freeMeasure_finite_reserve x.D
  obtain ⟨cb, hcb⟩ := hu.caps
  have hfree : x.η₀ ≤ freeMeasure x.D :=
    x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have hζfree : u.ζ ≤ freeMeasure x.D := hcb.sub.trans hfree
  have hMle : u.ζ.real univ ≤ 1 := by
    have h1 : u.ζ.real univ ≤ (freeMeasure x.D).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.le_iff'.mp hζfree) univ)
    linarith [freeMeasure_real_univ_reserve x.D, x.D.floorRange.1]
  have hx : Measurable u.o := hu.growth.rankMeas
  have hmap := (Measure.le_iff'.mp hu.scheduled) univ
  rw [Measure.map_apply hx MeasurableSet.univ, preimage_univ] at hmap
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hA : 0 < x.A := by linarith [x.one]
  have hsub : scheduledRanks u.ζ x.r x.A x.d u.j ⊆ Ioo (0:ℝ) (u.ζ.real univ) := by
    intro y hy
    have hy0 := (goodRanks_shift hy).1 0
      ⟨le_rfl, by linarith [upperRankShift_pos hr hA x.d]⟩
    simpa using hy0
  have hvol : scheduledRankLaw u.ζ x.r x.A x.d u.j univ ≤ ENNReal.ofReal 1 := by
    rw [scheduledRankLaw, Measure.restrict_apply_univ]
    calc volume (scheduledRanks u.ζ x.r x.A x.d u.j)
        ≤ volume (Ioo (0:ℝ) (u.ζ.real univ)) := measure_mono hsub
      _ = ENNReal.ofReal (u.ζ.real univ) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hMle
  have hfin : u.χ univ ≤ ENNReal.ofReal 1 := hmap.trans hvol
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one hfin

private theorem shortSite_price_mono (d : ℕ) {j k : ℕ} (h : j ≤ k) :
    Sides.price d j ≤ Sides.price d k := by
  unfold Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem shortSite_strict_sub_weak (D : Trial) (j : ℕ) :
    jointDomain D j (· < ·) ⊆ jointDomain D j (· ≤ ·) := by
  intro t ht
  simp only [jointDomain, Set.mem_ofPred_eq] at ht ⊢
  exact ⟨List.Pairwise.imp (fun {_ _} h => h.le) ht.1, ht.2⟩

private theorem shortSite_slice_cont {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {V : Set X} {F : X × Y → Z}
    (hF : ContinuousOn F (V ×ˢ univ)) (y : Y) :
    ContinuousOn (fun x => F (x,y)) V := by
  exact hF.comp (continuousOn_id.prodMk continuousOn_const)
    (fun _ hx => ⟨hx, mem_univ y⟩)

private theorem shortSite_eq_at_closure {X : Type} [TopologicalSpace X]
    {U V : Set X} (hUV : U ⊆ V) {x : X} (hx : x ∈ V) (hcl : x ∈ closure U)
    {f g : X → ℝ} (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (heq : ∀ y ∈ U, f y = g y) : f x = g x := by
  have hne : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hf' : Tendsto f (𝓝[U] x) (𝓝 (f x)) := (hf x hx).mono hUV
  have hg' : Tendsto g (𝓝[U] x) (𝓝 (g x)) := (hg x hx).mono hUV
  have heq' : f =ᶠ[𝓝[U] x] g := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact heq y hy
  exact tendsto_nhds_unique hf' (hg'.congr' heq'.symm)

private theorem shortSite_measurable_snoc_apply {j : ℕ} (i : Fin (j+1)) :
    Measurable (fun x : JointTimes j => (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i) := by
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact measurable_snd
  | cast k =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply k).comp measurable_fst

private theorem shortSite_ofFn_snoc_eq {j : ℕ} (x : JointTimes j) :
    List.ofFn (Fin.snoc x.1 x.2 : Fin (j+1) → Level) = List.ofFn x.1 ++ [x.2] := by
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private theorem shortSite_joint_le_iff {j : ℕ} (T : Set Level) (x : JointTimes j) :
    ((List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ T) ↔
    ((∀ i k : Fin (j+1), i < k →
        (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ≤
          (Fin.snoc x.1 x.2 : Fin (j+1) → Level) k) ∧
      ∀ i : Fin (j+1), (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ∈ T) := by
  rw [← shortSite_ofFn_snoc_eq, List.pairwise_ofFn, List.forall_mem_ofFn_iff]

private theorem shortSite_measurableSet_jointDomain (D : Trial) (j : ℕ) :
    MeasurableSet (jointDomain D j (· ≤ ·)) := by
  have hT : MeasurableSet (Ioo (0:Level) 1 ∩ freeSupport D) :=
    isOpen_Ioo.measurableSet.inter (Measure.isClosed_support (μ := freeMeasure D)).measurableSet
  have hset : jointDomain D j (· ≤ ·) = {x : JointTimes j |
      (∀ i k : Fin (j+1), i < k →
        (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ≤
          (Fin.snoc x.1 x.2 : Fin (j+1) → Level) k) ∧
      ∀ i : Fin (j+1), (Fin.snoc x.1 x.2 : Fin (j+1) → Level) i ∈
        Ioo (0:Level) 1 ∩ freeSupport D} := by
    ext x
    exact shortSite_joint_le_iff _ x
  rw [hset, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun hik => ?_
    exact measurableSet_le (shortSite_measurable_snoc_apply i)
      (shortSite_measurable_snoc_apply k)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => shortSite_measurable_snoc_apply i hT

private theorem shortSite_aesm_continuousOn_comp {T α : Type}
    [MeasurableSpace T] [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α]
    {μ : Measure T} {f : T → α} {S : Set α} {g : α → ℝ}
    (hf : AEMeasurable f μ) (hS : MeasurableSet S) (hmem : ∀ᵐ z ∂μ, f z ∈ S)
    (hg : ContinuousOn g S) : AEStronglyMeasurable (g ∘ f) μ := by
  have hmap : ∀ᵐ y ∂μ.map f, y ∈ S := by
    refine (ae_map_iff (p := fun y => y ∈ S) hf hS).2 ?_
    exact hmem
  have hg' := hg.aestronglyMeasurable (μ := μ.map f) hS
  rw [Measure.restrict_eq_self_of_ae_mem hmap] at hg'
  exact hg'.comp_aemeasurable hf

public theorem ShortSite : SKSharp.ShortSiteStatement := by
  classical
  intro hI Z _ s a
  obtain ⟨k₀, hFamily⟩ := hI.growth hI.exp hI.err Z s.beta s.K s.B 0 0
    s.top s.C s.Cw s.Q s.Cv s.interior s.c s.cw s.q s.cv
  unfold ShortBandFamily at hFamily
  refine (Filter.eventually_ge_atTop k₀).mono fun k hk => ?_
  filter_upwards [hFamily] with n hn
  intro x hkA u hu f w hw hLocal b
  let _ : IsFiniteMeasure u.ζ := hu.finite
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  obtain ⟨cb, hcb⟩ := hu.caps
  have hcap : x.D.ρ / hardStart x.D.N ≤ radius x.D.N ^ (-(7/20:ℝ)) := by
    show x.O.ρ / hardStart x.O.N ≤ radius x.O.N ^ (-(7/20:ℝ))
    conv_rhs => rw [x.time.1]
    exact x.cap
  have hout := hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty
    x.controls x.delta x.geometry.1 hcap x.poly x.i x.high x.band x.near x.U x.coarse x.geometry
  have hRun := hout u.ζ hcb.sub u.χ u.o u.q hu.growth
  have hwGrowth : w.length ≤ shortResponseDepth x.D.N + 1 := by
    simpa [ShortCase.d] using Nat.le_succ_of_le hw
  have hHistory := (hRun w.length hwGrowth).2
  obtain ⟨hMarks, hStage, hLaw, hCenterMeas, -, -⟩ := hLocal
  have hseed : u.seed = 1 ∨ (u.seed = 2 ∧ u.clip = true) := by
    by_cases hm : u.mixed
    · exact Or.inr ⟨by simp [ShortRun.seed, hm], by simp [hu.shape.1 hm]⟩
    · exact Or.inl (by simp [ShortRun.seed, hm])
  have hfirst : ∀ i : Fin (u.len w), i.val = 0 → u.offsets w i = none := by
    intro i hi
    have hil : i.val < u.seed := by
      rcases hseed with hs | ⟨hs, _⟩ <;> rw [hs] at * <;> omega
    unfold ShortRun.offsets
    simp only [hil, ↓reduceIte]
    simp [hi]
  have hmixed : ∀ i : Fin (u.len w), u.seed = 2 → i.val = 1 →
      u.offsets w i = none ∨ u.offsets w i = some 0 := by
    intro i hs hi
    have hil : i.val < u.seed := by omega
    unfold ShortRun.offsets
    simp only [hil, ↓reduceIte]
    by_cases hl : u.later <;> simp [hi, hl]
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hA : 0 < x.A := by linarith [x.one]
  have hScheduled : ∀ᵐ z ∂u.χ,
      u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j := by
    have hS := scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j
    have hsch : u.χ.map u.o ≤ volume.restrict (scheduledRanks u.ζ x.r x.A x.d u.j) :=
      hu.scheduled
    exact ae_of_ae_map hu.growth.rankMeas.aemeasurable
      ((ae_restrict_mem hS).filter_mono (ae_mono hsch))
  have hWindow : ∀ᵐ z ∂u.χ, ∀ v ∈ Icc (0:ℝ) (2*upperRankShift x.r x.A x.d),
      u.o z + v ∈ Ioo (0:ℝ) (u.ζ.real univ) :=
    hScheduled.mono fun z hz v hv => (goodRanks_shift hz).1 v hv
  have hCurrentActive (b : Bool) :
      rankHistoryActive u.ζ u.o u.χ (some (upperChoiceShift x.r x.A w.length b)) := by
    unfold rankHistoryActive
    have hsh := upperChoiceShift_mem hr hA hw b
    exact hWindow.mono fun z hz => hz _ hsh
  have hUpperDomain (b : Bool) : ∀ᵐ z ∂u.χ,
      u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·) := by
    filter_upwards [hStage.2.2] with z hz
    obtain ⟨_, _, _, _, _, _, _, hdom⟩ := hz
    exact hdom b
  have hCurrentEq (b : Bool) (z : Z) :
      rankHistoryMark u.ζ u.o u.q (some (upperChoiceShift x.r x.A w.length b)) z =
        u.p w.length b z := rfl
  have hUpperEq (b : Bool) (z : Z) :
      ((fun i => rankHistoryMark u.ζ u.o u.q (u.offsets w i) z),
        rankHistoryMark u.ζ u.o u.q (some (upperChoiceShift x.r x.A w.length b)) z) =
          u.upper w b z := by
    apply Prod.ext
    · rfl
    · exact hCurrentEq b z
  have hGrowthDomain (b : Bool) : ∀ᵐ z ∂u.χ,
      ((fun i => rankHistoryMark u.ζ u.o u.q (u.offsets w i) z),
        rankHistoryMark u.ζ u.o u.q (some (upperChoiceShift x.r x.A w.length b)) z) ∈
          jointDomain x.D (u.len w) (· ≤ ·) := by
    filter_upwards [hUpperDomain b] with z hz
    rw [hUpperEq b z]
    exact hz
  have hCut (b : Bool) : ∀ᵐ z ∂u.χ,
      ShortGrowthCutAt x.D f.hm f.size f.ht f.hc (u.upper w b z)
        (shortGrowthViews x.D f.ht.1 (u.upper w b z) f.m u.seed u.clip true
          x.H x.W ((ell x.D.N)^32)).1
        (shortGrowthViews x.D f.ht.1 (u.upper w b z) f.m u.seed u.clip true
          x.H x.W ((ell x.D.N)^32)).2.1 (Sides.price w.length k₀) := by
    have hkey := hHistory u.seed u.clip true hseed (u.offsets w)
      (some (upperChoiceShift x.r x.A w.length b)) hMarks.1 (hCurrentActive b)
      hfirst hmixed (hGrowthDomain b) f.m f.hm f.size f.ht f.hc
    filter_upwards [hkey.1] with z hz
    rw [← hUpperEq b z]
    exact hz
  have hjpos : 0 < u.len w := by
    simp [ShortRun.len, ShortRun.seed]
    split <;> omega
  obtain ⟨q, hq⟩ : ∃ q, u.len w = q + 1 :=
    ⟨u.len w - 1, by omega⟩
  have hMass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  obtain ⟨hDense, hExpectCont, R, hRcont, hRstrict⟩ :=
    hI.exp.2.2.2.2 x.D f.m f.hm f.size f.ht f.hc hMass (u.len w) 4 shortTiePool
      (by norm_num) (by norm_num [shortTiePool])
  have hGen : ∀ L, 0 < L →
      (jointDomain x.D L (· ≤ ·) ⊆ closure (jointDomain x.D L (· < ·))) ∧
      ContinuousOn (f.T.terms L)
        ((jointDomain x.D L (· ≤ ·)) ×ˢ (univ : Set (JointTest L x.D.N))) ∧
      (∀ y ∈ jointDomain x.D L (· < ·), ∀ G,
        f.T.terms L (y,G) = jointTerms x.D f.ht.1 (CompactRow.ofTrial x.D f.hm f.ht f.hc)
          shortTiePool 4 y G) := by
    intro L hL
    obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
    obtain ⟨hReadyDense₀, hTermsCont₀, -, -, -, hReadyStrict₀, -, -, -⟩ := f.ready q
    exact ⟨hReadyDense₀, hTermsCont₀, fun y hy G => (hReadyStrict₀ y hy G).1⟩
  obtain ⟨hReadyDense, hTermsCont, hReadyStrict⟩ := hGen (u.len w) hjpos
  let hV := jointDomain x.D (u.len w) (· ≤ ·)
  let hU := jointDomain x.D (u.len w) (· < ·)
  have hTermsEq (y : JointTimes (u.len w))
      (hy : y ∈ jointDomain x.D (u.len w) (· ≤ ·))
      (G : JointTest (u.len w) x.D.N)
      (i : Fin 8) : f.T.terms (u.len w) (y,G) i = R (y,G) i := by
    have hTc := shortSite_slice_cont hTermsCont G
    have hRc := shortSite_slice_cont hRcont G
    apply shortSite_eq_at_closure (shortSite_strict_sub_weak x.D (u.len w)) hy (hReadyDense hy)
      (continuousOn_pi.mp hTc i) (continuousOn_pi.mp hRc i)
    intro y hyU
    rw [hReadyStrict y hyU G, hRstrict y hyU G]
  have hShape : MeasurableSet
      (hV ×ˢ (univ : Set (JointTest (u.len w) x.D.N))) :=
    (shortSite_measurableSet_jointDomain x.D (u.len w)).prod MeasurableSet.univ
  have hYmeas : Measurable (u.upper w b) := by
    refine (measurable_pi_iff.mpr fun i => hMarks.2.2.1 i).prodMk ?_
    exact (hStage.1 b).1
  have hGae : AEMeasurable (u.centered f w) u.χ := by
    apply aemeasurable_pi_iff.mpr
    intro y
    exact (hCenterMeas y).aemeasurable
  have hParam : AEMeasurable
      (fun z => (u.upper w b z, u.centered f w z)) u.χ :=
    hYmeas.aemeasurable.prodMk hGae
  have hParamDomain : ∀ᵐ z ∂u.χ,
      (u.upper w b z, u.centered f w z) ∈
        (hV ×ˢ (univ : Set (JointTest (u.len w) x.D.N))) := by
    filter_upwards [hUpperDomain b] with z hz
    exact ⟨hz, mem_univ _⟩
  have hDiscCont : ContinuousOn
      (fun p : JointTimes (u.len w) × JointTest (u.len w) x.D.N =>
        jointExpect x.D f.ht.1 (jointTree p.1) (timesOverlap p.2 (none,false) (none,true)) -
          ∑ i, R p i) (hV ×ˢ univ) := by
    have hOverlap : Continuous (fun G : JointTest (u.len w) x.D.N =>
        timesOverlap G (none,false) (none,true)) := by fun_prop
    have hMap : Continuous (fun p : JointTimes (u.len w) × JointTest (u.len w) x.D.N =>
        (p.1, timesOverlap p.2 (none,false) (none,true))) :=
      continuous_fst.prodMk (hOverlap.comp continuous_snd)
    have hX : ContinuousOn (fun p : JointTimes (u.len w) × JointTest (u.len w) x.D.N =>
        jointExpect x.D f.ht.1 (jointTree p.1) (timesOverlap p.2 (none,false) (none,true)))
        (hV ×ˢ univ) :=
      hExpectCont.comp hMap.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact hX.fun_sub
      (continuousOn_finsetSum Finset.univ fun i _ => continuousOn_pi.mp hRcont i)
  have hDiscAESM : AEStronglyMeasurable
      (fun z => jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
        (timesOverlap (u.centered f w z) (none,false) (none,true)) -
          ∑ i, R (u.upper w b z, u.centered f w z) i) u.χ := by
    exact shortSite_aesm_continuousOn_comp hParam hShape hParamDomain hDiscCont
  have hRestEq : u.rest f w b =ᵐ[u.χ]
      (fun z => jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
        (timesOverlap (u.centered f w z) (none,false) (none,true)) -
          ∑ i, R (u.upper w b z, u.centered f w z) i) := by
    filter_upwards [hUpperDomain b] with z hz
    have hsum : (∑ i : Fin 8, f.T.terms (u.len w)
        (u.upper w b z, u.centered f w z) i) =
          ∑ i : Fin 8, R (u.upper w b z, u.centered f w z) i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hTermsEq _ hz _ i
    unfold ShortRun.rest ShortRun.moment ShortRun.entry
    change jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
        (timesOverlap (u.centered f w z) (none,false) (none,true)) -
          ∑ i : Fin 8, f.T.terms (u.len w) (u.upper w b z, u.centered f w z) i = _
    rw [hsum]
  have hRestAESM : AEStronglyMeasurable (u.rest f w b) u.χ :=
    hDiscAESM.congr hRestEq.symm
  have hFactor0 : 0 ≤ x.r ^ 4 + x.r ^ (1/50:ℝ) / x.M := by
    have hr0 : 0 ≤ x.r := hr.le
    have hMpos : 0 < x.M := Energy.clockMass_pos x.D f.ht.1
    positivity
  have hprice : Sides.price w.length k₀ ≤ Sides.price w.length k :=
    shortSite_price_mono w.length hk
  have hBound : ∀ᵐ z ∂u.χ,
      |u.rest f w b z| ≤ Sides.price w.length k *
        (x.r ^ 4 + x.r ^ (1/50:ℝ) / x.M) := by
    filter_upwards [hCut b, hLaw, hUpperDomain b] with z hc hL hz
    have hcenter : u.centered f w z =
        (shortGrowthViews x.D f.ht.1 (u.upper w b z) f.m u.seed u.clip true
          x.H x.W ((ell x.D.N)^32)).1 := (hL.2 b).2.2
    unfold ShortGrowthCutAt at hc
    dsimp only at hc
    obtain ⟨_, _, _, _, _, hlast⟩ := hc
    have hdiscr := hlast R hRcont hRstrict
    have hEq := hTermsEq (u.upper w b z) hz (u.centered f w z)
    have hsum : (∑ i : Fin 8, f.T.terms (u.len w)
        (u.upper w b z, u.centered f w z) i) =
          ∑ i : Fin 8, R (u.upper w b z, u.centered f w z) i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hEq i
    have hrest : u.rest f w b z =
        jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
          (timesOverlap (u.centered f w z) (none,false) (none,true)) -
            ∑ i : Fin 8, R (u.upper w b z, u.centered f w z) i := by
      unfold ShortRun.rest ShortRun.moment ShortRun.entry
      change jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
          (timesOverlap (u.centered f w z) (none,false) (none,true)) -
          ∑ i : Fin 8, f.T.terms (u.len w) (u.upper w b z, u.centered f w z) i = _
      rw [hsum]
    rw [hrest]
    have hbound0 : |jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
        (timesOverlap (u.centered f w z) (none,false) (none,true)) -
          ∑ i, R (u.upper w b z, u.centered f w z) i| ≤
        Sides.price w.length k₀ * x.r ^ (1/50:ℝ) / x.M +
          Sides.price w.length k₀ * x.r ^ 4 := by
      simpa only [hcenter] using hdiscr
    have hfactor : Sides.price w.length k₀ * x.r ^ (1/50:ℝ) / x.M +
          Sides.price w.length k₀ * x.r ^ 4 =
        Sides.price w.length k₀ * (x.r ^ 4 + x.r ^ (1/50:ℝ) / x.M) := by ring
    rw [hfactor] at hbound0
    exact hbound0.trans (mul_le_mul_of_nonneg_right hprice hFactor0)
  have hInt : Integrable (u.rest f w b) u.χ :=
    Integrable.of_bound hRestAESM _ hBound
  refine ⟨hInt, ?_⟩
  unfold UpperFlank.listAbs
  calc
    (∫ z, |u.rest f w b z| ∂u.χ) ≤
        ∫ z, Sides.price w.length k *
          (x.r ^ 4 + x.r ^ (1/50:ℝ) / x.M) ∂u.χ :=
      integral_mono_ae hInt.abs (integrable_const _) hBound
    _ = u.χ.real univ * (Sides.price w.length k *
          (x.r ^ 4 + x.r ^ (1/50:ℝ) / x.M)) := by
      rw [integral_const, smul_eq_mul]
    _ ≤ Sides.price w.length k * (x.r ^ 4 + x.r ^ (1/50:ℝ) / x.M) := by
      have hC0 : 0 ≤ Sides.price w.length k *
          (x.r ^ 4 + x.r ^ (1/50:ℝ) / x.M) := by
        refine mul_nonneg ?_ hFactor0
        unfold Sides.price
        positivity
      exact mul_le_of_le_one_left hC0 (shortSite_mass_le_one u hu)

end SKSharp.Short.Proofs
