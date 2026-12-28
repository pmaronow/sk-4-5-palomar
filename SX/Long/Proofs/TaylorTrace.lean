module
public import SX.Long.Statements.TaylorBasic
import WeakClockMass
import ShortMixedScalarAtom

namespace SKSharp.Long.Proofs

open Filter MeasureTheory Set SKSharp SKSharp.Long SKSharp.Long.Taylor
open scoped Classical ENNReal Topology
open UpperFlank SKUpper Heat.Sites QuantitativeFollowup QuantitativePaper

set_option maxHeartbeats 1000000

private def traceDomain (d : Row) : Set LongList :=
  {z | At d z.1 ∧ At d z.2 ∧ z.2 ≤ z.1}

private def timesToLong (x : JointTimes 1) : LongList := (x.2, x.1 0)

private theorem timesToLong_cont : Continuous (timesToLong) := by
  apply continuous_snd.prodMk
  exact (continuous_apply 0).comp continuous_fst

private theorem args_cont (d : Row) (r : Regular d) :
    ContinuousOn (fun z : LongList => args d.D d.H z) (traceDomain d) := by
  unfold args
  have hq : ContinuousOn (fun z : LongList => z.2) (traceDomain d) :=
    continuous_snd.continuousOn
  have hmean : ContinuousOn (fun z : LongList => clipMeanAt d.D d.H z.2)
      (traceDomain d) :=
    r.mean.comp hq (by intro z hz; exact hz.2.1)
  have hES : Continuous (expectedSelfOverlap d.D) :=
    QuantitativeFollowup.continuous_vectorMeanOverlap d.D.profile.val d.D.β
      (oldTime d.D) d.D.s (oldTimeBound d.D)
  have hclip : Continuous (fun x : ℝ => SKUpper.clip d.H x) := by
    unfold SKUpper.clip
    fun_prop
  have hTest : ContinuousOn
      (fun z : LongList => fun w : JointName 1 → Configuration d.D.N =>
        centeredPairClipAt d.D d.H z.2 (w (some 0, false)) (w (some 0, true)))
      (traceDomain d) := by
    apply continuousOn_pi.2
    intro w
    have he : Continuous (fun z : LongList =>
        SKUpper.clip d.H
          (overlap d.D.N (w (some 0, false)) (w (some 0, true)) -
            expectedSelfOverlap d.D z.2)) := by
      exact hclip.comp (continuous_const.sub (hES.comp continuous_snd))
    exact he.continuousOn.sub hmean
  have hEarlier : ContinuousOn
      (fun z : LongList => fun _ : Fin 1 => z.2) (traceDomain d) := by
    apply continuousOn_pi.2
    intro i
    exact continuous_snd.continuousOn
  have hTime : ContinuousOn
      (fun z : LongList => ((fun _ : Fin 1 => z.2), z.1)) (traceDomain d) :=
    hEarlier.prodMk continuous_fst.continuousOn
  exact hTime.prodMk hTest

private theorem args_mem_weak_domain {d : Row} {z : LongList}
    (hz : traceDomain d z) : (args d.D d.H z).1 ∈ jointDomain d.D 1 (· ≤ ·) := by
  have hts : List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1] = [z.2, z.1] := by simp
  simp only [args, jointDomain, Set.mem_ofPred_eq]
  rw [hts]
  refine ⟨List.pairwise_pair.2 hz.2.2, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact hz.2.1
  · exact hz.1

private theorem joint_strict_to_domain {d : Row} {x : JointTimes 1}
    (hx : x ∈ jointDomain d.D 1 (· < ·)) : traceDomain d (timesToLong x) := by
  have hts : List.ofFn x.1 ++ [x.2] = [x.1 0, x.2] := by simp
  simp only [jointDomain, Set.mem_ofPred_eq] at hx
  rw [hts] at hx
  rcases hx with ⟨hpair, hmem⟩
  have hlo : x.1 0 ∈ Ioo (0 : Level) 1 ∩ freeSupport d.D := by
    apply hmem
    simp
  have hhi : x.2 ∈ Ioo (0 : Level) 1 ∩ freeSupport d.D := by
    apply hmem
    simp
  have hAtlo : At d (x.1 0) := by simpa [At] using hlo
  have hAthi : At d x.2 := by simpa [At] using hhi
  change At d x.2 ∧ At d (x.1 0) ∧ x.1 0 ≤ x.2
  exact ⟨hAthi, hAtlo, (List.pairwise_pair.mp hpair).le⟩

private theorem term_cont (d : Row) (r : Regular d) (i : Fin 8) :
    ContinuousOn (fun z : LongList => d.term i z) (traceDomain d) := by
  have ha := args_cont d r
  have hm : MapsTo (fun z : LongList => args d.D d.H z) (traceDomain d)
      (jointDomain d.D 1 (· ≤ ·) ×ˢ (Set.univ : Set (JointTest 1 d.D.N))) := by
    intro z hz
    exact ⟨args_mem_weak_domain hz, Set.mem_univ _⟩
  have hc := d.cont.comp ha hm
  change ContinuousOn
    ((fun F : Fin 8 → ℝ => F i) ∘ (fun z : LongList => d.T (args d.D d.H z)))
    (traceDomain d)
  exact (continuous_apply i).comp_continuousOn hc

private theorem expectation_cont (d : Row) (hExpand : ExpandStatement)
    (r : Regular d) :
    ContinuousOn
      (fun z : LongList => jointExpect d.D d.ht.1
        (jointTree (args d.D d.H z).1)
        (timesOverlap (args d.D d.H z).2 (none, false) (none, true)))
      (traceDomain d) := by
  rcases hExpand with ⟨_, _, _, _, hOrdered⟩
  have hOrd := hOrdered d.D d.m d.hm d.size d.ht d.hc d.geo.mass 1 3
    (Finset.range 4) (by norm_num) (by simp)
  have hExpect := hOrd.2.1
  have ha := args_cont d r
  have ht : ContinuousOn (fun z : LongList =>
      timesOverlap (args d.D d.H z).2 (none, false) (none, true)) (traceDomain d) := by
    unfold timesOverlap
    apply continuousOn_pi.2
    intro w
    have he : ContinuousOn (fun z : LongList => (args d.D d.H z).2 w)
        (traceDomain d) :=
      (continuous_apply w).comp_continuousOn ha.snd
    exact he.mul continuousOn_const
  have hin : ContinuousOn (fun z : LongList =>
      ((args d.D d.H z).1,
        timesOverlap (args d.D d.H z).2 (none, false) (none, true)))
      (traceDomain d) := ha.fst.prodMk ht
  have hm : MapsTo (fun z : LongList =>
      ((args d.D d.H z).1,
        timesOverlap (args d.D d.H z).2 (none, false) (none, true)))
      (traceDomain d) (jointDomain d.D 1 (· ≤ ·) ×ˢ Set.univ) := by
    intro z hz
    exact ⟨args_mem_weak_domain hz, Set.mem_univ _⟩
  exact hExpect.comp hin hm

private theorem sum_terms_cont (d : Row) (r : Regular d) :
    ContinuousOn (fun z : LongList => ∑ i : Fin 8, d.term i z) (traceDomain d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_finsetSum
  intro i hi
  exact (term_cont d r i).domRestrict

private theorem tailValue_cont (d : Row) (hExpand : ExpandStatement)
    (r : Regular d) : ContinuousOn (tailValue d) (traceDomain d) := by
  have hE := expectation_cont d hExpand r
  have hS := sum_terms_cont d r
  have hrem : ContinuousOn (d.rem) (traceDomain d) := by
    change ContinuousOn
      (fun z : LongList => jointExpect d.D d.ht.1
        (jointTree (args d.D d.H z).1)
        (timesOverlap (args d.D d.H z).2 (none, false) (none, true)) -
        ∑ i : Fin 8, d.term i z) (traceDomain d)
    exact hE.sub hS
  change ContinuousOn (fun z : LongList => d.term 6 z + d.term 7 z + d.rem z)
    (traceDomain d)
  exact ((term_cont d r 6).add (term_cont d r 7)).add hrem

private theorem cdf_cont_at (d : Row) (b : Base d) {p : Level} (hp : At d p) :
    ContinuousAt (fun q : Level => cdf d.D q) p := by
  have hs : d.D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨d.D.floorRange.1.le, d.D.floorRange.2.trans (by norm_num)⟩
  have hfree : QuantitativeFollowup.parisiFreeMeasure d.D.profile.val d.D.s {p} = 0 := by
    simpa [freeMeasure, Law] using b.noAtoms p
  have hNo := SKSharp.Scalar.parisiMeasure_noAtom_of_free_noAtom
    d.D.profile.val d.D.s hs d.D.profile.property p (by
      have hpos : 0 < (p : ℝ) := hp.1.1
      exact_mod_cast hpos) hfree
  have hReal := SKSharp.Scalar.parisiCDF_continuousAt_of_noAtom_at
    d.D.profile.val p hNo
  change ContinuousAt (Paper.parisiCDF d.D.profile.val ∘ (fun q : Level => (q : ℝ))) p
  exact hReal.comp continuous_subtype_val.continuousAt

private theorem cdf_cont_on (d : Row) (b : Base d) :
    ContinuousOn (fun p : Level => cdf d.D p) (Set.ofPred (At d)) := by
  intro p hp
  exact (cdf_cont_at d b hp).continuousWithinAt

private theorem gain_cont_on (d : Row) (b : Base d) :
    ContinuousOn (gain d) (Set.ofPred (At d)) := by
  have hvm : Continuous (fun p : Level => (varianceMap d.D p : ℝ)) :=
    continuous_subtype_val.comp (SKSharp.WeakClock.continuous d.hc)
  change ContinuousOn (fun p : Level => cdf d.D p + (varianceMap d.D p : ℝ))
    (Set.ofPred (At d))
  exact (cdf_cont_on d b).add hvm.continuousOn

private theorem doubleCost_cont (d : Row) (b : Base d) (r : Regular d) :
    ContinuousOn (doubleCost d) (traceDomain d) := by
  have hc : ContinuousOn (fun z : LongList => curv d z.1) (traceDomain d) :=
    r.curve.comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  have hv : ContinuousOn (fun z : LongList => variance d z.1) (traceDomain d) :=
    r.self.comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  have hg : ContinuousOn (fun z : LongList => gain d z.1) (traceDomain d) :=
    (gain_cont_on d b).comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  have ht : ContinuousOn (fun z : LongList => therm d z.1) (traceDomain d) :=
    r.thermal.comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  change ContinuousOn (fun z : LongList => d.H *
    (|curv d z.1| * variance d z.1 + gain d z.1 * therm d z.1)) (traceDomain d)
  exact continuousOn_const.mul ((hc.abs.mul hv).add (hg.mul ht))

private theorem tailCost_cont (d : Row) (r : Regular d) :
    ContinuousOn (tailCost d) (traceDomain d) := by
  have h3a : ContinuousOn (fun z : LongList => m d 3 z.1) (traceDomain d) :=
    (r.power 3).comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  have h3b : ContinuousOn (fun z : LongList => m d 3 z.2) (traceDomain d) :=
    (r.power 3).comp continuous_snd.continuousOn (by intro z hz; exact hz.2.1)
  have h4a : ContinuousOn (fun z : LongList => m d 4 z.1) (traceDomain d) :=
    (r.power 4).comp continuous_fst.continuousOn (by intro z hz; exact hz.1)
  have h4b : ContinuousOn (fun z : LongList => m d 4 z.2) (traceDomain d) :=
    (r.power 4).comp continuous_snd.continuousOn (by intro z hz; exact hz.2.1)
  have hmass3 : ContinuousOn (basicMass d 3) (traceDomain d) := by
    have heq : basicMass d 3 = fun z => (1 / d.M + m d 3 z.1) + m d 3 z.2 := by
      funext z
      rfl
    rw [heq]
    exact (continuousOn_const.add h3a).add h3b
  have hmass4 : ContinuousOn (basicMass d 4) (traceDomain d) := by
    have heq : basicMass d 4 = fun z => (1 / d.M + m d 4 z.1) + m d 4 z.2 := by
      funext z
      rfl
    rw [heq]
    exact (continuousOn_const.add h4a).add h4b
  have heq : tailCost d = fun z => d.H *
      (basicMass d 3 z + basicMass d 4 z) + 1 / (d.D.N : ℝ) := by
    funext z
    rfl
  rw [heq]
  exact (continuousOn_const.mul (hmass3.add hmass4)).add continuousOn_const

private theorem traceDomain_measurable (d : Row) : MeasurableSet (traceDomain d) := by
  have hAt : MeasurableSet {p : Level | At d p} := by
    change MeasurableSet (Ioo (0 : Level) 1 ∩ freeSupport d.D)
    exact measurableSet_Ioo.inter Measure.isClosed_support.measurableSet
  change MeasurableSet
    ({z : LongList | At d z.1} ∩ ({z | At d z.2} ∩ {z | z.2 ≤ z.1}))
  exact (hAt.preimage measurable_fst).inter
    ((hAt.preimage measurable_snd).inter (measurableSet_le measurable_snd measurable_fst))

private theorem traceDomain_ae (d : Row) (b : Base d) :
    ∀ᵐ z ∂d.π, z ∈ traceDomain d := by
  filter_upwards [b.pair] with z hz
  rcases hz.1 with ⟨hord, hnear1, hnear2⟩
  exact ⟨hnear1.1, hnear2.1, hord⟩

private theorem traceDiagDomain_measurable (d : Row) :
    MeasurableSet {z : LongList | diag z ∈ traceDomain d} := by
  exact (traceDomain_measurable d).preimage
    (continuous_snd.prodMk continuous_snd).measurable

private theorem traceDiagDomain_ae (d : Row) (b : Base d) :
    ∀ᵐ z ∂d.π, diag z ∈ traceDomain d := by
  filter_upwards [b.pair] with z hz
  rcases hz.2 with ⟨hord, hnear1, hnear2⟩
  exact ⟨hnear1.1, hnear2.1, hord⟩

private theorem trace_right_aes (d : Row) (b : Base d) {f : LongList → ℝ}
    (hf : ContinuousOn f (traceDomain d)) : AEStronglyMeasurable f d.π := by
  have hm := hf.aestronglyMeasurable (μ := d.π) (traceDomain_measurable d)
  have heq : d.π.restrict (traceDomain d) = d.π := by
    simpa using Measure.restrict_eq_self_of_ae_mem (traceDomain_ae d b)
  rw [heq] at hm
  exact hm

private theorem trace_left_aes (d : Row) (b : Base d) {f : LongList → ℝ}
    (hf : ContinuousOn f (traceDomain d)) :
    AEStronglyMeasurable (fun z => f (diag z)) d.π := by
  let s := {z : LongList | diag z ∈ traceDomain d}
  have hs : MeasurableSet s := by simpa [s] using traceDiagDomain_measurable d
  have hdiag : Continuous (diag) := continuous_snd.prodMk continuous_snd
  have hc : ContinuousOn (fun z => f (diag z)) s :=
    hf.comp hdiag.continuousOn (by intro z hz; exact hz)
  have hm := hc.aestronglyMeasurable (μ := d.π) hs
  have heq : d.π.restrict s = d.π := by
    simpa using Measure.restrict_eq_self_of_ae_mem (by
      simpa [s] using traceDiagDomain_ae d b)
  rw [heq] at hm
  exact hm

private theorem near_cdf_lower (d : Row) {p : Level} (hp : Near d p) :
    d.v ≤ cdf d.D p := by
  have hb : p ∈ cdfBand d.D d.i := hp.2.1.1
  change bandValue d.D.s d.i ≤ cdf d.D p
  exact hb.2.1

private theorem joint_strict_order {d : Row} {x : JointTimes 1}
    (hx : x ∈ jointDomain d.D 1 (· < ·)) : x.1 0 < x.2 := by
  have hts : List.ofFn x.1 ++ [x.2] = [x.1 0, x.2] := by simp
  simp only [jointDomain, Set.mem_ofPred_eq] at hx
  rw [hts] at hx
  exact List.pairwise_pair.mp hx.1

private theorem strict_approx_limits (d : Row) (b : Base d) (hExpand : ExpandStatement)
    {f g : LongList → ℝ}
    (hf : ContinuousOn f (traceDomain d)) (hg : ContinuousOn g (traceDomain d)) :
    ∀ z, Weak d z → ∃ y : ℕ → LongList,
      (∀ n, Strict d (y n)) ∧
      Tendsto (fun n => f (y n)) atTop (𝓝 (f z)) ∧
      Tendsto (fun n => g (y n)) atTop (𝓝 (g z)) := by
  have hClosure : jointDomain d.D 1 (· ≤ ·) ⊆ closure (jointDomain d.D 1 (· < ·)) := by
    rcases hExpand with ⟨_, _, _, _, hOrdered⟩
    exact (hOrdered d.D d.m d.hm d.size d.ht d.hc d.geo.mass 1 3
      (Finset.range 4) (by norm_num) (by simp)).1
  intro z hz
  rcases hz with ⟨horder, hnear1, hnear2⟩
  have hzDom : traceDomain d z := ⟨hnear1.1, hnear2.1, horder⟩
  let x : JointTimes 1 := (fun _ => z.2, z.1)
  have hx : x ∈ jointDomain d.D 1 (· ≤ ·) := by
    have hts : List.ofFn (fun _ : Fin 1 => z.2) ++ [z.1] = [z.2, z.1] := by simp
    simp only [jointDomain, Set.mem_ofPred_eq]
    rw [hts]
    refine ⟨List.pairwise_pair.2 horder, ?_⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hnear2.1
    · exact hnear1.1
  have hcl : x ∈ closure (jointDomain d.D 1 (· < ·)) := hClosure hx
  obtain ⟨u, hu, hlim⟩ := (mem_closure_iff_seq_limit).mp hcl
  let pseq : ℕ → Level := Prod.snd ∘ u
  let qseq : ℕ → Level := (fun a : JointTimes 1 => a.1 0) ∘ u
  have hpseq : Tendsto pseq atTop (𝓝 z.1) := by
    have h := (continuous_snd.continuousAt (x := x)).tendsto.comp hlim
    simpa [pseq, x] using h
  have hqseq : Tendsto qseq atTop (𝓝 z.2) := by
    have hc : Continuous (fun a : JointTimes 1 => a.1 0) :=
      (continuous_apply 0).comp continuous_fst
    have h := (hc.continuousAt (x := x)).tendsto.comp hlim
    simpa [qseq, x] using h
  have hc1 := (cdf_cont_at d b hnear1.1).tendsto.comp hpseq
  have hc2 := (cdf_cont_at d b hnear2.1).tendsto.comp hqseq
  have hv1 : d.v / 2 < cdf d.D z.1 :=
    (half_lt_self b.signs.2.1).trans_le (near_cdf_lower d hnear1)
  have hv2 : d.v / 2 < cdf d.D z.2 :=
    (half_lt_self b.signs.2.1).trans_le (near_cdf_lower d hnear2)
  have he1 : ∀ᶠ n : ℕ in atTop, d.v / 2 < cdf d.D (pseq n) :=
    hc1.eventually (Ioi_mem_nhds hv1)
  have he2 : ∀ᶠ n : ℕ in atTop, d.v / 2 < cdf d.D (qseq n) :=
    hc2.eventually (Ioi_mem_nhds hv2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (he1.and he2)
  let y : ℕ → LongList := timesToLong ∘ (fun n => u (n + N))
  have hShift : Tendsto (fun n : ℕ => u (n + N)) atTop (𝓝 x) :=
    hlim.comp (tendsto_add_atTop_nat N)
  have hY : Tendsto y atTop (𝓝 z) := by
    have h := timesToLong_cont.continuousAt.tendsto.comp hShift
    exact h
  have hyDomain : ∀ n, traceDomain d (y n) := by
    intro n
    exact joint_strict_to_domain (hu (n + N))
  have hyStrict : ∀ n, Strict d (y n) := by
    intro n
    have hNn := hN (n + N) (Nat.le_add_left N n)
    have hDom := joint_strict_to_domain (hu (n + N))
    unfold Strict
    refine ⟨?_, hDom.1, hDom.2.1, hNn.1, hNn.2⟩
    change (u (n + N)).1 0 < (u (n + N)).2
    exact joint_strict_order (hu (n + N))
  have hYwithin : Tendsto y atTop (𝓝[traceDomain d] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hY, Filter.Eventually.of_forall hyDomain⟩
  exact ⟨y, hyStrict,
    (hf z hzDom).tendsto.comp hYwithin,
    (hg z hzDom).tendsto.comp hYwithin⟩

private theorem trace_of_continuous (d : Row) (b : Base d) (hExpand : ExpandStatement)
    {f g : LongList → ℝ}
    (hf : ContinuousOn f (traceDomain d)) (hg : ContinuousOn g (traceDomain d)) :
    Trace d f g := by
  exact ⟨trace_left_aes d b hf, trace_right_aes d b hf,
    strict_approx_limits d b hExpand hf hg⟩

public theorem TaylorTrace : SKSharp.Long.Taylor.TraceStatement := by
  intro hExpand d hBase hReg
  have hDouble : ContinuousOn (doubleCost d) (traceDomain d) :=
    doubleCost_cont d hBase hReg
  have hTailCost : ContinuousOn (tailCost d) (traceDomain d) :=
    tailCost_cont d hReg
  have hTerm : ContinuousOn (d.term 5) (traceDomain d) := term_cont d hReg 5
  have hTail : ContinuousOn (tailValue d) (traceDomain d) := tailValue_cont d hExpand hReg
  exact ⟨trace_of_continuous d hBase hExpand hTerm hDouble,
    trace_of_continuous d hBase hExpand hTail hTailCost⟩

end SKSharp.Long.Proofs
