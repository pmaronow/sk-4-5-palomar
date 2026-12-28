module
public import SX.Lower.Statements.Start

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

noncomputable section
open Heat Heat.MarkedNames Heat.Sites LowerFork

private lemma r_nonneg' {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) : 0 ≤ X.r :=
  (radius_pos (by have := X.hn; omega)).le

private lemma shift_nonneg' {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ shift r j := by
  unfold shift
  exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)

private lemma shift_mono' {r : ℝ} (hr : 0 ≤ r) {j d : ℕ} (h : j ≤ d) :
    shift r j ≤ shift r d := by
  unfold shift
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hr)
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 2)

private lemma offset_bd' {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) {d : ℕ}
    (s : History.Word) (hs : SKSharp.Low.depth s ≤ d) (e : Bool) :
    0 ≤ X.offset s e ∧ X.offset s e ≤ 2 * shift X.r d := by
  have hr := r_nonneg' X
  have h2 := shift_nonneg' hr d
  cases s with
  | nil =>
    show 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 2 * shift X.r d
    exact ⟨le_rfl, by linarith⟩
  | cons a t =>
    have ht : t.length ≤ d := by
      simp only [SKSharp.Low.depth, List.length_cons] at hs
      omega
    have h1 := shift_mono' hr ht
    have h0 := shift_nonneg' hr t.length
    cases e
    · show 0 ≤ shift X.r t.length ∧ shift X.r t.length ≤ 2 * shift X.r d
      exact ⟨h0, by linarith⟩
    · show 0 ≤ 2 * shift X.r t.length ∧ 2 * shift X.r t.length ≤ 2 * shift X.r d
      exact ⟨by linarith, by linarith⟩

private lemma offset_false_le' {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (s : History.Word) (e : Bool) :
    X.offset s false ≤ X.offset s e := by
  have hr := r_nonneg' X
  cases e
  · exact le_rfl
  · cases s with
    | nil => exact le_rfl
    | cons a t =>
      show shift X.r t.length ≤ 2 * shift X.r t.length
      linarith [shift_nonneg' hr t.length]

private lemma offsets_bd' {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) {d : ℕ} :
    ∀ (s : History.Word), SKSharp.Low.depth s ≤ d →
      ∀ i : Fin s.length, 0 ≤ X.offsets s i ∧ X.offsets s i ≤ 2 * shift X.r d
  | [], _, i => i.elim0
  | a :: t, hs, i => by
    have ht : SKSharp.Low.depth t ≤ d := by
      simp only [SKSharp.Low.depth, List.length_cons] at hs ⊢
      omega
    induction i using Fin.lastCases with
    | last =>
      simp only [SKSharp.Low.Sample.offsets, Fin.snoc_last]
      exact offset_bd' X t ht a
    | cast j =>
      simp only [SKSharp.Low.Sample.offsets, Fin.snoc_castSucc]
      exact offsets_bd' X t ht j

private lemma level_supp_closure' {P : SKSharp.Low.Parameters} {C : ℕ}
    (X : SKSharp.Low.Sample P) (hG : X.Geo C) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 2 * shift X.r X.d) :
    closure X.region ⊆ {x : ℝ | SKSharp.Path.level (x + u) ∈ freeSupport X.D} := by
  have hcl : IsClosed {x : ℝ | SKSharp.Path.level (x + u) ∈ freeSupport X.D} :=
    MeasureTheory.Measure.isClosed_support.preimage (continuous_projIcc.comp (continuous_id.add continuous_const))
  refine closure_minimal ?_ hcl
  intro x hx
  exact (hG.supp x hx (x + u) ⟨by linarith, by linarith⟩).2.1

private lemma closure_buf' {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) :
    closure X.region ⊆ Icc (P.J.a + 2 * P.η) (P.J.c - 2 * P.η) :=
  closure_minimal retainedRegion_buffer isClosed_Icc

private lemma mark_mem' {P : SKSharp.Low.Parameters} {C : ℕ} (X : SKSharp.Low.Sample P)
    (hG : X.Geo C) {x : ℝ} (hx : x ∈ closure X.region) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 2 * shift X.r X.d) :
    translatedMark u x ∈ Ioo (0:Level) 1 ∩ freeSupport X.D := by
  have hfit : 2 * shift X.r X.d ≤ P.η := X.fit
  have hb := closure_buf' X hx
  have hb1 := hb.1
  have hb2 := hb.2
  have hη0 : 0 ≤ P.η := by linarith
  have hva : x + u ∈ Icc (0:ℝ) 1 :=
    ⟨by linarith [P.J.start], by linarith [P.J.interior, P.J.top.2]⟩
  have hv := translatedMark_val hva
  refine Set.mem_inter ?_ (level_supp_closure' X hG hu0 hu1 hx)
  refine Set.mem_Ioo.2 ⟨?_, ?_⟩
  · rw [← Subtype.coe_lt_coe]
    have h0 : ((0:Level):ℝ) = 0 := rfl
    rw [h0, hv]
    linarith [P.J.start]
  · rw [← Subtype.coe_lt_coe]
    have h1 : ((1:Level):ℝ) = 1 := rfl
    rw [h1, hv]
    linarith [P.J.interior, P.J.top.2]

private lemma tm_cont' (u : ℝ) : Continuous (fun x : ℝ => translatedMark u x) :=
  continuous_projIcc.comp (continuous_id.add continuous_const)

private lemma dom_weak' {P : SKSharp.Low.Parameters} {C : ℕ} (X : SKSharp.Low.Sample P)
    (hG : X.Geo C) {x : ℝ} (hx : x ∈ closure X.region) {k : ℕ} (o : Fin k → ℝ) (m : ℝ)
    (hmono : Monotone o) (hle : ∀ i, o i ≤ m)
    (hbd : ∀ i, 0 ≤ o i ∧ o i ≤ 2 * shift X.r X.d)
    (hm : 0 ≤ m ∧ m ≤ 2 * shift X.r X.d) :
    ((fun i => translatedMark (o i) x), translatedMark m x) ∈ jointDomain X.D k (· ≤ ·) := by
  show List.Pairwise (· ≤ ·) (List.ofFn (fun i => translatedMark (o i) x) ++ [translatedMark m x]) ∧
    ∀ p ∈ List.ofFn (fun i => translatedMark (o i) x) ++ [translatedMark m x],
      p ∈ Ioo (0:Level) 1 ∩ freeSupport X.D
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_ofFn.2 fun i j hij => ?_, List.pairwise_singleton _ _, ?_⟩
    · exact SKSharp.Path.level_mono (by have := hmono hij.le; linarith)
    · intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      simp only [List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact SKSharp.Path.level_mono (by have := hle i; linarith)
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · simp only [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact mark_mem' X hG hx (hbd i).1 (hbd i).2
    · rw [List.mem_singleton] at hp
      subst hp
      exact mark_mem' X hG hx hm.1 hm.2

private lemma dom_point' {P : SKSharp.Low.Parameters} {C : ℕ} (X : SKSharp.Low.Sample P)
    (hG : X.Geo C)
    (hM : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false)
    (s : History.Word) (hd : SKSharp.Low.depth s ≤ X.d) (e : Bool)
    {x : ℝ} (hx : x ∈ closure X.region) :
    (X.past s x, X.mark s e x) ∈ jointDomain X.D s.length (· ≤ ·) := by
  have hr := r_nonneg' X
  refine dom_weak' X hG hx (X.offsets s) (X.offset s e) (hM s hd).1.monotone ?_
    (offsets_bd' X s hd) (offset_bd' X s hd e)
  intro i
  have h1 := (hM s hd).2 i
  have h2 := offset_false_le' X s e
  linarith

private lemma dom_cons' {P : SKSharp.Low.Parameters} {C : ℕ} (X : SKSharp.Low.Sample P)
    (hG : X.Geo C)
    (hM : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false)
    (e : Bool) (s : History.Word) (hd : SKSharp.Low.depth (e :: s) ≤ X.d)
    {x : ℝ} (hx : x ∈ closure X.region) :
    (X.past (e :: s) x, X.mark s e x) ∈ jointDomain X.D (e :: s).length (· ≤ ·) := by
  have hds : SKSharp.Low.depth s ≤ X.d := by
    simp only [SKSharp.Low.depth, List.length_cons] at hd ⊢
    omega
  have hlast : X.offsets (e :: s) (Fin.last s.length) = X.offset s e := by
    simp only [SKSharp.Low.Sample.offsets, Fin.snoc_last]
  refine dom_weak' X hG hx (X.offsets (e :: s)) (X.offset s e) (hM (e :: s) hd).1.monotone ?_
    (offsets_bd' X (e :: s) hd) (offset_bd' X s hds e)
  intro i
  have hmono := (hM (e :: s) hd).1.monotone (Fin.le_last i)
  rw [hlast] at hmono
  exact hmono

private lemma avg_cont' {P : SKSharp.Low.Parameters} {C : ℕ} (sh : SKSharp.Low.Shared)
    (X : SKSharp.Low.Sample P) (hG : X.Geo C)
    (hM : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false)
    (s : History.Word) (e : Bool) (hd : SKSharp.Low.depth (e :: s) ≤ X.d)
    {F : ℝ → JointTest (e :: s).length X.D.N}
    (hF : ContinuousOn F (closure X.region)) :
    ContinuousOn (fun x => X.average s e x (F x)) (closure X.region) := by
  have hOTs : SKSharp.OrderedTraceStatement := sh.expand.2.2.2.2
  have hc : ContinuousOn (fun z : JointTimes (e :: s).length × JointTest (e :: s).length X.D.N =>
      jointExpect X.D X.ht.1 (jointTree z.1) z.2)
      (jointDomain X.D (e :: s).length (· ≤ ·) ×ˢ univ) :=
    (hOTs X.D (X.n - 1) (by have := X.hn; omega)
      (by rw [X.hN]; have := X.hn; omega) X.ht X.hc X.mass (e :: s).length 3
      (Finset.range 4) (le_refl 3) (by simp)).2.1
  have hT : ContinuousOn (fun x => (X.past (e :: s) x, X.mark s e x)) (closure X.region) :=
    ContinuousOn.prodMk (continuous_pi fun i => tm_cont' _).continuousOn
      (tm_cont' _).continuousOn
  have hmaps : MapsTo (fun x => ((X.past (e :: s) x, X.mark s e x), F x))
      (closure X.region) (jointDomain X.D (e :: s).length (· ≤ ·) ×ˢ univ) := by
    intro x hx
    exact Set.mk_mem_prod (dom_cons' X hG hM e s hd hx) (mem_univ _)
  have key := hc.comp (hT.prodMk hF) hmaps
  unfold SKSharp.Low.Sample.average
  exact key

private lemma test_cont' {P : SKSharp.Low.Parameters} {C : ℕ} (sh : SKSharp.Low.Shared)
    (X : SKSharp.Low.Sample P) (hG : X.Geo C)
    (hM : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false) :
    ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      ContinuousOn (fun x => X.test s x) (closure X.region) := by
  intro s
  induction s with
  | nil =>
    intro _
    exact (continuousOn_const (c := X.test [] 0)).congr (fun x _ => rfl)
  | cons e s ih =>
    intro hd
    have hds : SKSharp.Low.depth s ≤ X.d := by
      simp only [SKSharp.Low.depth, List.length_cons] at hd ⊢
      omega
    have ihs := ih hds
    have hVc : Continuous (fun q : Level => expectedSelfOverlap X.D q) :=
      continuous_vectorMeanOverlap (n := X.D.N) X.D.profile.val X.D.β (oldTime X.D) X.D.s
        (oldTimeBound X.D)
    have hF : ContinuousOn (fun x => X.extend s e x (X.test s x)) (closure X.region) := by
      refine continuousOn_pi.2 fun w => ?_
      unfold SKSharp.Low.Sample.extend
      apply ContinuousOn.mul
      · exact (continuous_apply _).comp_continuousOn ihs
      · apply ContinuousOn.div_const
        apply ContinuousOn.sub continuousOn_const
        exact (hVc.comp (tm_cont' (X.offset s e))).continuousOn
    have hA := avg_cont' sh X hG hM s e hd hF
    refine continuousOn_pi.2 fun w => ?_
    exact (continuousOn_pi.1 hF w).sub hA

private lemma slot_int' {P : SKSharp.Low.Parameters} {C : ℕ} (sh : SKSharp.Low.Shared)
    (X : SKSharp.Low.Sample P) (hG : X.Geo C)
    (hT1 : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      ∀ e x, x ∈ X.region → X.times s e x ∈ jointDomain X.D s.length (· < ·))
    (hM : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false)
    (s : History.Word) (hd : SKSharp.Low.depth s ≤ X.d) (i : Fin 8) (e : Bool) :
    Integrable (X.slot s i e) X.χ := by
  have hOTs : SKSharp.OrderedTraceStatement := sh.expand.2.2.2.2
  obtain ⟨R, hRc, hReq⟩ : ∃ R : JointTimes s.length × JointTest s.length X.D.N → Fin 8 → ℝ,
      ContinuousOn R (jointDomain X.D s.length (· ≤ ·) ×ˢ univ) ∧
      ∀ x ∈ jointDomain X.D s.length (· < ·), ∀ G : JointTest s.length X.D.N,
        R (x, G) = jointTerms X.D X.ht.1 X.Q (Finset.range 4) 3 x G :=
    (hOTs X.D (X.n - 1) (by have := X.hn; omega)
      (by rw [X.hN]; have := X.hn; omega) X.ht X.hc X.mass s.length 3
      (Finset.range 4) (le_refl 3) (by simp)).2.2
  have hT : ContinuousOn (fun x => (X.past s x, X.mark s e x)) (closure X.region) :=
    ContinuousOn.prodMk (continuous_pi fun i => tm_cont' _).continuousOn
      (tm_cont' _).continuousOn
  have hTest := test_cont' sh X hG hM s hd
  have hmaps : MapsTo (fun x => ((X.past s x, X.mark s e x), X.test s x))
      (closure X.region) (jointDomain X.D s.length (· ≤ ·) ×ˢ univ) := by
    intro x hx
    exact Set.mk_mem_prod (dom_point' X hG hM s hd e hx) (mem_univ _)
  have hg := hRc.comp (hT.prodMk hTest) hmaps
  have hgi : ContinuousOn (fun x => R ((X.past s x, X.mark s e x), X.test s x) i)
      (closure X.region) := (continuous_apply i).comp_continuousOn hg
  have hKc : IsCompact (closure X.region) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_buf' X)
  obtain ⟨M, hM'⟩ := hKc.exists_bound_of_continuousOn hgi
  have hmeq : ∀ x ∈ X.region, X.slot s i e x = R ((X.past s x, X.mark s e x), X.test s x) i := by
    intro x hx
    have hU := hT1 s hd e x hx
    have hr := hReq (X.times s e x) hU (X.test s x)
    show X.terms s e x i = R (X.times s e x, X.test s x) i
    rw [hr]
    rfl
  have hmeas : MeasurableSet X.region :=
    retainedRegion_measurable X.D P.J X.t X.L X.r P.η
  have hcont : ContinuousOn (X.slot s i e) X.region :=
    (hgi.mono subset_closure).congr (fun x hx => hmeq x hx)
  have : IsFiniteMeasure (volume.restrict X.region) := hG.finite
  show Integrable (X.slot s i e) (volume.restrict X.region)
  refine Integrable.mono' (integrable_const M) (hcont.aestronglyMeasurable hmeas) ?_
  filter_upwards [ae_restrict_mem hmeas] with x hx
  rw [hmeq x hx]
  exact hM' x (subset_closure hx)

private lemma main_X' {P : SKSharp.Low.Parameters} {C : ℕ} (sh : SKSharp.Low.Shared)
    (X : SKSharp.Low.Sample P) (hG : X.Geo C)
    (hT1 : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      ∀ e x, x ∈ X.region → X.times s e x ∈ jointDomain X.D s.length (· < ·))
    (hM : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      StrictMono (X.offsets s) ∧ ∀ i, X.offsets s i + X.r ≤ X.offset s false) :
    (∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      ∀ w, ContinuousOn (fun x => X.test s x w) X.region) ∧
    ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d →
      ∀ i e, Integrable (X.slot s i e) X.χ :=
  ⟨fun s hd w => (continuousOn_pi.1 ((test_cont' sh X hG hM s hd).mono subset_closure)) w,
    fun s hd i e => slot_int' sh X hG hT1 hM s hd i e⟩

public theorem Continuity : SKSharp.Low.ContinuityStatement := by
  intro sh geo ord _ P
  obtain ⟨C, hC⟩ := geo P
  have hO := ord geo P
  unfold SKSharp.Low.Along at hC hO ⊢
  filter_upwards [hC, hO] with b hb hob
  filter_upwards [hb, hob] with n hn hon
  intro X hXb hXn
  exact main_X' sh X (hn X hXb hXn) (hon X hXb hXn).1 (hon X hXb hXn).2.2

end
end SKSharp.Lower.Proofs
