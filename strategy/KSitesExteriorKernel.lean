module
public import KSitesDescendantKernel
public import KScalarExteriorCovariance
public import KSpineOutsideTrim
public import KSpineExteriorSplit

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames SKSharp.Scalar Multiset CompactTree

variable {O : Type} [Fintype O]
local instance : DecidableEq (Name O) := Classical.decEq _

def scalarOffCovTest (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    (U : CompactTree (Name O)) : ℝ :=
  scalarOffPhysical D clock ht G i q U*
    scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) U

def scalarOffExteriorBoth (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ClockLevel) : ℝ :=
  let w := nativeScalarWeights μ D.s
  S.outside w (mark i false) 0 (fun P => P.outside w (mark i true) 0 (fun R =>
    scalarClockResponse D clock ht G i (R.plug (.leaf 0)) *
      exteriorCovariance (siteScalarBeta D) μ R (.inl a) (.inl b) (mark i false) (mark i true) q))

def scalarOffExteriorOne (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure)
    (S : Spine (Name O)) (q : ClockLevel) (inside : Bool) : ℝ :=
  let w := nativeScalarWeights μ D.s
  S.outside w (mark i (!inside)) 0 (fun P =>
    scalarClockResponse D clock ht G i (P.plug (.twig (mark i inside))) *
      oneInsideCovariance (siteScalarBeta D) μ P (.inl a) (.inl b) (mark i inside) (mark i (!inside)) q)

theorem scalarOffCovTest_measurable (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure) (q : ClockLevel) :
    TreeTestMeasurable (fun _ : Unit => scalarOffCovTest D clock ht G a b i μ q) := by
  let A : Name O → Bool := keepPair (.inl a) (.inl b)
  let B : Name O → Bool := keepPair (mark i false) (mark i true)
  intro T
  exact (scalarOffPhysical_measurable D clock ht G i q T).mul
    ((scalarSelected_measurable (siteScalarBeta D) μ (fun z => A z || B z) T).sub
      ((scalarSelected_measurable (siteScalarBeta D) μ A T).mul (scalarSelected_measurable (siteScalarBeta D) μ B T)))

theorem scalarOffCovTest_bound (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) :
    ∃ C≥0, ∀ μ q U,‖scalarOffCovTest D clock ht G a b i μ q U‖≤C := by
  obtain ⟨C,hC,hB⟩ := scalarLinearTest_uniform D clock ht G a b i
  refine ⟨C,hC,fun μ q U => ?_⟩
  by_cases h : U.sharedLevel (mark i false) (mark i true)=q
  · simpa only [scalarOffCovTest,scalarOffPhysical,kernelLevel_coe,h,ite_true,zero_mul,norm_zero] using hC
  · simpa only [scalarOffCovTest,scalarOffPhysical,kernelLevel_coe,h,ite_false] using (show ‖scalarClockResponse D clock ht G i U*_‖≤C from hB μ U)

omit [Fintype O] in
private theorem keepPair_order (x y : Name O) (z : Name O) : keepPair x y z=keepPair y x z := by
  simp only [keepPair,Finset.mem_insert,Finset.mem_singleton,or_comm]

omit [Fintype O] in
private theorem mark_names_nodup_insert (i : ℕ) (e : Bool) (L : Multiset (Name O)) :
    mark i e ::ₘ mark i (!e) ::ₘ L=(↑(marks (O := O) i) : Multiset (Name O))+L := by
  change _=(mark i false ::ₘ mark i true ::ₘ 0)+L
  rw [cons_add,cons_add,zero_add]
  cases e
  · rfl
  · exact Multiset.cons_swap _ _ _

omit [Fintype O] in
private theorem covTest_order (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i : ℕ) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    (e : Bool) (U : CompactTree (Name O)) :
    scalarOffCovTest D clock ht G a b i μ q U=scalarOffPhysical D clock ht G i q U *
      scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b)) (keepPair (mark i e) (mark i (!e))) U := by
  cases e
  · rfl
  · simp only [scalarOffCovTest,Bool.not_true]
    rw [show keepPair (mark (O := O) i true) (mark i false)=keepPair (mark i false) (mark i true) from
      funext (keepPair_order _ _)]

set_option maxHeartbeats 2700000 in
theorem scalarOffExteriorOne_eq (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (hab : a≠b) (hG : IgnoresMovingPair G a b) (i : ℕ)
    (μ : Paper.ParisiMeasure) (hμ : μ∈scalarFloor D.s) (S : Spine (Name O)) (q : ClockLevel)
    (hQ : S.cut 0<q) (hV : S.ContinuationValid 0 (scalarPairTree (Sum.inl a) (Sum.inl b) q))
    (hL : (S.pairChart (.inl a) (.inl b) q).labels=(active ∅).val)
    (e : Bool) :
    let T := scalarPairTree (.inl a : Name O) (.inl b) q
    let w := nativeScalarWeights μ D.s
    S.outside w (mark i (!e)) 0 (fun P => T.choose w (mark i e) (P.cut 0)
      (fun U => scalarOffCovTest D clock ht G a b i μ q (P.plug U))) =
      scalarOffExteriorOne D clock ht G a b i μ S q e := by
  intro T w
  let β := siteScalarBeta D
  let o : Name O := .inl a
  let p : Name O := .inl b
  let x : Name O := mark i e
  let y : Name O := mark i (!e)
  let F := scalarOffCovTest D clock ht G a b i μ q
  let Z := S.plug T
  have hZ : Z.labels=(active ∅).val := hL
  have hβ : β≠0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hs : D.s∈Set.Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hxy : x≠y := by
    cases e
    · exact mark_distinct i
    · exact (mark_distinct i).symm
  have hX : x∉Z.labels := by rw [hZ]; exact fun h => Finset.notMem_empty _ ((active_mark ∅ i e).mp h)
  have hY : y∉Z.labels := by rw [hZ]; exact fun h => Finset.notMem_empty _ ((active_mark ∅ i (!e)).mp h)
  have hYn : (y ::ₘ Z.labels).Nodup := nodup_cons.mpr ⟨hY,hZ.symm ▸ (active ∅).nodup⟩
  have hN : (x ::ₘ y ::ₘ Z.labels).Nodup :=
    nodup_cons.mpr ⟨fun h => (mem_cons.mp h).elim hxy hX,hYn⟩
  change S.outside w y 0 (fun P => T.choose w x (P.cut 0) (fun U => F (P.plug U))) =
    S.outside w y 0 (fun P => scalarClockResponse D clock ht G i (P.plug (.twig x))*oneInsideCovariance β μ P o p x y q)
  apply S.outside_congr_support w y 0 T hV.ordered hV.before
  intro P hP
  have hT : T.orderedForks := (scalarPairTree_order_before q o p).1
  have hQ' : P.cut 0<q := hP.cut.symm ▸ hQ
  have hPT : P.ContinuationValid 0 T :=
    ⟨hP.ordered,hP.before,(scalarPairTree_order_before q o p).2 _ hQ',hQ'.trans_le q.property.2⟩
  have hPL : (P.plug T).labels=y ::ₘ Z.labels := by rw [Spine.plug_labels,hP.labels,cons_add,Spine.plug_labels]
  have hPt : x∉(P.plug T).labels := by rw [hPL,mem_cons]; exact not_or.mpr ⟨hxy,hX⟩
  have hEq := scalarCovariance_choose_one_inside β hβ μ D.s hs hμ P o p x y q (Sum.inl_injective.ne hab)
    hQ' (by simp [x,o,mark]) (by simp [x,p,mark]) (by simp [y,o,mark]) (by simp [y,p,mark]) hPt hPT (hPL.symm ▸ hYn)
  rw [←hEq]
  change T.run w (P.cut 0) [x] (fun U => F (P.plug U)) =
    scalarClockResponse D clock ht G i (P.plug (.twig x))*T.run w (P.cut 0) [x]
      (fun U => scalarCovariance β μ (keepPair o p) (keepPair x y) (P.plug U))
  rw [←CompactTree.run_mulConst w (P.cut 0) [x] T]
  apply T.run_congr_chronology_labels w (P.cut 0) [x] hT hPT.beforeCut
  intro U hU ho hUL
  have hUlabels : U.labels=x ::ₘ T.labels := by simpa only [coe_singleton,Multiset.singleton_add] using hUL
  have hGlabels : (P.plug U).labels=x ::ₘ y ::ₘ Z.labels := by
    rw [Spine.plug_labels,hUlabels,add_cons,←Spine.plug_labels,hPL]
  have hGactive : (P.plug U).labels=(active {i}).val :=
    markedTree_insert_labels Z (P.plug U) hZ (hGlabels.trans (mark_names_nodup_insert i e Z.labels))
  have hGorder := P.strict_plug_replace T U 0 hP.ordered hU ho
  have hHN : (P.plug U).labels.Nodup := hGlabels.symm ▸ hN
  have hxU : x∈U.labels := hUlabels.symm ▸ mem_cons_self _ _
  have hyU : y∉U.labels := by
    rw [hUlabels,mem_cons,scalarPairTree_labels]
    simp [x,y,mark]
  have hyP : y∈(P.plug U).labels := hGlabels.symm ▸ mem_cons_of_mem (mem_cons_self _ _)
  have hCross := P.sharedLevel_cross_le_cut 0 U
    (P.ordered_of_strict_plug 0 U hGorder (P.before_plug_replace T U 0 hP.before ho)) hHN hxU hyU hyP
  have hOff : (P.plug U).sharedLevel (mark i false) (mark i true)≠q := by
    cases e
    · exact (hCross.trans_lt hQ').ne
    · rw [(P.plug U).sharedLevel_comm (mark i false) (mark i true)]
      exact (hCross.trans_lt hQ').ne
  have hPhysical := scalarClockResponse_one_inside_fixed D clock ht G a b hG i P U hU hGorder hGactive e
    (hUlabels.trans (by rw [scalarPairTree_labels]))
  rw [show F (P.plug U)=_ from covTest_order D clock ht G a b i μ q e _,
    scalarOffPhysical,kernelLevel_coe,ite_eq_right hOff,hPhysical]

end
end SKSharp.Heat.Sites
