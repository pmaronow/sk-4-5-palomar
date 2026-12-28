module
public import SKUpper.Definitions.Grafts
public import SKUpper.Marked.RankedRealization
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Restarts
public import SKUpper.Statements.VI.ReservedClassScheduleChartsV6
import all SKUpper.Marked.GenealogyProtected

noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper

private def stretch {ι : Type} [Fintype ι] (f g : ι → ℝ) : ℝ :=
  1 + ∑ p : ι × ι, |(g p.2 - g p.1) / (f p.2 - f p.1)|

private theorem stretch_pos {ι : Type} [Fintype ι] (f g : ι → ℝ) : 0 < stretch f g := by
  unfold stretch
  positivity

private theorem stretch_covers {ι : Type} [Fintype ι] (f g : ι → ℝ) (i j : ι)
    (hi : f i < f j) : g j - g i ≤ stretch f g * (f j - f i) := by
  apply (div_le_iff₀ (sub_pos.mpr hi)).mp
  apply (le_abs_self _).trans
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p => |(g p.2 - g p.1) / (f p.2 - f p.1)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

private theorem interpolateLevels {α ι : Type} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    (f : ι → Level) (g : α → ι → Level) (hg : ∀ i, Measurable (g · i))
    (hord : ∀ a i j, f i ≤ f j ↔ g a i ≤ g a j) (z o : ι)
    (fz : f z = 0) (fo : f o = 1) (gz : ∀ a, g a z = 0) (go : ∀ a, g a o = 1) :
    ∃ e : α → Level ≃o Level, (∀ a i, e a (f i) = g a i) ∧ ∀ x, Measurable (fun a => e a x) := by
  classical
  let F (i) := (f i : ℝ)
  let G (a i) := (g a i : ℝ)
  let L (a) := (stretch (G a) F)⁻¹
  let H (a) := stretch F (G a)
  have hL (a) : 0 < L a := inv_pos.mpr (stretch_pos ..)
  have hH (a) : 0 < H a := stretch_pos ..
  have mg (i) : Measurable (G · i) := measurable_subtype_coe.comp (hg i)
  have mL : Measurable L := (measurable_const.add (Finset.measurable_fun_sum _ fun p _ =>
    (measurable_const.div ((mg p.2).sub (mg p.1))).abs)).inv
  have mH : Measurable H := measurable_const.add (Finset.measurable_fun_sum _ fun p _ =>
    (((mg p.2).sub (mg p.1)).div_const _).abs)
  let t (a i) (x : ℝ) := min (G a i + L a * (x-F i)) (G a i + H a * (x-F i))
  let u (a) (x : ℝ) := Finset.univ.sup' Finset.univ_nonempty (fun i => t a i x)
  have hu (a j) : u a (F j) = G a j := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      rcases lt_trichotomy (f i) (f j) with h|h|h
      · have h' : G a i < G a j := lt_of_not_ge (fun he => h.not_ge ((hord a j i).mpr he))
        have hx := stretch_covers (G a) F i j h'
        have hr : L a * (F j - F i) ≤ G a j - G a i := by
          rw [show L a * (F j-F i) = (F j-F i) / stretch (G a) F by simp [L,div_eq_inv_mul]]
          apply (div_le_iff₀ (stretch_pos ..)).mpr
          simpa only [mul_comm] using hx
        exact (min_le_left ..).trans (by linarith)
      · have he : G a i = G a j := le_antisymm ((hord a i j).mp h.le) ((hord a j i).mp h.ge)
        have hf : F i = F j := congrArg Subtype.val h
        simp [t,he,hf]
      · have hx := stretch_covers F (G a) j i h
        apply (min_le_right ..).trans
        dsimp only [H]
        linarith
    · apply Finset.le_sup'_of_le (fun i => t a i (F j)) (Finset.mem_univ j)
      simp [t]
  have mono (a) : StrictMono (u a) := by
    intro x y h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => t a i x)
    change Finset.univ.sup' _ _ < _
    rw [he]
    apply lt_of_lt_of_le _ (Finset.le_sup' (fun i => t a i y) (Finset.mem_univ i))
    apply lt_min
    · apply (min_le_left ..).trans_lt
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (hL a)) _
    · apply (min_le_right ..).trans_lt
      exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (hH a)) _
  have cont (a) : Continuous (u a) := Continuous.finset_sup'_apply _ fun i _ =>
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).min
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have uz (a) : u a 0 = 0 := by simpa [F,G,fz,gz] using hu a z
  have uo (a) : u a 1 = 1 := by simpa [F,G,fo,go] using hu a o
  let v (a) (x : Level) : Level := ⟨u a x,(uz a) ▸ (mono a).monotone x.property.1,
    (uo a) ▸ (mono a).monotone x.property.2⟩
  have hm (a) : StrictMono (v a) := fun _ _ h => mono a h
  have hs (a) : Function.Surjective (v a) := by
    intro y
    have hh := intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one (cont a).continuousOn
    rw [uz,uo] at hh
    obtain ⟨x,hx,he⟩ := hh y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  refine ⟨fun a => StrictMono.orderIsoOfSurjective (v a) (hm a) (hs a),
    fun a i => Subtype.ext (hu a i),?_⟩
  intro x
  apply Measurable.subtype_mk
  change Measurable (fun a => Finset.univ.sup' _ (fun i => t a i x))
  let w (i : ι) (a : α) := t a i x
  have hw : Measurable (Finset.univ.sup' Finset.univ_nonempty w) := Finset.measurable_sup' _ fun i _ =>
    ((mg i).add (mL.mul_const ((x : ℝ)-F i))).min ((mg i).add (mH.mul_const ((x : ℝ)-F i)))
  simpa only [Finset.sup'_apply] using (show Measurable (fun a => (Finset.univ.sup' Finset.univ_nonempty w) a) from hw)

private theorem chart_root_onAncestry {v k : ℕ} (T : MarkedSkeleton v k)
    (i : Fin (v+1)) : onAncestry T 0 i := by
  have go (i : Fin (v+1)) (n : ℕ) (h : i.val ≤ n) : ascend T i n = 0 := by
    induction n generalizing i with
    | zero => exact Fin.ext (Nat.eq_zero_of_le_zero h)
    | succ n ih =>
      have shift (j : Fin (v+1)) (m : ℕ) : ascend T j (m+1) = ascend T (T.parent j) m := by
        induction m with
        | zero => rfl
        | succ m hm =>
          change T.parent (ascend T j (m+1)) = T.parent (ascend T (T.parent j) m)
          rw [hm]
      rw [shift]
      apply ih
      by_cases hzero : i = 0
      · simp [hzero,T.rootParent]
      · have hp := (T.parentEarlier i hzero).1
        change (T.parent i).val < i.val at hp
        omega
  exact ⟨v,le_rfl,go i v (Nat.le_of_lt_succ i.isLt)⟩

private def timePoint {v : ℕ} (e : Level ≃o Level) (p : TreeAddress v) : TreeAddress v := (p.1,e p.2)

private theorem timePoint_inj {v : ℕ} (e : Level ≃o Level) : Function.Injective (timePoint (v := v) e) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change (i,e x) = (j,e y) at h
  obtain ⟨rfl,hy⟩ := Prod.mk.inj h
  exact congrArg (i,·) (e.injective hy)

private theorem timeZero (e : Level ≃o Level) : e 0 = 0 := e.map_bot
private theorem timeOne (e : Level ≃o Level) : e 1 = 1 := e.map_top

private abbrev shiftTree {v k : ℕ} (T : MarkedSkeleton v k) (e : Level ≃o Level) : MarkedSkeleton v k :=
  { level := e ∘ T.level, parent := T.parent, terminal := T.terminal
    rootLevel := (congrArg e T.rootLevel).trans (timeZero e), rootParent := T.rootParent
    parentEarlier := fun i hi => ⟨(T.parentEarlier i hi).1,e.strictMono (T.parentEarlier i hi).2⟩
    ends := fun a => (congrArg e (T.ends a)).trans (timeOne e)
    continues := fun i h => T.continues i (e.lt_iff_lt.mp (h.trans_eq (timeOne e).symm))
    occupied := fun i h => T.occupied i (e.injective (h.trans (timeOne e).symm)) }

private structure SameTopology {v k : ℕ} (e : Level ≃o Level) (T U : MarkedSkeleton v k) : Prop where
  level : ∀ i, U.level i = e (T.level i)
  parent : ∀ i, U.parent i = T.parent i

private theorem SameTopology.asc {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (i : Fin (v+1)) (n : ℕ) : ascend U i n = ascend T i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend,ascend,ih,h.parent]

private theorem SameTopology.anc {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (a b : Fin (v+1)) : onAncestry U a b ↔ onAncestry T a b := by
  simp only [onAncestry,h.asc]

private theorem SameTopology.legal {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p : TreeAddress v) : legalAddress U (timePoint e p) ↔ legalAddress T p := by
  simp only [legalAddress,timePoint,h.level,h.parent,e.injective.eq_iff,Set.mem_Ioo,e.lt_iff_lt]

private theorem SameTopology.segment {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p q : TreeAddress v) :
    samePositiveSegment U (timePoint e p) (timePoint e q) ↔ samePositiveSegment T p q := by
  simp only [samePositiveSegment,timePoint,h.level,h.parent,e.injective.eq_iff,e.lt_iff_lt]

private theorem commonMaximum {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    ∃ c, onAncestry T c a ∧ onAncestry T c b ∧
      ∀ i, onAncestry T i a → onAncestry T i b → T.level i ≤ T.level c := by
  classical
  let S := Finset.univ.filter (fun i => onAncestry T i a ∧ onAncestry T i b)
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,chart_root_onAncestry T _,chart_root_onAncestry T _⟩⟩
  obtain ⟨c,hc,he⟩ := Finset.exists_mem_eq_sup' hs T.level
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hc
  exact ⟨c,ha,hb,fun i hi hj => he ▸ Finset.le_sup' T.level (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi,hj⟩)⟩

private theorem supremumAt {v k : ℕ} (T : MarkedSkeleton v k) {a b c : Fin (v+1)} (ha : onAncestry T c a)
    (hb : onAncestry T c b) (hm : ∀ i, onAncestry T i a → onAncestry T i b → T.level i ≤ T.level c) :
    projIcc 0 1 (by norm_num) (sSup {r : ℝ | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}) =
      T.level c := by
  let S := {r : ℝ | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}
  have hmem : (T.level c : ℝ) ∈ S := ⟨c,ha,hb,rfl⟩
  have hbd : ∀ r ∈ S, r ≤ (T.level c : ℝ) := by rintro _ ⟨i,hi,hj,rfl⟩; exact hm i hi hj
  change projIcc 0 1 _ (sSup S) = _
  rw [le_antisymm (csSup_le ⟨_,hmem⟩ hbd) (le_csSup ⟨_,hbd⟩ hmem),projIcc_of_mem _ (T.level c).property]

private theorem SameTopology.meet {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p q : TreeAddress v) :
    addressMeet U (timePoint e p) (timePoint e q) = e (addressMeet T p q) := by
  rcases p with ⟨p,x⟩
  rcases q with ⟨q,y⟩
  change addressMeet U (p,e x) (q,e y) = e (addressMeet T (p,x) (q,y))
  unfold addressMeet
  dsimp only
  by_cases he : p = q
  · simp only [ite_eq_left he]
    rcases le_total x y with hp|hq
    · rw [min_eq_left hp,min_eq_left (e.monotone hp)]
    · rw [min_eq_right hq,min_eq_right (e.monotone hq)]
  rw [ite_eq_right he,ite_eq_right he]
  by_cases ha : onAncestry T p q
  · rw [ite_eq_left ((h.anc ..).mpr ha),ite_eq_left ha]
  rw [ite_eq_right (fun hu => ha ((h.anc ..).mp hu)),ite_eq_right ha]
  by_cases hb : onAncestry T q p
  · rw [ite_eq_left ((h.anc ..).mpr hb),ite_eq_left hb]
  rw [ite_eq_right (fun hu => hb ((h.anc ..).mp hu)),ite_eq_right hb]
  obtain ⟨c,hc,hd,hm⟩ := commonMaximum T p q
  rw [supremumAt T hc hd hm]
  exact (supremumAt U ((h.anc ..).mpr hc) ((h.anc ..).mpr hd) (fun i hi hj => by
    rw [h.level,h.level]; exact e.monotone (hm i ((h.anc ..).mp hi) ((h.anc ..).mp hj)))).trans (h.level c)

private abbrev shiftOriginal {k : ℕ} (G : OriginalTree k) (e : Level ≃o Level) : OriginalTree k :=
  { G with level := e ∘ G.level
           schedule := ⟨e.monotone.comp_antitone G.schedule.1,(congrArg e G.schedule.2.1).trans (timeOne e),
             (congrArg e G.schedule.2.2).trans (timeZero e)⟩ }

private abbrev shiftHistory {k : ℕ} (J : HistoryTree k) (e : Level ≃o Level) : HistoryTree k := by
  let U := shiftTree J.skeleton e
  let C := J.contraction
  have topo : SameTopology e J.skeleton U := ⟨fun _ => rfl,fun _ => rfl⟩
  let D : FieldContraction U (shiftOriginal J.original e) :=
    { point := timePoint e ∘ C.point
      root := by simp [Function.comp_apply,C.root,timePoint,timeZero]
      location := fun p d hp =>
        ⟨(topo.legal _).mpr (C.location p d hp).1,congrArg e (C.location p d hp).2⟩
      onto := by
        intro i
        obtain ⟨p,d,hp,he⟩ := C.onto i
        exact ⟨p,d,hp,congrArg (timePoint e) he⟩
      edge := by
        intro p s d d' hp hq
        have h := C.edge p s d d' hp hq
        change if e (J.original.level d) = e (J.original.level d') then _ else _
        by_cases he : J.original.level d = J.original.level d'
        · rw [ite_eq_left (congrArg e he)]
          rw [ite_eq_left he] at h
          exact congrArg (timePoint e) h
        · rw [ite_eq_right (fun h => he (e.injective h))]
          rw [ite_eq_right he] at h
          exact (topo.segment ..).mpr h
      zeroOnly := by
        intro p r i j hp hr he
        obtain ⟨c,a,b,d,hp,hr,hd,hi,hj⟩ := C.zeroOnly p r i j hp hr (timePoint_inj e he)
        exact ⟨c,a,b,d,hp,hr,hd,congrArg e hi,congrArg e hj⟩
      terminals := fun i => (congrArg (timePoint e) (C.terminals i)).trans (congrArg (_,·) (timeOne e)) }
  exact { J with original := shiftOriginal J.original e, skeleton := U, contraction := D }

private def shiftMark {v : ℕ} (ranks : ℕ → ℝ) (m : HistoryMark v) : HistoryMark v :=
  { m with rank := m.rank.map (fun _ => ranks m.name) }

private abbrev transportHistory {k : ℕ} (H : HistoryTree k) (e : Level ≃o Level)
    (ranks : ℕ → ℝ) : HistoryTree k := by
  have hn : (H.marks.map HistoryMark.name).Nodup := H.marksNodup.map_on H.marksNamed
  have he : ((H.marks.map (shiftMark ranks)).map HistoryMark.name) =
      H.marks.map HistoryMark.name := List.map_map ..
  let J := shiftHistory H e
  exact { J with
    marks := H.marks.map (shiftMark ranks)
    marksNodup := (he.symm ▸ hn).of_map _
    marksBelow := fun M hm => by
      obtain ⟨m,hm',rfl⟩ := List.mem_map.mp hm
      exact H.marksBelow m hm'
    marksNamed := fun M hm N hn eq => List.inj_on_of_nodup_map (he.symm ▸ ‹_›) hm hn eq }

private structure HistoryFamily (I : Type) [MeasurableSpace I] (k : ℕ) where
  ref : HistoryTree k
  relevel : I → Level ≃o Level
  measurable_relevel : ∀ t, Measurable (fun i => relevel i t)
  ranks : I → ℕ → ℝ

private abbrev HistoryFamily.history {I : Type} [MeasurableSpace I] {k : ℕ}
    (F : HistoryFamily I k) (x : I) := transportHistory F.ref (F.relevel x) (F.ranks x)

private abbrev shiftAppend {I : Type} [MeasurableSpace I] {k : ℕ} {F : HistoryFamily I k}
    {x₀ x : I} (B : AddressedAppend (F.history x₀))
    (e : Level ≃o Level) (fixed : ∀ i, e ((F.history x₀).skeleton.level i) =
      (F.history x).skeleton.level i) (ranks : ℕ → ℝ) : AddressedAppend (F.history x) := by
  let J := transportHistory B.after e ranks
  have inv : SameTopology e.symm (F.history x).skeleton (F.history x₀).skeleton :=
    ⟨fun i => e.injective (by rw [e.apply_symm_apply,fixed]),fun _ => rfl⟩
  have new : SameTopology e B.after.skeleton J.skeleton := ⟨fun _ => rfl,fun _ => rfl⟩
  let E : KeepsHistory (F.history x) J :=
    { spin := B.keep.spin, spin_injective := B.keep.spin_injective, vertex := B.keep.vertex,
      vertex_key := B.keep.vertex_key, point := timePoint e ∘ B.keep.point ∘ timePoint e.symm
      point_injective := fun a b ha hb he => timePoint_inj e.symm (B.keep.point_injective _ _
        ((inv.legal a).mpr ha) ((inv.legal b).mpr hb) (timePoint_inj e he))
      keep_vertex := by
        intro i
        have he : timePoint e.symm (i,(F.history x).skeleton.level i) =
          (i,(F.history x₀).skeleton.level i) := Prod.ext rfl (inv.level i).symm
        change timePoint e (B.keep.point (timePoint e.symm _)) = _
        rw [he,B.keep.keep_vertex]; rfl
      same_time := fun a ha => (congrArg e (B.keep.same_time _ ((inv.legal a).mpr ha))).trans
        (e.apply_symm_apply _)
      legality := fun a ha => (new.legal _).mpr (B.keep.legality _ ((inv.legal a).mpr ha))
      ancestry := fun a b ha hb => (new.meet ..).trans ((congrArg e (B.keep.ancestry _ _
        ((inv.legal a).mpr ha) ((inv.legal b).mpr hb))).trans ((congrArg e (inv.meet a b)).trans
          (e.apply_symm_apply _)))
      terminals := B.keep.terminals }
  exact { B with after := J, keep := E }

section TransportAppend

variable {I : Type} [MeasurableSpace I] {k : ℕ} {F : HistoryFamily I k}
  {x₀ x : I} (B : AddressedAppend (F.history x₀))
  (e : Level ≃o Level) (fixed : ∀ i, e ((F.history x₀).skeleton.level i) =
    (F.history x).skeleton.level i) (ranks : ℕ → ℝ)

private theorem shiftLocated {a : TreeAddress F.ref.vertices}
    {i : Fin (B.after.vertices+1)} (h : Located B a i) :
    Located (shiftAppend B e fixed ranks) (timePoint e a) i := by
  change timePoint e (B.keep.point (timePoint e.symm (timePoint e a))) = _
  rw [show timePoint e.symm (timePoint e a) = a from Prod.ext rfl (e.symm_apply_apply _)]
  exact congrArg (timePoint e) h

private theorem shiftOutside {i : Fin (B.after.vertices+1)} (h : OutsideOld B i) :
    OutsideOld (shiftAppend B e fixed ranks) i := by
  have inv : SameTopology e.symm (F.history x).skeleton (F.history x₀).skeleton :=
    ⟨fun j => e.injective (by rw [e.apply_symm_apply,fixed]),fun _ => rfl⟩
  intro p hp he
  exact h _ ((inv.legal p).mpr hp) (timePoint_inj e he)

private theorem shiftExit {i : Fin (B.after.vertices+1)} {b : Fin B.arity} (h : FreshExit B i b) :
    FreshExit (shiftAppend B e fixed ranks) i b := by
  refine ⟨h.1,?_⟩
  have he := h.2
  change if e (B.after.skeleton.level i) = 1 then _ else _
  by_cases hi : B.after.skeleton.level i = 1
  · rw [ite_eq_left ((congrArg e hi).trans (timeOne e))]
    simpa only [ite_eq_left hi] using he
  · rw [ite_eq_right (fun h => hi (e.injective (h.trans (timeOne e).symm)))]
    simp only [ite_eq_right hi] at he
    exact ⟨he.1,he.2.1,shiftOutside B e fixed ranks he.2.2⟩

private theorem shiftDistinct {i j : Fin (B.after.vertices+1)} (h : DistinctExitFields B i j) :
    DistinctExitFields (shiftAppend B e fixed ranks) i j := fun he =>
  ⟨(h he).1,(congrArg e (h he).2).trans (timeOne e)⟩

private theorem shiftOnly {ls : List (TreeAddress F.ref.vertices)}
    {ts : List (Fin (B.after.vertices+1))} (h : OnlyAppendVertices B ls ts) :
    OnlyAppendVertices (shiftAppend B e fixed ranks) (ls.map (timePoint e)) ts := by
  intro i
  rcases h i with he|⟨p,hp,he⟩|he
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,shiftLocated B e fixed ranks he⟩)
  · exact Or.inr (Or.inr he)

private theorem shiftMarks {oldExtra newExtra : List (HistoryMark B.after.vertices)}
    (h : AppendMarks B oldExtra)
    (hr : ∀ n < F.ref.nextMark, ranks n = F.ranks x n)
    (he : oldExtra.map (shiftMark ranks) = newExtra) :
    AppendMarks (shiftAppend B e fixed ranks) newExtra := by
  refine ⟨h.1,?_⟩
  change B.after.marks.map (shiftMark ranks) = _
  rw [h.2,List.map_append,he]
  congr 1
  change ((F.ref.marks.map (shiftMark (F.ranks x₀))).map _).map _ =
    (F.ref.marks.map (shiftMark (F.ranks x))).map _
  simp only [List.map_map]
  apply List.map_congr_left
  intro m hm
  have same := hr m.name (F.ref.marksBelow m hm)
  cases m with
  | mk n opt j =>
    cases opt <;> simp_all [shiftMark,Function.comp_def]

end TransportAppend

private abbrev AddressSlot (v : ℕ) := Fin (v+1) ⊕ Fin (v+1)

private def AddressSlot.choice {v : ℕ} (s : AddressSlot v) (w : ℝ) : AddressChoice v :=
  s.map id (fun i => (i,w))

private def AddressSlot.ofChoice {v : ℕ} (b : AddressChoice v) : AddressSlot v :=
  b.map id Prod.fst

private def AddressSlot.rank {v : ℕ} (b : AddressChoice v) : ℝ :=
  b.elim (fun _ => 0) Prod.snd

private def AddressSlot.canonical {v : ℕ} (s : AddressSlot v) (w : ℝ) : ℝ :=
  s.elim (fun _ => 0) (fun _ => w)

private def AddressSlot.shape {v : ℕ} (s : AddressSlot v) : ReservedAddressShape :=
  s.elim (fun i => .structural i.val) (fun i => .free i.val)

private def AddressSlot.point {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (s : AddressSlot v) (w : ℝ) : TreeAddress v :=
  choiceAddress D T (s.choice w)

private abbrev DistinctPair (k : ℕ) := {ij : Fin k × Fin k // ij.1 ≠ ij.2}

private inductive MoveSlot (v k : ℕ)
  | oldPair (ij : DistinctPair k)
  | oldFresh (i : Fin k) (a : AddressSlot v)
  | separate (a b : AddressSlot v)
  | same (a : AddressSlot v)
  | branch (a : AddressSlot v)
  deriving DecidableEq, Fintype

private def MoveSlot.shape {v k : ℕ} : MoveSlot v k → ReservedMoveShape
  | .oldPair ij => .oldPair ij.val.1.val ij.val.2.val
  | .oldFresh i a => .oldFresh i.val a.shape
  | .separate a b => .separate a.shape b.shape
  | .same a => .same a.shape
  | .branch a => .branch a.shape

private def MoveSlot.left {v k : ℕ} : MoveSlot v k → AddressSlot v
  | .oldPair _ => .inl 0
  | .oldFresh _ a | .separate a _ | .same a | .branch a => a

private def MoveSlot.right {v k : ℕ} : MoveSlot v k → AddressSlot v
  | .separate _ b => b
  | _ => .inl 0

private def MoveSlot.sample {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) : WithinMove v k :=
  match s with
  | .oldPair ij => .oldPair ij.val.1 ij.val.2 ij.property
  | .oldFresh i a => .oldFresh i (a.choice w.1)
  | .separate a b => .separate (a.choice w.1) (b.choice w.2)
  | .same a => .same (a.choice w.1)
  | .branch a => .branch (a.choice w.1) w.2

private def MoveSlot.ofMove {v k : ℕ} : WithinMove v k → MoveSlot v k
  | .oldPair i j h => .oldPair ⟨(i,j), h⟩
  | .oldFresh i a => .oldFresh i (AddressSlot.ofChoice a)
  | .separate a b => .separate (AddressSlot.ofChoice a) (AddressSlot.ofChoice b)
  | .same a => .same (AddressSlot.ofChoice a)
  | .branch a _ => .branch (AddressSlot.ofChoice a)

private def MoveSlot.args {v k : ℕ} : WithinMove v k → ℝ × ℝ
  | .oldPair .. => (0,0)
  | .oldFresh _ a | .same a => (AddressSlot.rank a,0)
  | .separate a b => (AddressSlot.rank a,AddressSlot.rank b)
  | .branch a w => (AddressSlot.rank a,w)

private theorem AddressSlot.choice_ofChoice {v : ℕ} (b : AddressChoice v) :
    (AddressSlot.ofChoice b).choice (AddressSlot.rank b) = b := by
  rcases b with i | ⟨j,w⟩ <;> rfl

private def MoveSlot.canonical {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) : ℝ × ℝ :=
  (s.left.canonical w.1, match s with
    | .branch _ => w.2
    | _ => s.right.canonical w.2)

private theorem AddressSlot.ofChoice_choice {v : ℕ} (s : AddressSlot v) (w : ℝ) :
    AddressSlot.ofChoice (s.choice w) = s := by cases s <;> rfl

private theorem AddressSlot.rank_choice {v : ℕ} (s : AddressSlot v) (w : ℝ) :
    AddressSlot.rank (s.choice w) = s.canonical w := by cases s <;> rfl

private theorem MoveSlot.ofMove_sample {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) :
    MoveSlot.ofMove (s.sample w) = s := by
  cases s <;> simp only [MoveSlot.sample,MoveSlot.ofMove,AddressSlot.ofChoice_choice,Subtype.eta,
    Prod.eta]

private theorem MoveSlot.args_sample {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) :
    MoveSlot.args (s.sample w) = s.canonical w := by
  cases s <;> simp only [MoveSlot.sample,MoveSlot.args,MoveSlot.canonical,MoveSlot.left,
    MoveSlot.right,AddressSlot.rank_choice] <;> rfl

private def MoveSlot.valid {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (s : MoveSlot v k) (w : ℝ × ℝ) : Prop :=
  match s with
  | .oldPair _ => True
  | .oldFresh _ a | .same a => legalChoice D T (a.choice w.1)
  | .separate a b => legalChoice D T (a.choice w.1) ∧ legalChoice D T (b.choice w.2)
  | .branch a => legalChoice D T (a.choice w.1) ∧ w.2 ∈ Ioo 0 (1-D.s) ∧
      (a.point D T w.1).2 < freeQuantile D w.2

private theorem AddressSlot.measurable_point {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (a : AddressSlot F.ref.vertices)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f) {w : I' → ℝ} (hw : Measurable w) :
    Measurable (fun p => (a.point D (F.history (f p)).skeleton (w p)).2) := by
  cases a with
  | inl i => exact (F.measurable_relevel (F.ref.skeleton.level i)).comp hf
  | inr i => exact (QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hw

private theorem AddressSlot.measurableSet_legal {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (a : AddressSlot F.ref.vertices)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f) {w : I' → ℝ} (hw : Measurable w) :
    MeasurableSet {p | legalChoice D (F.history (f p)).skeleton (a.choice (w p))} := by
  cases a with
  | inl => exact MeasurableSet.univ
  | inr i =>
    let u := (F.measurable_relevel (F.ref.skeleton.level i)).comp hf
    let l := (F.measurable_relevel (F.ref.skeleton.level (F.ref.skeleton.parent i))).comp hf
    let z := (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hw
    exact (hw measurableSet_Ioo).inter ((measurableSet_eq_fun z u).union
      ((measurableSet_lt (measurable_subtype_coe.comp l) (measurable_subtype_coe.comp z)).inter
        (measurableSet_lt (measurable_subtype_coe.comp z) (measurable_subtype_coe.comp u))))

private theorem MoveSlot.measurableSet_valid {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f)
    {w : I' → ℝ × ℝ} (hw : Measurable w) :
    MeasurableSet {p | s.valid D (F.history (f p)).skeleton (w p)} := by
  cases s with
  | oldPair => exact MeasurableSet.univ
  | oldFresh _ a | same a => exact a.measurableSet_legal D F hf hw.fst
  | separate a b =>
    exact (a.measurableSet_legal D F hf hw.fst).inter (b.measurableSet_legal D F hf hw.snd)
  | branch a =>
    exact (a.measurableSet_legal D F hf hw.fst).inter
      ((hw.snd measurableSet_Ioo).inter (measurableSet_lt (measurable_subtype_coe.comp (a.measurable_point D F hf hw.fst))
        (measurable_subtype_coe.comp ((QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hw.snd))))

private theorem AddressSlot.measurable_coefficient {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (a : AddressSlot F.ref.vertices)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f) {w : I' → ℝ} (hw : Measurable w) :
    Measurable (fun p => addressCoefficient D (F.history (f p)).skeleton (a.choice (w p))) := by
  cases a with
  | inl i =>
    have eq (p : I') : addressCoefficient D (F.history (f p)).skeleton
        (AddressSlot.choice (.inl i) (w p)) =
        ((outgoingCount F.ref.skeleton i : ℝ)-1) *
          cdf D (F.relevel (f p) (F.ref.skeleton.level i)) := by
      unfold addressCoefficient
      rw [ite_eq_left (show legalChoice D (F.history (f p)).skeleton
        (AddressSlot.choice (.inl i) (w p)) from True.intro)]
      rfl
    simp_rw [eq]
    exact ((Paper.parisiCDF_measurable _).comp (measurable_subtype_coe.comp
      ((F.measurable_relevel _).comp hf))).const_mul _
  | inr i =>
    exact measurable_const.ite (AddressSlot.measurableSet_legal D F (.inr i) hf hw) measurable_const

private theorem MoveSlot.measurable_coefficient {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f)
    {w : I' → ℝ × ℝ} (hw : Measurable w) :
    Measurable (fun p => (s.sample (w p)).coefficient D (F.history (f p)).skeleton) := by
  cases s with
  | oldPair => exact measurable_const
  | oldFresh _ a => exact (a.measurable_coefficient D F hf hw.fst).const_mul _
  | separate a b =>
    exact (a.measurable_coefficient D F hf hw.fst).mul
      (b.measurable_coefficient D F hf hw.snd)
  | same a =>
    exact ((Paper.parisiCDF_measurable _).comp (measurable_subtype_coe.comp
      (a.measurable_point D F hf hw.fst))).mul (a.measurable_coefficient D F hf hw.fst)
  | branch a =>
    exact (a.measurable_coefficient D F hf hw.fst).ite
      ((hw.snd measurableSet_Ioo).inter (measurableSet_lt (measurable_subtype_coe.comp (a.measurable_point D F hf hw.fst))
        (measurable_subtype_coe.comp ((QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hw.snd)))) measurable_const

private abbrev Landmarks (v : ℕ) := Fin (v+1) ⊕ Fin 5
private abbrev MovePattern (v : ℕ) := Bool × (Landmarks v → Landmarks v → Bool)

private def MoveSlot.landmarks {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : Landmarks F.ref.vertices → Level :=
  Sum.elim (F.history p.1).skeleton.level
    (![0, (s.left.point D (F.history p.1).skeleton p.2.1).2,
      (s.right.point D (F.history p.1).skeleton p.2.2).2, freeQuantile D p.2.2, 1])

private theorem MoveSlot.measurable_landmark {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (j : Landmarks F.ref.vertices) : Measurable (fun p => s.landmarks D F p j) := by
  rcases j with i | i
  · exact (F.measurable_relevel _).comp measurable_fst
  · fin_cases i
    · exact measurable_const
    · exact s.left.measurable_point D F measurable_fst measurable_snd.fst
    · exact s.right.measurable_point D F measurable_fst measurable_snd.snd
    · exact (QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp measurable_snd.snd
    · exact measurable_const

private def MoveSlot.pattern {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : MovePattern F.ref.vertices :=
  (decide (s.valid D (F.history p.1).skeleton p.2),
    fun i j => decide (s.landmarks D F p i ≤ s.landmarks D F p j))

private theorem measurable_decide {I : Type} [MeasurableSpace I] {Q : I → Prop}
    [∀ p, Decidable (Q p)] (h : MeasurableSet {p | Q p}) :
    Measurable (fun p => decide (Q p)) := by
  have he : (fun p => decide (Q p)) = (fun p => if Q p then true else false) := by
    funext p
    by_cases hp : Q p <;> simp [hp]
  rw [he]
  exact measurable_const.ite h measurable_const

private theorem MoveSlot.measurable_pattern {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k) :
    Measurable (s.pattern D F) :=
  (measurable_decide (s.measurableSet_valid D F measurable_fst measurable_snd)).prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      measurable_decide (measurableSet_le (s.measurable_landmark D F i)
        (s.measurable_landmark D F j)))

private abbrev Patterns {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k) :=
  Set.range (s.pattern D F)

private abbrev PatternFiber {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (c : Patterns D F s) := {p : I × (ℝ × ℝ) // s.pattern D F p = c.val}

private def pointPattern {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k) (p : I × (ℝ × ℝ)) :
    Patterns D F s := ⟨s.pattern D F p,p,rfl⟩

private structure MoveCell {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (c : Patterns D F s) where
  ref : PatternFiber c
  template : AddressedAppend (F.history ref.val.1)
  relevel : PatternFiber c → Level ≃o Level
  measured : ∀ t, Measurable (fun p => relevel p t)
  landmarks : ∀ p j, relevel p (s.landmarks D F ref.val j) = s.landmarks D F p.val j

private def stepRank {I : Type} [MeasurableSpace I] {k : ℕ} (F : HistoryFamily I k)
    (p : I × (ℝ × ℝ)) (n : ℕ) : ℝ :=
  if n = F.ref.nextMark then p.2.1 else if n = F.ref.nextMark + 1 then p.2.2 else F.ranks p.1 n

private abbrev MoveCell.output {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    {c : Patterns D F s} (C : MoveCell c) : HistoryFamily (PatternFiber c) C.template.arity :=
  ⟨C.template.after,C.relevel,C.measured,fun p => stepRank F p.val⟩

private abbrev MoveCell.append {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    {c : Patterns D F s} (C : MoveCell c) (p : PatternFiber c) : AddressedAppend (F.history p.val.1) :=
  shiftAppend C.template (C.relevel p) (fun i => C.landmarks p (.inl i)) (stepRank F p.val)

private theorem sameDecision (p q : Prop) [Decidable p] [Decidable q]
    (h : decide p = decide q) : p ↔ q := by
  apply Iff.of_eq
  simpa only [Bool.decide_iff] using congrArg (fun b : Bool => b = true) h

private def cellOf {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} (choices : SourceChoices D) {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (c : Patterns D F s) : MoveCell c := by
  let q : PatternFiber c := ⟨c.property.choose,c.property.choose_spec⟩
  let f := s.landmarks D F q.val
  let g := fun p : PatternFiber c => s.landmarks D F p.val
  have hg : ∀ i, Measurable (fun p : PatternFiber c => g p i) :=
    fun i => (s.measurable_landmark D F i).comp measurable_subtype_coe
  have ho (p : PatternFiber c) (i j : Landmarks F.ref.vertices) : f i ≤ f j ↔ g p i ≤ g p j :=
    sameDecision _ _ (congrArg (fun key : MovePattern F.ref.vertices => key.2 i j)
      (q.property.trans p.property.symm))
  let e := interpolateLevels f g hg ho (.inr 0) (.inr 4) rfl rfl (fun _ => rfl) (fun _ => rfl)
  exact ⟨q,(s.sample q.val.2).apply (H := F.history q.val.1) (choices k (F.history q.val.1)),e.choose,e.choose_spec.2,e.choose_spec.1⟩

private def MoveSlot.geometry {v k : ℕ} {H : HistoryTree k}
    (s : MoveSlot v k) (B : AddressedAppend H) (a b : TreeAddress H.vertices) (t : Level)
    (i j : Fin (B.after.vertices+1)) : Prop :=
  match s with
  | .oldPair ij => B.first = B.keep.spin ij.val.1 ∧ B.second = B.keep.spin ij.val.2 ∧
      OnlyAppendVertices B [] []
  | .oldFresh old _ => Located B a i ∧ B.first = B.keep.spin old ∧ FreshExit B i B.second ∧
      OnlyAppendVertices B [a] [B.after.skeleton.terminal B.second]
  | .separate .. => Located B a i ∧ Located B b j ∧ FreshExit B i B.first ∧ FreshExit B j B.second ∧
      DistinctExitFields B i j ∧
      OnlyAppendVertices B [a,b] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]
  | .same _ => Located B a i ∧ FreshExit B i B.first ∧ FreshExit B i B.second ∧
      DistinctExitFields B i i ∧
      OnlyAppendVertices B [a] [B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]
  | .branch _ => Located B a i ∧ OutsideOld B j ∧ B.after.skeleton.level j = t ∧ j ≠ 0 ∧
      B.after.skeleton.parent j = i ∧ FreshExit B j B.first ∧ FreshExit B j B.second ∧
      DistinctExitFields B j j ∧
      OnlyAppendVertices B [a] [j,B.after.skeleton.terminal B.first,B.after.skeleton.terminal B.second]

private def MoveSlot.marks {v k v' : ℕ} (s : MoveSlot v k) (n : ℕ)
    (w : ℝ × ℝ) (i j : Fin (v'+1)) : List (HistoryMark v') :=
  match s with
  | .oldPair _ => []
  | .oldFresh _ a | .same a => newChoiceMark n i (a.choice w.1)
  | .separate a b => newChoiceMark n i (a.choice w.1) ++ newChoiceMark (n+1) j (b.choice w.2)
  | .branch a => newChoiceMark n i (a.choice w.1) ++ [⟨n+1,some w.2,j⟩]

private theorem MoveSlot.geometry_of_canonical {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (geom : CanonicalAppendGeometry A) (s : MoveSlot H.vertices k)
    (w : ℝ × ℝ) (h : s.valid D H.skeleton w) :
    let B := (s.sample w).apply A
    ∃ i j, s.geometry B (s.left.point D H.skeleton w.1) (s.right.point D H.skeleton w.2)
      (freeQuantile D w.2) i j ∧ AppendMarks B (s.marks H.nextMark w i j) := by
  cases s with
  | oldPair ij =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := geom.1 _ _ ij.property
    exact ⟨0,0,⟨h₁,h₂,h₃⟩,h₄⟩
  | oldFresh old a =>
    obtain ⟨i,h₁,h₂,h₃,h₄,h₅⟩ := geom.2.1 old (a.choice w.1) h
    exact ⟨i,0,⟨h₁,h₂,h₃,h₄⟩,h₅⟩
  | separate a b =>
    obtain ⟨i,j,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := geom.2.2.1 (a.choice w.1) (b.choice w.2) h.1 h.2
    exact ⟨i,j,⟨h₁,h₂,h₃,h₄,h₅,h₆⟩,h₇⟩
  | same a =>
    obtain ⟨i,h₁,h₂,h₃,h₄,h₅,h₆⟩ := geom.2.2.2.1 (a.choice w.1) h
    exact ⟨i,0,⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩
  | branch a =>
    obtain ⟨i,j,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ :=
      geom.2.2.2.2.1 (a.choice w.1) w.2 h.1 h.2.1 h.2.2
    exact ⟨i,j,⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩,h₁₀⟩

private theorem MoveSlot.shift_geometry {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} {x₀ x : I} {B : AddressedAppend (F.history x₀)}
    (s : MoveSlot F.ref.vertices k) {a b : TreeAddress F.ref.vertices} {t : Level}
    {i j : Fin (B.after.vertices+1)} (h : s.geometry B a b t i j) (e : Level ≃o Level)
    (fixed : ∀ i, e ((F.history x₀).skeleton.level i) = (F.history x).skeleton.level i) (ranks : ℕ → ℝ) :
    s.geometry (shiftAppend B e fixed ranks) (timePoint e a) (timePoint e b) (e t) i j := by
  cases s with
  | oldPair ij =>
    exact ⟨h.1,h.2.1,shiftOnly B e fixed ranks h.2.2⟩
  | oldFresh old _ =>
    obtain ⟨ha,hs,hf,ho⟩ := h
    exact ⟨shiftLocated B e fixed ranks ha,hs,shiftExit B e fixed ranks hf,shiftOnly B e fixed ranks ho⟩
  | separate =>
    obtain ⟨ha,hb,hf,hs,hd,ho⟩ := h
    exact ⟨shiftLocated B e fixed ranks ha,shiftLocated B e fixed ranks hb,shiftExit B e fixed ranks hf,
      shiftExit B e fixed ranks hs,shiftDistinct B e fixed ranks hd,shiftOnly B e fixed ranks ho⟩
  | same =>
    obtain ⟨ha,hf,hs,hd,ho⟩ := h
    exact ⟨shiftLocated B e fixed ranks ha,shiftExit B e fixed ranks hf,shiftExit B e fixed ranks hs,
      shiftDistinct B e fixed ranks hd,shiftOnly B e fixed ranks ho⟩
  | branch =>
    obtain ⟨ha,hx,hl,hz,hp,hf,hs,hd,ho⟩ := h
    exact ⟨shiftLocated B e fixed ranks ha,shiftOutside B e fixed ranks hx,congrArg e hl,hz,hp,
      shiftExit B e fixed ranks hf,shiftExit B e fixed ranks hs,shiftDistinct B e fixed ranks hd,
      shiftOnly B e fixed ranks ho⟩

private theorem AddressSlot.shift_newMark {v v' : ℕ} (a : AddressSlot v) (n : ℕ)
    (i : Fin (v'+1)) (w₀ w : ℝ) (ranks : ℕ → ℝ) (h : ranks n = w) :
    (newChoiceMark n i (a.choice w₀)).map (shiftMark ranks) = newChoiceMark n i (a.choice w) := by
  cases a <;> simp [AddressSlot.choice,newChoiceMark,shiftMark,h]

private theorem MoveSlot.shift_marks {v k v' : ℕ} (s : MoveSlot v k) (n : ℕ)
    (i j : Fin (v'+1)) (w₀ w : ℝ × ℝ) (ranks : ℕ → ℝ) (h₁ : ranks n = w.1)
    (h₂ : ranks (n+1) = w.2) :
    (s.marks n w₀ i j).map (shiftMark ranks) = s.marks n w i j := by
  cases s <;> simp [MoveSlot.marks,AddressSlot.shift_newMark,shiftMark,h₁,h₂]

private theorem AddressSlot.shift_point {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} {x₀ x : I} {D : Trial} (a : AddressSlot F.ref.vertices)
    {w₀ w : ℝ} (e : Level ≃o Level)
    (h : e ((a.point D (F.history x₀).skeleton w₀).2) = (a.point D (F.history x).skeleton w).2) :
    timePoint e (a.point D (F.history x₀).skeleton w₀) = a.point D (F.history x).skeleton w := by
  exact Prod.ext (by cases a <;> rfl) h

private abbrev AllGeometry {D : Trial} (choices : SourceChoices D) :=
  ∀ k (H : HistoryTree k), CanonicalAppendGeometry (choices k H)

private theorem MoveCell.geometry {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (choices : SourceChoices D) (g : AllGeometry choices) (c : Patterns D F s)
    (p : PatternFiber c) (h : s.valid D (F.history p.val.1).skeleton p.val.2) :
    let C := cellOf choices c
    let B := C.append p
    let H := F.history p.val.1
    ∃ i j, s.geometry B (s.left.point D H.skeleton p.val.2.1)
      (s.right.point D H.skeleton p.val.2.2) (freeQuantile D p.val.2.2) i j ∧
      AppendMarks B (s.marks H.nextMark p.val.2 i j) := by
  let C := cellOf choices c
  let B := C.template
  let e := C.relevel p
  have href : s.valid D (F.history C.ref.val.1).skeleton C.ref.val.2 :=
    (sameDecision _ _ (congrArg Prod.fst (C.ref.property.trans p.property.symm))).mpr h
  let g₀ := s.geometry_of_canonical (g k (F.history C.ref.val.1)) C.ref.val.2 href
  obtain ⟨i,j,hg,hm⟩ := g₀
  have fixed (i : Fin (F.ref.vertices+1)) := C.landmarks p (.inl i)
  have ha := AddressSlot.shift_point (F := F) (D := D) s.left e (C.landmarks p (.inr 1))
  have hb := AddressSlot.shift_point (F := F) (D := D) s.right e (C.landmarks p (.inr 2))
  have ht : e (freeQuantile D C.ref.val.2.2) = freeQuantile D p.val.2.2 :=
    C.landmarks p (.inr 3)
  refine ⟨i,j,?_,?_⟩
  · have out := s.shift_geometry (F := F) (x₀ := C.ref.val.1) (x := p.val.1)
      (B := B) hg e fixed (stepRank F p.val)
    rw [ha,hb,ht] at out
    exact out
  · exact shiftMarks (F := F) B e fixed (stepRank F p.val) hm
      (fun n hn => by
        have h₁ : n ≠ F.ref.nextMark := Nat.ne_of_lt hn
        have h₂ : n ≠ F.ref.nextMark + 1 := by omega
        simp [stepRank,h₁,h₂])
      (s.shift_marks _ i j _ _ _ (by simp [stepRank]) (by simp [stepRank]))

private abbrev step {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : AddressedAppend (F.history p.1) :=
  (cellOf choices (pointPattern D F s p)).append ⟨p,rfl⟩

private def sourceAt {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (x : I) :
    AddressedSource D (F.history x) where
  oldPair i j hj := step choices F (.oldPair ⟨(i,j),hj⟩) (x,0,0)
  oldFresh i a := step choices F (.oldFresh i (AddressSlot.ofChoice a)) (x,AddressSlot.rank a,0)
  separate a b := step choices F (.separate (AddressSlot.ofChoice a) (AddressSlot.ofChoice b))
    (x,AddressSlot.rank a,AddressSlot.rank b)
  same a := step choices F (.same (AddressSlot.ofChoice a)) (x,AddressSlot.rank a,0)
  branch a w := step choices F (.branch (AddressSlot.ofChoice a)) (x,AddressSlot.rank a,w)
  independent := (choices k (F.history x)).independent

private theorem sourceAt_apply {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (x : I) (u : WithinMove F.ref.vertices k) :
    u.apply (H := F.history x) (sourceAt choices F x) =
      step choices F (MoveSlot.ofMove u) (x,MoveSlot.args u) := by
  cases u <;> rfl

private theorem sourceAt_geometry {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (g : AllGeometry choices) (F : HistoryFamily I k) (x : I) :
    CanonicalAppendGeometry (sourceAt choices F x) := by
  have valid (s : MoveSlot F.ref.vertices k) (w : ℝ × ℝ)
      (h : s.valid D (F.history x).skeleton w) :=
    MoveCell.geometry choices g (pointPattern D F s (x,w)) ⟨(x,w),rfl⟩ h
  refine ⟨?_,?_,?_,?_,?_,(g k (F.history x)).2.2.2.2.2⟩
  · intro i j hij
    obtain ⟨_,_,h₁,h₂⟩ := valid (.oldPair ⟨(i,j),hij⟩) (0,0) trivial
    exact ⟨h₁.1,h₁.2.1,h₁.2.2,h₂⟩
  · intro i a ha
    let s : MoveSlot F.ref.vertices k := .oldFresh i (AddressSlot.ofChoice a)
    have h₀ : s.valid D (F.history x).skeleton (AddressSlot.rank a,0) := by
      simpa [s,MoveSlot.valid,AddressSlot.choice_ofChoice] using ha
    obtain ⟨v,_,h₁,h₂⟩ := valid s (AddressSlot.rank a,0) h₀
    refine ⟨v,?_⟩
    exact ⟨by simpa [sourceAt,s,MoveSlot.left,AddressSlot.point,AddressSlot.choice_ofChoice] using h₁.1,
      h₁.2.1,h₁.2.2.1,
      by simpa [sourceAt,s,MoveSlot.left,AddressSlot.point,AddressSlot.choice_ofChoice] using h₁.2.2.2,
      by simpa [sourceAt,s,MoveSlot.marks,AddressSlot.choice_ofChoice] using h₂⟩
  · intro a b ha hb
    let s : MoveSlot F.ref.vertices k := .separate (AddressSlot.ofChoice a) (AddressSlot.ofChoice b)
    have h₀ : s.valid D (F.history x).skeleton (AddressSlot.rank a,AddressSlot.rank b) := by
      simpa [s,MoveSlot.valid,AddressSlot.choice_ofChoice] using And.intro ha hb
    obtain ⟨v,w,h₁,h₂⟩ := valid s (AddressSlot.rank a,AddressSlot.rank b) h₀
    rcases h₁ with ⟨hv,hw,hf,hs,hd,ho⟩
    refine ⟨v,w,?_,?_,hf,hs,hd,?_,?_⟩
    · simpa [sourceAt,s,MoveSlot.left,AddressSlot.point,AddressSlot.choice_ofChoice] using hv
    · simpa [sourceAt,s,MoveSlot.right,AddressSlot.point,AddressSlot.choice_ofChoice] using hw
    · simpa [sourceAt,s,MoveSlot.left,MoveSlot.right,AddressSlot.point,AddressSlot.choice_ofChoice] using ho
    · simpa only [s,MoveSlot.marks,AddressSlot.choice_ofChoice] using! h₂
  · intro a ha
    let s : MoveSlot F.ref.vertices k := .same (AddressSlot.ofChoice a)
    have h₀ : s.valid D (F.history x).skeleton (AddressSlot.rank a,0) := by
      simpa [s,MoveSlot.valid,AddressSlot.choice_ofChoice] using ha
    obtain ⟨v,_,h₁,h₂⟩ := valid s (AddressSlot.rank a,0) h₀
    rcases h₁ with ⟨hv,hf,hs,hd,ho⟩
    refine ⟨v,?_,hf,hs,hd,?_,?_⟩
    · simpa [sourceAt,s,MoveSlot.left,AddressSlot.point,AddressSlot.choice_ofChoice] using hv
    · simpa [sourceAt,s,MoveSlot.left,AddressSlot.point,AddressSlot.choice_ofChoice] using ho
    · simpa only [s,MoveSlot.marks,AddressSlot.choice_ofChoice] using! h₂
  · intro a w ha hw hl
    let s : MoveSlot F.ref.vertices k := .branch (AddressSlot.ofChoice a)
    have eq : (AddressSlot.ofChoice a).point D (F.history x).skeleton
        (AddressSlot.rank a) = choiceAddress D (F.history x).skeleton a := by
      rw [AddressSlot.point,AddressSlot.choice_ofChoice]
    have h₀ : s.valid D (F.history x).skeleton (AddressSlot.rank a,w) := by
      exact ⟨by change legalChoice D _ ((AddressSlot.ofChoice a).choice (AddressSlot.rank a))
                rwa [AddressSlot.choice_ofChoice],
        hw,by change ((AddressSlot.ofChoice a).point D _ (AddressSlot.rank a)).2 < _
              rwa [eq]⟩
    obtain ⟨v,j,h₁,h₂⟩ := valid s (AddressSlot.rank a,w) h₀
    rcases h₁ with ⟨hv,hx,hl',hn,hp,hf,hs,hd,ho⟩
    refine ⟨v,j,?_,hx,hl',hn,hp,hf,hs,hd,?_,?_⟩
    · simpa [sourceAt,s,MoveSlot.left,AddressSlot.point,AddressSlot.choice_ofChoice] using hv
    · simpa [sourceAt,s,MoveSlot.left,AddressSlot.point,AddressSlot.choice_ofChoice] using ho
    · simpa only [s,MoveSlot.marks,AddressSlot.choice_ofChoice] using! h₂

private abbrev phaseCell {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) := cellOf choices (pointPattern D F s p)

private structure SourceStage (D : Trial) {k : ℕ} (H : HistoryTree k) where
  appended : AddressedAppend H
  source : AddressedSource D appended.after

private def stageAt {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : SourceStage D (F.history p.1) :=
  let C := phaseCell choices F s p
  ⟨C.append ⟨p,rfl⟩,sourceAt choices C.output ⟨p,rfl⟩⟩

private def stageMove {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (x : I) (u : WithinMove F.ref.vertices k) :=
  stageAt choices F (MoveSlot.ofMove u) (x,MoveSlot.args u)

private theorem geometry_transport {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A B : AddressedAppend H} (e : A = B) (S : AddressedSource D A.after)
    (g : CanonicalAppendGeometry S) :
    CanonicalAppendGeometry (e ▸ S : AddressedSource D B.after) := by
  cases e
  exact g

private def pipeline {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (g : AllGeometry choices) (F : HistoryFamily I k) (x : I) :
    ConnectedAppends D k where
  base := F.history x
  first := sourceAt choices F x
  firstGeometry := sourceAt_geometry choices g F x
  second u := (sourceAt_apply choices F x u).symm ▸ (stageMove choices F x u).source
  secondGeometry u := geometry_transport (sourceAt_apply choices F x u).symm _
    (sourceAt_geometry choices g
      (phaseCell choices F (MoveSlot.ofMove u) (x,MoveSlot.args u)).output ⟨(x,MoveSlot.args u),rfl⟩)

private theorem sourceAt_sample {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (choices : SourceChoices D) (c : Patterns D F s) (p : PatternFiber c)
    (hw : s.canonical p.val.2 = p.val.2) :
    (s.sample p.val.2).apply (H := F.history p.val.1) (sourceAt choices F p.val.1) =
      (cellOf choices c).append p := by

  rcases p with ⟨p,hp⟩
  have hc : c = pointPattern D F s p := Subtype.ext hp.symm
  subst c
  change s.canonical p.2 = p.2 at hw
  rw [sourceAt_apply,MoveSlot.ofMove_sample,MoveSlot.args_sample,hw]

private theorem pipeline_sample_second {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (choices : SourceChoices D) (g : AllGeometry choices) (c : Patterns D F s)
    (p : PatternFiber c) (hw : s.canonical p.val.2 = p.val.2) :
    HEq ((pipeline choices g F p.val.1).second (s.sample p.val.2))
      (sourceAt choices (cellOf choices c).output p) := by

  rcases p with ⟨p,hp⟩
  have hc : c = pointPattern D F s p := Subtype.ext hp.symm
  subst c
  change s.canonical p.2 = p.2 at hw
  refine (eqRec_heq (φ := fun A : AddressedAppend (F.history p.1) => AddressedSource D A.after)
    (sourceAt_apply choices F p.1 (s.sample p.2)).symm
    (stageMove choices F p.1 (s.sample p.2)).source).trans ?_
  change HEq (stageMove choices F p.1 (s.sample p.2)).source (stageAt choices F s p).source
  have he : stageMove choices F p.1 (s.sample p.2) = stageAt choices F s p := by
    rw [stageMove,MoveSlot.ofMove_sample,MoveSlot.args_sample,hw]
  exact Eq.recOn (motive := fun S _ => HEq (stageMove choices F p.1 (s.sample p.2)).source S.source)
    he HEq.rfl

private def ReservedAddressShape.params (a : ReservedAddressShape) (ranks : List ℝ) : ℝ :=
  match a with
  | .structural _ => 0
  | .free _ => ranks.head?.getD 0

private def ReservedMoveShape.params (s : ReservedMoveShape) (ranks : List ℝ) : ℝ × ℝ :=
  match s with
  | .oldPair .. => (0,0)
  | .oldFresh _ a | .same a => (a.params ranks,0)
  | .separate a b => (a.params ranks,b.params (ranks.drop a.rankCount))
  | .branch a => (a.params ranks,(ranks.drop a.rankCount).head?.getD 0)

private theorem AddressSlot.read_shape {v : ℕ} (a : AddressSlot v) (xs : List ℝ)
    (h : a.shape.rankCount ≤ xs.length) :
    a.shape.read xs = some (a.choice (a.shape.params xs)) := by
  cases a with
  | inl i => simp [AddressSlot.shape,AddressSlot.choice,ReservedAddressShape.read,i.isLt]
  | inr i =>
    cases xs with
    | nil => simp [AddressSlot.shape,ReservedAddressShape.rankCount] at h
    | cons w xs =>
      simp [AddressSlot.shape,AddressSlot.choice,ReservedAddressShape.read,ReservedAddressShape.params,i.isLt]

private theorem MoveSlot.read_shape {v k : ℕ} (s : MoveSlot v k) (xs : List ℝ)
    (h : s.shape.rankCount ≤ xs.length) :
    s.shape.read xs = some (s.sample (s.shape.params xs)) := by
  cases s with
  | oldPair ij =>
    simp [MoveSlot.shape,ReservedMoveShape.read,MoveSlot.sample,
      ij.val.1.isLt,ij.val.2.isLt,ij.property]
  | oldFresh i a =>
    have ha : a.shape.rankCount ≤ xs.length := h
    simp [MoveSlot.shape,ReservedMoveShape.read,MoveSlot.sample,
      ReservedMoveShape.params,i.isLt,a.read_shape xs ha]
  | separate a b =>
    have h' : a.shape.rankCount + b.shape.rankCount ≤ xs.length := h
    have ha : a.shape.rankCount ≤ xs.length := by omega
    have hb : b.shape.rankCount ≤ (xs.drop a.shape.rankCount).length := by
      rw [List.length_drop]
      omega
    simp [MoveSlot.shape,ReservedMoveShape.read,MoveSlot.sample,ReservedMoveShape.params,
      a.read_shape xs ha,b.read_shape _ hb]
  | same a =>
    have ha : a.shape.rankCount ≤ xs.length := h
    simp [MoveSlot.shape,ReservedMoveShape.read,MoveSlot.sample,
      ReservedMoveShape.params,a.read_shape xs ha]
  | branch a =>
    have h' : a.shape.rankCount+1 ≤ xs.length := h
    have ha : a.shape.rankCount ≤ xs.length := by omega
    have hb : 0 < (xs.drop a.shape.rankCount).length := by
      rw [List.length_drop]
      omega
    generalize he : xs.drop a.shape.rankCount = tail at *
    cases tail with
    | nil => simp at hb
    | cons w ws =>
      simp [MoveSlot.shape,ReservedMoveShape.read,MoveSlot.sample,ReservedMoveShape.params,
        a.read_shape xs ha,he]

private theorem AddressSlot.shape_of_read {v : ℕ} (a : ReservedAddressShape) (xs : List ℝ)
    {b : AddressChoice v} (h : a.read xs = some b) : (AddressSlot.ofChoice b).shape = a := by
  cases a with
  | structural i =>
    by_cases hi : i < v+1
    · have he : some (Sum.inl (⟨i,hi⟩ : Fin (v+1))) = some b := by
        simpa only [ReservedAddressShape.read,dite_eq_left hi] using h
      cases Option.some.inj he
      rfl
    · simp [ReservedAddressShape.read,hi] at h
  | free i =>
    by_cases hi : i < v+1
    · cases xs with
      | nil => simp [ReservedAddressShape.read,hi] at h
      | cons w ws =>
        have he : some (Sum.inr ((⟨i,hi⟩ : Fin (v+1)),w)) = some b := by
          simpa only [ReservedAddressShape.read,dite_eq_left hi,List.head?_cons,Option.map_some] using h
        cases Option.some.inj he
        rfl
    · simp [ReservedAddressShape.read,hi] at h

private theorem MoveSlot.shape_of_read {v k : ℕ} (shape : ReservedMoveShape) (xs : List ℝ)
    {u : WithinMove v k} (h : shape.read xs = some u) : (MoveSlot.ofMove u).shape = shape := by
  cases shape with
  | oldPair i j =>
    by_cases hi : i < k
    · by_cases hj : j < k
      · by_cases he : (⟨i,hi⟩ : Fin k) = ⟨j,hj⟩
        · simp [ReservedMoveShape.read,hi,hj,he] at h
        · simp [ReservedMoveShape.read,hi,hj,he] at h
          subst u
          rfl
      · simp [ReservedMoveShape.read,hi,hj] at h
    · simp [ReservedMoveShape.read,hi] at h
  | oldFresh i a =>
    by_cases hi : i < k
    · cases hb : a.read (v := v) xs with
      | none => simp [ReservedMoveShape.read,hi,hb] at h
      | some b =>
        simp [ReservedMoveShape.read,hi,hb] at h
        subst u
        simp [MoveSlot.ofMove,MoveSlot.shape,AddressSlot.shape_of_read _ _ hb]
    · simp [ReservedMoveShape.read,hi] at h
  | separate a b =>
    cases ha : a.read (v := v) xs with
    | none => simp [ReservedMoveShape.read,ha] at h
    | some c =>
      cases hb : b.read (v := v) (xs.drop a.rankCount) with
      | none => simp [ReservedMoveShape.read,ha,hb] at h
      | some d =>
        simp [ReservedMoveShape.read,ha,hb] at h
        subst u
        simp [MoveSlot.ofMove,MoveSlot.shape,AddressSlot.shape_of_read _ _ ha,
          AddressSlot.shape_of_read _ _ hb]
  | same a =>
    cases ha : a.read (v := v) xs with
    | none => simp [ReservedMoveShape.read,ha] at h
    | some b =>
      simp [ReservedMoveShape.read,ha] at h
      subst u
      simp [MoveSlot.ofMove,MoveSlot.shape,AddressSlot.shape_of_read _ _ ha]
  | branch a =>
    cases ha : a.read (v := v) xs with
    | none => simp [ReservedMoveShape.read,ha] at h
    | some b =>
      cases hb : (xs.drop a.rankCount).head? with
      | none => simp [ReservedMoveShape.read,ha,hb] at h
      | some w =>
        simp [ReservedMoveShape.read,ha,hb] at h
        subst u
        simp [MoveSlot.ofMove,MoveSlot.shape,AddressSlot.shape_of_read _ _ ha]

private theorem AddressSlot.canonical_params {v : ℕ} (a : AddressSlot v) (xs : List ℝ) :
    a.canonical (a.shape.params xs) = a.shape.params xs := by cases a <;> rfl

private theorem MoveSlot.canonical_params {v k : ℕ} (s : MoveSlot v k) (xs : List ℝ) :
    s.canonical (s.shape.params xs) = s.shape.params xs := by
  cases s <;> simp [MoveSlot.canonical, MoveSlot.left, MoveSlot.right, MoveSlot.shape,
    ReservedMoveShape.params,AddressSlot.canonical_params] <;> rfl

private theorem measurable_getRank {I : Type} [MeasurableSpace I] {n : ℕ}
    {ranks : I → Fin n → ℝ} (h : ∀ j, Measurable (fun x => ranks x j))
    (offset j : ℕ) : Measurable (fun x => ((List.ofFn (ranks x)).drop offset)[j]?.getD 0) := by
  by_cases hj : offset + j < n
  · simpa [List.getElem?_drop,List.getElem?_ofFn,hj,Nat.add_comm] using h ⟨offset+j,hj⟩
  · simp [List.getElem?_drop,hj]

private theorem ReservedAddressShape.measurable_params {I : Type} [MeasurableSpace I] {n : ℕ}
    {ranks : I → Fin n → ℝ} (h : ∀ j, Measurable (fun x => ranks x j))
    (a : ReservedAddressShape) (offset : ℕ) :
    Measurable (fun x => a.params ((List.ofFn (ranks x)).drop offset)) := by
  cases a with
  | structural => exact measurable_const
  | free =>
    simpa only [ReservedAddressShape.params,List.head?_eq_getElem?] using measurable_getRank h offset 0

private theorem ReservedMoveShape.measurable_params {I : Type} [MeasurableSpace I] {n : ℕ}
    {ranks : I → Fin n → ℝ} (h : ∀ j, Measurable (fun x => ranks x j))
    (s : ReservedMoveShape) (offset : ℕ) :
    Measurable (fun x => s.params ((List.ofFn (ranks x)).drop offset)) := by
  cases s with
  | oldPair => exact measurable_const
  | oldFresh _ a | same a => exact (a.measurable_params h offset).prodMk measurable_const
  | separate a b =>
    simpa only [ReservedMoveShape.params,List.drop_drop] using
      (a.measurable_params h offset).prodMk (b.measurable_params h (offset+a.rankCount))
  | branch a =>
    simpa only [ReservedMoveShape.params,List.drop_drop,List.head?_eq_getElem?] using
      (a.measurable_params h offset).prodMk (measurable_getRank h (offset+a.rankCount) 0)

private abbrev Exterior := ↥reservedClassExteriorV5

private def referenceEarly : Level := ⟨1/3,by constructor <;> norm_num⟩
private def referenceLate : Level := ⟨2/3,by constructor <;> norm_num⟩
private theorem referenceEarly_pos : 0 < referenceEarly := by
  change (0 : ℝ) < 1/3
  norm_num
private theorem reference_order : referenceEarly < referenceLate := by
  change (1/3 : ℝ) < 2/3
  norm_num
private theorem referenceLate_lt : referenceLate < 1 := by
  change (2/3 : ℝ) < 1
  norm_num

private abbrev strictRef :=
  ProtectedGenealogy.strictHistory protectedLabels referenceEarly_pos reference_order referenceLate_lt

private abbrev tiedRef :=
  ProtectedGenealogy.tiedHistory protectedLabels referenceEarly_pos (reference_order.trans referenceLate_lt)

private def strictAnchors (p q : Level) : Fin 4 → Level := ![0,q,p,1]
private def tiedAnchors (q : Level) : Fin 3 → Level := ![0,q,1]

private theorem strictAnchors_mono {p q : Level} (h₀ : 0 < q) (h₁ : q < p) (h₂ : p < 1) :
    StrictMono (strictAnchors p q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [strictAnchors] at hij ⊢ <;> order

private theorem tiedAnchors_mono {q : Level} (h₀ : 0 < q) (h₁ : q < 1) :
    StrictMono (tiedAnchors q) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [tiedAnchors] at hij ⊢ <;> order

private theorem strictClock :
    ∃ e : Exterior → Level ≃o Level,
      (∀ z i, e z (strictAnchors referenceLate referenceEarly i) =
        strictAnchors z.val.1 z.val.2 i) ∧ (∀ t, Measurable (fun z => e z t)) :=
  interpolateLevels _ _
    (fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_subtype_coe.snd
      · exact measurable_subtype_coe.fst
      · exact measurable_const)
    (fun z i j => (strictAnchors_mono referenceEarly_pos reference_order referenceLate_lt).le_iff_le.trans
      (strictAnchors_mono z.property.1 z.property.2.1 z.property.2.2).le_iff_le.symm)
    0 3 rfl rfl (fun _ => rfl) (fun _ => rfl)

private theorem tiedClock :
    ∃ e : Exterior → Level ≃o Level,
      (∀ z i, e z (tiedAnchors referenceEarly i) = tiedAnchors z.val.2 i) ∧
      (∀ t, Measurable (fun z => e z t)) :=
  interpolateLevels _ _
    (fun i => by
      fin_cases i
      · exact measurable_const
      · exact measurable_subtype_coe.snd
      · exact measurable_const)
    (fun z i j => (tiedAnchors_mono referenceEarly_pos (reference_order.trans referenceLate_lt)).le_iff_le.trans
      (tiedAnchors_mono z.property.1 (z.property.2.1.trans z.property.2.2)).le_iff_le.symm)
    0 2 rfl rfl (fun _ => rfl) (fun _ => rfl)

private abbrev strictFamily : HistoryFamily Exterior 4 :=
  ⟨strictRef, strictClock.choose, strictClock.choose_spec.2, fun _ _ => 0⟩

private abbrev tiedFamily : HistoryFamily Exterior 4 :=
  ⟨tiedRef, tiedClock.choose, tiedClock.choose_spec.2, fun _ _ => 0⟩

private theorem strict_atEarly (z : Exterior) : strictFamily.relevel z referenceEarly = z.val.2 :=
  strictClock.choose_spec.1 z 1

private theorem strict_atLate (z : Exterior) : strictFamily.relevel z referenceLate = z.val.1 :=
  strictClock.choose_spec.1 z 2

private theorem tied_atEarly (z : Exterior) : tiedFamily.relevel z referenceEarly = z.val.2 :=
  tiedClock.choose_spec.1 z 1

private theorem retimed_protected {p q p' q' : Level} {H : HistoryTree 4}
    {e : Level ≃o Level} {ranks : ℕ → ℝ} (hp : e p = p') (hq : e q = q')
    (hh : IsProtectedOriginal p q H.original) :
    IsProtectedOriginal p' q' (transportHistory H e ranks).original := by
  obtain ⟨ha,he⟩ := hh
  have eq : e ∘ protectedSchedule p q = protectedSchedule p' q' := by
    funext i
    match i with
    | 0 => exact timeOne e
    | 1 => exact hp
    | 2 => exact hq
    | _+3 => exact timeZero e
  refine ⟨eq ▸ e.monotone.comp_antitone ha,?_⟩
  change shiftOriginal H.original e = _
  rw [he]
  simp [shiftOriginal, eq]

private def strictChoice {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (z : Exterior) : protectedAppendsChoice D z.val.1 z.val.2 := by
  refine ⟨pipeline choices g strictFamily z, ?_, ?_, ?_, rfl⟩
  · let hs := (Marked.protectedSchedule_antitone_iff _ _).2 reference_order.le
    exact retimed_protected (strict_atLate z) (strict_atEarly z)
      ⟨hs,ProtectedGenealogy.strictHistory_original _ referenceEarly_pos reference_order referenceLate_lt hs⟩
  · refine ⟨⟨0,none,1⟩,List.mem_cons_self,rfl,rfl,?_⟩
    change timePoint (strictFamily.relevel z) (strictRef.contraction.point [.advance]) = _
    rw [ProtectedGenealogy.strictHistory_early]
    rfl
  · refine ⟨⟨1,none,2⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,?_⟩
    change timePoint (strictFamily.relevel z) (strictRef.contraction.point [.advance,.left,.advance]) = _
    rw [ProtectedGenealogy.strictHistory_late]
    rfl

private def tiedChoice {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (z : Exterior) : protectedAppendsChoice D z.val.2 z.val.2 := by
  refine ⟨pipeline choices g tiedFamily z, ?_, ?_, ?_, rfl⟩
  · let ht := (Marked.protectedSchedule_antitone_iff referenceEarly referenceEarly).2 le_rfl
    exact retimed_protected (tied_atEarly z) (tied_atEarly z)
      ⟨ht,ProtectedGenealogy.tiedHistory_original _ referenceEarly_pos (reference_order.trans referenceLate_lt) ht⟩
  · exact ⟨⟨0,none,1⟩,List.mem_cons_self,rfl,rfl,rfl⟩
  · exact ⟨⟨1,none,1⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,rfl⟩

private abbrev referenceCollapse :=
  ProtectedGenealogy.collapse protectedLabels referenceEarly_pos reference_order referenceLate_lt

private theorem strict_other_level (i : Fin 7) (hi : i ≠ referenceCollapse.late) :
    strictRef.skeleton.level i = 0 ∨ strictRef.skeleton.level i = referenceEarly ∨
      strictRef.skeleton.level i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (hi rfl).elim
  all_goals exact Or.inr (Or.inr rfl)

private def relevelCollapse (z : Exterior) :
    ExteriorCollapse z.val.1 z.val.2 (strictFamily.history z) (tiedFamily.history z) where
  early := referenceCollapse.early
  late := referenceCollapse.late
  strict := z.property.2.1
  earlyLevel := strict_atEarly z
  lateLevel := strict_atLate z
  lateParent := referenceCollapse.lateParent
  vertex := referenceCollapse.vertex
  fuse := referenceCollapse.fuse
  onto := referenceCollapse.onto
  identifies := referenceCollapse.identifies
  keepLevel := by
    intro i
    change tiedFamily.relevel z (tiedRef.skeleton.level (referenceCollapse.vertex i)) =
      if i = referenceCollapse.late then z.val.2 else strictFamily.relevel z (strictRef.skeleton.level i)
    rw [referenceCollapse.keepLevel]
    by_cases hi : i = referenceCollapse.late
    · simpa only [ite_eq_left hi] using tied_atEarly z
    · rw [ite_eq_right hi,ite_eq_right hi]
      rcases strict_other_level i hi with he | he | he
      · rw [he,timeZero,timeZero]
      · rw [he,tied_atEarly,strict_atEarly]
      · rw [he,timeOne,timeOne]
  root := referenceCollapse.root
  parent := referenceCollapse.parent
  spin := referenceCollapse.spin
  terminals := referenceCollapse.terminals
  marks := rfl
  nextMark := rfl

private def paired {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices) :
    ReservedPairedAppendsV3 D reservedClassExteriorV5 where
  ordered := fun _ h => h
  strict := strictChoice choices g
  tied := tiedChoice choices g
  collapse := relevelCollapse
  spin_eq := fun _ _ => rfl

private def readoutFamily (r : ReservedClassReadoutV5) : HistoryFamily Exterior 4 :=
  if r.tied then tiedFamily else strictFamily

private theorem paired_appends {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (r : ReservedClassReadoutV5) (z : Exterior) :
    (paired choices g).appends r.tied z = pipeline choices g (readoutFamily r) z := by
  cases r <;> rfl

private def originCode : TestedOrigin → TestedOrigin
  | .drawn n _ => .drawn n 0
  | o => o

private theorem componentClass_originCode (s : Bool) (a b : TestedOrigin)
    (l r : OverlapPart) (p : ProtectedPart) :
    componentClass s (originCode a) (originCode b) l r p = componentClass s a b l r p := by
  cases a <;> cases b <;> rfl

private theorem transportHistory_originCode {k : ℕ} (H : HistoryTree k) (e : Level ≃o Level)
    (ranks : ℕ → ℝ) (ab : Fin k × Fin k) :
    originCode ((transportHistory H e ranks).testedOrigin ab) = originCode (H.testedOrigin ab) := by
  have hv : (transportHistory H e ranks).testedVertex ab = H.testedVertex ab := rfl
  simp only [HistoryTree.testedOrigin,hv]

  rw [List.find?_map]
  have pred : ((fun M : HistoryMark H.vertices => decide (M.vertex = H.testedVertex ab)) ∘
      shiftMark ranks) = fun M => decide (M.vertex = H.testedVertex ab) := rfl
  rw [pred]
  cases hh : H.marks.find? (fun M => decide (M.vertex = H.testedVertex ab)) with
  | none => rfl
  | some M =>
    cases M with
    | mk n opt i => cases opt <;> rfl

private theorem transportHistory_class {k : ℕ} (H : HistoryTree k) (e : Level ≃o Level)
    (ranks : ℕ → ℝ) (a b : Fin k × Fin k) (strict : Bool)
    (l r : OverlapPart) (p : ProtectedPart) :
    componentClass strict ((transportHistory H e ranks).testedOrigin a)
        ((transportHistory H e ranks).testedOrigin b) l r p =
      componentClass strict (H.testedOrigin a) (H.testedOrigin b) l r p := by
  rw [← componentClass_originCode strict ((transportHistory H e ranks).testedOrigin a)
    ((transportHistory H e ranks).testedOrigin b),
    transportHistory_originCode, transportHistory_originCode, componentClass_originCode]

private def joinSummand {H : HistoryTree 4} (A : AddressedAppend H) (B : AddressedAppend A.after) :
    ConnectedSummand H :=
  ⟨B.arity, B.after, B.keep.spin ∘ A.keep.spin,
    (B.keep.spin A.first, B.keep.spin A.second), (B.first,B.second)⟩

private def joinMoves {D : Trial} (A : ConnectedAppends D 4) (u : A.FirstChoice)
    {G : AddressedAppend A.base} (h : u.apply A.first = G)
    (v : WithinMove G.after.vertices G.arity) : Marked.SourceMoves D 4 :=
  ⟨A.base,A.first,u,A.second u,h.symm ▸ v⟩

private theorem joinMoves_coefficient {D : Trial} (A : ConnectedAppends D 4) (u : A.FirstChoice)
    {G : AddressedAppend A.base} (h : u.apply A.first = G)
    (v : WithinMove G.after.vertices G.arity) :
    (joinMoves A u h v).coefficient =
      u.coefficient D A.base.skeleton * v.coefficient D G.after.skeleton := by
  cases h
  rfl

private theorem joinMoves_summand {D : Trial} (A : ConnectedAppends D 4) (u : A.FirstChoice)
    {G : AddressedAppend A.base} (h : u.apply A.first = G)
    {Q : AddressedSource D G.after} (hq : HEq (A.second u) Q)
    (v : WithinMove G.after.vertices G.arity) :
    (joinMoves A u h v).reservedSummand = joinSummand G (v.apply Q) := by
  cases h
  cases eq_of_heq hq
  rfl

private def readBoth {D : Trial} (A : ConnectedAppends D 4)
    (left right : ReservedMoveShape) (xs : List ℝ) : Option (Marked.SourceMoves D 4) :=
  (left.read xs : Option A.FirstChoice).bind (fun u =>
    (right.read (xs.drop left.rankCount) : Option (A.SecondChoice u)).bind
      (fun v => some ⟨A.base,A.first,u,A.second u,v⟩))

private theorem readBoth_join {D : Trial} (A : ConnectedAppends D 4)
    (left right : ReservedMoveShape) (xs : List ℝ) (u : A.FirstChoice)
    {G : AddressedAppend A.base} (h : u.apply A.first = G)
    (v : WithinMove G.after.vertices G.arity)
    (h₁ : left.read xs = some u) (h₂ : right.read (xs.drop left.rankCount) = some v) :
    readBoth A left right xs = some (joinMoves A u h v) := by
  cases h
  simp only [readBoth,h₁,Option.bind_some,h₂,joinMoves]

private theorem readSecond_transport {D : Trial} (A : ConnectedAppends D 4) (u : A.FirstChoice)
    {G : AddressedAppend A.base} (h : u.apply A.first = G)
    (s : ReservedMoveShape) (xs : List ℝ) (v : A.SecondChoice u)
    (hv : s.read xs = some v) :
    s.read xs = some (h ▸ v : WithinMove G.after.vertices G.arity) := by
  cases h
  exact hv

private theorem paired_moves_readBoth {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (r : ReservedClassReadoutV5) (key : ReservedClassRankKeyV5) (y : key.Labels r)
    (hy : y.1 ∈ reservedClassExteriorV5) :
    (paired choices g).moves (key.sourceKey r) y =
      readBoth (pipeline choices g (readoutFamily r) ⟨y.1,hy⟩) key.first key.second (List.ofFn y.2) := by
  rw [ReservedPairedAppendsV3.moves,dite_eq_left hy]
  change readBoth ((paired choices g).appends r.tied ⟨y.1,hy⟩) key.first key.second (List.ofFn y.2) = _
  rw [paired_appends]

private structure PatternPair {D : Trial} (choices : SourceChoices D) (r : ReservedClassReadoutV5) where
  left : MoveSlot (readoutFamily r).ref.vertices 4
  first : Patterns D (readoutFamily r) left
  right : MoveSlot (cellOf choices first).output.ref.vertices (cellOf choices first).template.arity
  second : Patterns D (cellOf choices first).output right

private def patternPairEquiv {D : Trial} (choices : SourceChoices D) (r : ReservedClassReadoutV5) :
    PatternPair choices r ≃
      (Σ a : MoveSlot (readoutFamily r).ref.vertices 4,
        Σ c : Patterns D (readoutFamily r) a,
          Σ b : MoveSlot (cellOf choices c).output.ref.vertices (cellOf choices c).template.arity,
            Patterns D (cellOf choices c).output b) where
  toFun J := ⟨J.left,J.first,J.right,J.second⟩
  invFun J := ⟨J.1,J.2.1,J.2.2.1,J.2.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private instance {D : Trial} (choices : SourceChoices D) (r : ReservedClassReadoutV5) :
    Finite (PatternPair choices r) :=
  Finite.of_injective _ (patternPairEquiv choices r).injective

private instance : Finite OverlapPart := Finite.of_injective
  (fun x : OverlapPart => match x with | .prefix => false | .thermal => true)
  (by intro x y h; cases x <;> cases y <;> simp_all)

private instance : Finite ProtectedPart := Finite.of_injective
  (fun x : ProtectedPart => (match x with | .whole => 0 | .projected => 1 | .privateResidual => 2 : Fin 3))
  (by intro x y h; cases x <;> cases y <;> simp_all)

private structure RowIndex {D : Trial} (choices : SourceChoices D) (r : ReservedClassReadoutV5) where
  pair : PatternPair choices r
  leftPart : OverlapPart
  rightPart : OverlapPart
  protectedPart : ProtectedPart

private instance {D : Trial} (choices : SourceChoices D) (r : ReservedClassReadoutV5) :
    Finite (RowIndex choices r) :=
  Finite.of_injective (fun J => (J.pair,J.leftPart,J.rightPart,J.protectedPart)) (by
    intro x y h
    cases x
    cases y
    cases h
    rfl)

namespace RowIndex

variable {D : Trial} {choices : SourceChoices D} {r : ReservedClassReadoutV5}
  (J : RowIndex choices r)

private def key : ReservedClassRankKeyV5 :=
  ⟨J.pair.left.shape,J.pair.right.shape,J.leftPart,J.rightPart,J.protectedPart⟩

private abbrev firstCell := cellOf choices J.pair.first
private abbrev secondCell := cellOf choices J.pair.second
private abbrev F₁ := J.firstCell.output
private abbrev firstFiber := PatternFiber J.pair.first
private abbrev secondFiber := PatternFiber J.pair.second

private def firstInput (x : Exterior) (xs : List ℝ) : Exterior × (ℝ × ℝ) :=
  (x,J.key.first.params xs)

private def secondInput (p : J.firstFiber) (xs : List ℝ) : J.firstFiber × (ℝ × ℝ) :=
  (p,J.key.second.params (xs.drop J.key.first.rankCount))

private def coefficient (p : J.secondFiber) : ℝ :=
  (J.pair.left.sample p.val.1.val.2).coefficient D ((readoutFamily r).history p.val.1.val.1).skeleton *
    (J.pair.right.sample p.val.2).coefficient D (J.F₁.history p.val.1).skeleton

private theorem measurable_coefficient : Measurable J.coefficient :=
  (J.pair.left.measurable_coefficient D (readoutFamily r)
    measurable_subtype_coe.fst.subtype_coe.fst measurable_subtype_coe.fst.subtype_coe.snd).mul
    (J.pair.right.measurable_coefficient D J.F₁ measurable_subtype_coe.fst measurable_subtype_coe.snd)

private abbrev original := J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin
private abbrev first := (J.secondCell.template.keep.spin J.firstCell.template.first,
  J.secondCell.template.keep.spin J.firstCell.template.second)
private abbrev second := (J.secondCell.template.first,J.secondCell.template.second)

private def classSelected : Prop :=
  let H := J.secondCell.template.after
  componentClass (!r.tied) (H.testedOrigin J.first) (H.testedOrigin J.second)
    J.leftPart J.rightPart J.protectedPart = some r.classNumber

private def support : Set J.secondFiber := {p | J.coefficient p ≠ 0 ∧ J.classSelected}

private theorem measurable_support : MeasurableSet J.support := by
  have hc : MeasurableSet {p : J.secondFiber | J.classSelected} := by
    by_cases h : J.classSelected
    · have he : {p : J.secondFiber | J.classSelected} = univ := by
        ext p
        exact iff_of_true h trivial
      rw [he]
      exact MeasurableSet.univ
    · have he : {p : J.secondFiber | J.classSelected} = ∅ := by
        ext p
        exact iff_of_false h (notMem_empty p)
      rw [he]
      exact MeasurableSet.empty
  exact (measurableSet_eq_fun J.measurable_coefficient measurable_const).compl.inter hc

private theorem hFirst (g : AllGeometry choices) (p : J.secondFiber)
    (w₁ : J.pair.left.canonical p.val.1.val.2 = p.val.1.val.2) :
    let A := pipeline choices g (readoutFamily r) p.val.1.val.1
    (J.pair.left.sample p.val.1.val.2).apply (H := A.base) A.first = J.firstCell.append p.val.1 := by
  exact sourceAt_sample choices J.pair.first p.val.1 w₁

end RowIndex

namespace RowIndex

variable {D : Trial} {choices : SourceChoices D} {r : ReservedClassReadoutV5}
  (J : RowIndex choices r) (g : AllGeometry choices)

private abbrev cellSource (p : J.secondFiber)
    (w₁ : J.pair.left.canonical p.val.1.val.2 = p.val.1.val.2) : Marked.SourceMoves D 4 :=
  joinMoves (pipeline choices g (readoutFamily r) p.val.1.val.1)
    (J.pair.left.sample p.val.1.val.2) (J.hFirst g p w₁) (J.pair.right.sample p.val.2)

private theorem cellSource_coefficient (p : J.secondFiber)
    (w₁ : J.pair.left.canonical p.val.1.val.2 = p.val.1.val.2) :
    (J.cellSource g p w₁).coefficient = J.coefficient p :=
  joinMoves_coefficient _ _ _ _

private theorem cellSource_summand (p : J.secondFiber)
    (w₁ : J.pair.left.canonical p.val.1.val.2 = p.val.1.val.2)
    (w₂ : J.pair.right.canonical p.val.2 = p.val.2) :
    (J.cellSource g p w₁).reservedSummand =
      joinSummand (J.firstCell.append p.val.1) (J.secondCell.append p) := by
  have hq := pipeline_sample_second choices g J.pair.first p.val.1 w₁
  have he := joinMoves_summand _ _ (J.hFirst g p w₁) hq (J.pair.right.sample p.val.2)
  rw [he, sourceAt_sample choices J.pair.second p w₂]
  rfl

private theorem cellSource_class (p : J.secondFiber)
    (w₁ : J.pair.left.canonical p.val.1.val.2 = p.val.1.val.2)
    (w₂ : J.pair.right.canonical p.val.2 = p.val.2) :
    (let X := (J.cellSource g p w₁).reservedSummand
     componentClass (!r.tied) (X.history.testedOrigin X.first) (X.history.testedOrigin X.second)
       J.leftPart J.rightPart J.protectedPart = some r.classNumber) ↔ J.classSelected := by
  dsimp only
  rw [J.cellSource_summand g p w₁ w₂]
  exact (transportHistory_class J.secondCell.template.after (J.secondCell.relevel p) _
    J.first J.second (!r.tied) J.leftPart J.rightPart J.protectedPart).congr_left

private theorem cellSource_read (p : J.secondFiber) (xs : List ℝ)
    (h₁ : p.val.1.val.2 = J.key.first.params xs)
    (h₂ : p.val.2 = J.key.second.params (xs.drop J.key.first.rankCount))
    (w₁ : J.pair.left.canonical p.val.1.val.2 = p.val.1.val.2)
    (hlen : J.key.first.rankCount + J.key.second.rankCount ≤ xs.length) :
    readBoth (pipeline choices g (readoutFamily r) p.val.1.val.1) J.key.first J.key.second xs =
      some (J.cellSource g p w₁) := by
  have hn₁ : J.key.first.rankCount ≤ xs.length := by omega
  have hn₂ : J.key.second.rankCount ≤ (xs.drop J.key.first.rankCount).length := by
    rw [List.length_drop]
    omega
  refine readBoth_join (pipeline choices g (readoutFamily r) p.val.1.val.1)
    J.key.first J.key.second xs (J.pair.left.sample p.val.1.val.2)
    (J.hFirst g p w₁) (J.pair.right.sample p.val.2) ?_ ?_
  · rw [h₁]
    exact J.pair.left.read_shape xs hn₁
  · rw [h₂]
    exact J.pair.right.read_shape _ hn₂

private abbrev ExteriorLabels := {y : J.key.Labels r // y.1 ∈ reservedClassExteriorV5}

private def firstParams (y : J.ExteriorLabels) : Exterior × (ℝ × ℝ) :=
  J.firstInput ⟨y.val.1, y.property⟩ (List.ofFn y.val.2)

private theorem measurable_firstParams : Measurable J.firstParams := by
  refine (measurable_subtype_coe.fst.subtype_mk).prodMk ?_
  simpa only [List.drop_zero] using J.key.first.measurable_params
    (ranks := fun y : J.ExteriorLabels => y.val.2)
    (fun j => (measurable_pi_apply j).comp measurable_subtype_coe.snd) 0

private abbrev FirstLabels :=
  {y : J.ExteriorLabels // J.pair.left.pattern D (readoutFamily r) (J.firstParams y) = J.pair.first.val}

private theorem measurableSet_firstLabels :
    MeasurableSet {y : J.ExteriorLabels |
      J.pair.left.pattern D (readoutFamily r) (J.firstParams y) = J.pair.first.val} :=
  measurableSet_eq_fun ((J.pair.left.measurable_pattern D (readoutFamily r)).comp
    J.measurable_firstParams) measurable_const

private def firstPoint (y : J.FirstLabels) : J.firstFiber :=
  ⟨J.firstParams y.val,y.property⟩

private def secondParams (y : J.FirstLabels) : J.firstFiber × (ℝ × ℝ) :=
  J.secondInput (J.firstPoint y) (List.ofFn y.val.val.2)

private theorem measurable_secondParams : Measurable J.secondParams :=
  ((J.measurable_firstParams.comp measurable_subtype_coe).subtype_mk).prodMk
    (J.key.second.measurable_params
      (fun j => (measurable_pi_apply j).comp measurable_subtype_coe.subtype_coe.snd) J.key.first.rankCount)

private abbrev SecondLabels :=
  {y : J.FirstLabels // J.pair.right.pattern D J.F₁ (J.secondParams y) = J.pair.second.val}

private theorem measurableSet_secondLabels :
    MeasurableSet {y : J.FirstLabels | J.pair.right.pattern D J.F₁
      (J.secondParams y) = J.pair.second.val} :=
  measurableSet_eq_fun ((J.pair.right.measurable_pattern D J.F₁).comp
    J.measurable_secondParams) measurable_const

private def secondPoint (y : J.SecondLabels) : J.secondFiber :=
  ⟨J.secondParams y.val,y.property⟩

private theorem measurable_secondPoint : Measurable J.secondPoint :=
  (J.measurable_secondParams.comp measurable_subtype_coe).subtype_mk

private def forget (y : J.SecondLabels) : J.key.Labels r := y.val.val.val

private theorem measurableEmbedding_forget : MeasurableEmbedding J.forget := by
  have hp : Measurable (fun z : Level × Level => (z.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  have hq : Measurable (fun z : Level × Level => (z.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  have ext : MeasurableSet reservedClassExteriorV5 :=
    (measurableSet_lt measurable_const hq).inter
      ((measurableSet_lt hq hp).inter (measurableSet_lt hp measurable_const))
  have he : MeasurableSet {y : J.key.Labels r | y.1 ∈ reservedClassExteriorV5} := measurable_fst ext
  exact (MeasurableEmbedding.subtype_coe he).comp
    ((MeasurableEmbedding.subtype_coe J.measurableSet_firstLabels).comp
      (MeasurableEmbedding.subtype_coe J.measurableSet_secondLabels))

private def domain : Set (J.key.Labels r) :=
  J.forget '' (J.secondPoint ⁻¹' J.support)

private theorem measurable_domain : MeasurableSet J.domain :=
  J.measurableEmbedding_forget.measurableSet_image.2 (J.measurable_secondPoint J.measurable_support)

private def labelLift (y : J.domain) : J.SecondLabels := y.property.choose

private theorem measurable_labelLift : Measurable J.labelLift := by
  apply J.measurableEmbedding_forget.measurable_comp_iff.mp
  have he : J.forget ∘ J.labelLift = Subtype.val :=
    funext (fun y => y.property.choose_spec.2)
  rw [he]
  exact measurable_subtype_coe

private theorem firstCanonical (y : J.SecondLabels) :
    J.pair.left.canonical (J.secondPoint y).val.1.val.2 = (J.secondPoint y).val.1.val.2 :=
  J.pair.left.canonical_params (List.ofFn (J.forget y).2)

private theorem secondCanonical (y : J.SecondLabels) :
    J.pair.right.canonical (J.secondPoint y).val.2 = (J.secondPoint y).val.2 :=
  J.pair.right.canonical_params ((List.ofFn (J.forget y).2).drop J.key.first.rankCount)

private def rowSource (y : J.domain) : Marked.SourceMoves D 4 :=
  J.cellSource g (J.secondPoint (J.labelLift y)) (J.firstCanonical (J.labelLift y))

private theorem rowSource_eq (y : J.domain) :
    (paired choices g).moves (J.key.sourceKey r) y.val = some (J.rowSource g y) := by
  have h := y.property.choose_spec.2
  change J.forget (J.labelLift y) = y.val at h
  rw [← h]
  let a := J.labelLift y
  rw [paired_moves_readBoth choices g r J.key (J.forget a) a.val.val.property]
  change readBoth (pipeline choices g (readoutFamily r) (J.secondPoint a).val.1.val.1)
    J.key.first J.key.second (List.ofFn (J.forget a).2) = _
  exact J.cellSource_read g (J.secondPoint a) (List.ofFn (J.forget a).2) rfl rfl
    (J.firstCanonical a) (by simp [ReservedSourceKeyV2.rankCount, ReservedClassRankKeyV5.sourceKey])

private def row : ReservedClassScheduleRowV6 D (paired choices g) r where
  key := J.key
  domain := J.domain
  source := J.rowSource g
  source_eq := J.rowSource_eq g
  measurableCoefficient := by
    have he (y : J.domain) : (J.rowSource g y).coefficient =
        J.coefficient (J.secondPoint (J.labelLift y)) :=
      J.cellSource_coefficient g _ (J.firstCanonical (J.labelLift y))
    simp_rw [he]
    exact J.measurable_coefficient.comp (J.measurable_secondPoint.comp J.measurable_labelLift)
  arity := J.secondCell.template.arity
  depth := J.secondCell.template.after.original.depth
  tree := J.secondCell.template.after.original.tree
  labels := J.secondCell.template.after.original.labels
  original := J.original
  first := J.first
  second := J.second
  time y j := J.secondCell.relevel (J.secondPoint (J.labelLift y)) (J.secondCell.template.after.original.level j)
  measured j := (J.secondCell.measured _).comp (J.measurable_secondPoint.comp J.measurable_labelLift)
  valid y := ((J.secondCell.append (J.secondPoint (J.labelLift y))).after.original).schedule
  actual y := by
    dsimp only [rowSource]
    rw [J.cellSource_summand g _ _ (J.secondCanonical (J.labelLift y))]
    exact ⟨rfl,rfl,fun _ => rfl,rfl,rfl⟩

private theorem domain_occupied : J.domain ⊆ J.key.occupied (paired choices g) r := by
  intro y hy
  let a := J.labelLift ⟨y,hy⟩
  have ha : J.secondPoint a ∈ J.support := hy.choose_spec.1
  refine ⟨J.rowSource g ⟨y,hy⟩,J.rowSource_eq g ⟨y,hy⟩,?_,?_⟩
  · change (J.cellSource g (J.secondPoint a) (J.firstCanonical a)).coefficient ≠ 0
    rw [J.cellSource_coefficient]
    exact ha.1
  · exact (J.cellSource_class g _ (J.firstCanonical a) (J.secondCanonical a)).mpr ha.2

end RowIndex

private def RowIndex.placement {D : Trial} {choices : SourceChoices D}
    {r : ReservedClassReadoutV5} (J : RowIndex choices r) (z : Exterior) (xs : List ℝ) : Prop :=
  ∃ h₁ : J.pair.left.pattern D (readoutFamily r) (J.firstInput z xs) = J.pair.first.val,
    ∃ h₂ : J.pair.right.pattern D J.F₁
        (J.secondInput ⟨J.firstInput z xs,h₁⟩ xs) = J.pair.second.val,
      (⟨J.secondInput ⟨J.firstInput z xs,h₁⟩ xs,h₂⟩ : J.secondFiber) ∈ J.support

private theorem RowIndex.mem_domain_transport {D : Trial} {choices : SourceChoices D}
    {r : ReservedClassReadoutV5} (J : RowIndex choices r) (key : ReservedClassRankKeyV5)
    (hk : J.key = key) (y : key.Labels r) (hy : y.1 ∈ reservedClassExteriorV5)
    (h : J.placement ⟨y.1,hy⟩ (List.ofFn y.2)) : y ∈ hk ▸ J.domain := by
  subst key
  obtain ⟨h₁,h₂,hs⟩ := h
  exact ⟨⟨⟨⟨y,hy⟩,h₁⟩,h₂⟩,hs,rfl⟩

private theorem rows_cover {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices)
    (r : ReservedClassReadoutV5) (key : ReservedClassRankKeyV5) (y : key.Labels r)
    (hy : y ∈ key.occupied (paired choices g) r) :
    ∃ J : RowIndex choices r, ∃ hk : J.key = key, y ∈ hk ▸ J.domain := by
  obtain ⟨M,hM,hne,hclass⟩ := hy
  have hz : y.1 ∈ reservedClassExteriorV5 := by
    by_contra hn
    simp [ReservedPairedAppendsV3.moves,hn] at hM
  let z : Exterior := ⟨y.1,hz⟩
  let F := readoutFamily r
  let A := pipeline choices g F z
  let xs := List.ofFn y.2
  have hlen : key.first.rankCount + key.second.rankCount = xs.length := List.length_ofFn.symm
  have hs : readBoth A key.first key.second xs = some M :=
    (paired_moves_readBoth choices g r key y hz).symm.trans hM
  cases hu : (key.first.read xs : Option A.FirstChoice) with
  | none => simp [readBoth,hu] at hs
  | some u =>
    cases hv : (key.second.read (xs.drop key.first.rankCount) : Option (A.SecondChoice u)) with
    | none => simp [readBoth,hu,hv] at hs
    | some v =>
      let a := MoveSlot.ofMove u
      have ha : a.shape = key.first := MoveSlot.shape_of_read _ _ hu
      have ea : a.shape.rankCount ≤ xs.length := by rw [ha,← hlen]; exact Nat.le_add_right _ _
      have hu' : a.shape.read xs = some u := by rw [ha]; exact hu
      let w := a.shape.params xs
      have huEq : a.sample w = u := Option.some.inj ((a.read_shape xs ea).symm.trans hu')
      let c₁ := pointPattern D F a (z,w)
      let p : PatternFiber c₁ := ⟨(z,w),rfl⟩
      let U := cellOf choices c₁
      have hfirst : u.apply A.first = U.append p := by
        rw [← huEq]
        exact sourceAt_sample choices c₁ p (a.canonical_params xs)
      let v' : WithinMove U.output.ref.vertices U.template.arity :=
        Eq.recOn (motive := fun T _ => WithinMove T.after.vertices T.arity) hfirst v
      have hv' : key.second.read (xs.drop key.first.rankCount) = some v' :=
        readSecond_transport A u hfirst _ _ v hv
      let b := MoveSlot.ofMove v'
      have hb : b.shape = key.second := MoveSlot.shape_of_read _ _ hv'
      let t := b.shape.params (xs.drop a.shape.rankCount)
      let c₂ := pointPattern D U.output b (p,t)
      let q : PatternFiber c₂ := ⟨(p,t),rfl⟩
      let J : RowIndex choices r := ⟨⟨a,c₁,b,c₂⟩,key.leftPart,key.rightPart,key.protectedPart⟩
      have hk : J.key = key := by
        change ReservedClassRankKeyV5.mk a.shape b.shape key.leftPart key.rightPart key.protectedPart = key
        rw [ha,hb]
      have h₁ : J.pair.left.canonical q.val.1.val.2 = q.val.1.val.2 := a.canonical_params xs
      have h₂ : J.pair.right.canonical q.val.2 = q.val.2 :=
        b.canonical_params (xs.drop a.shape.rankCount)
      have hlens : J.key.first.rankCount + J.key.second.rankCount ≤ xs.length := by rw [hk,hlen]
      have hRun := J.cellSource_read g q xs rfl rfl h₁ hlens
      change readBoth A J.key.first J.key.second xs = some (J.cellSource g q h₁) at hRun
      have hRun' : readBoth A key.first key.second xs = some (J.cellSource g q h₁) := by
        simpa only [hk] using hRun
      have same := Option.some.inj (hRun'.symm.trans hs)
      have hsupport : q ∈ J.support := by
        refine ⟨?_,(J.cellSource_class g q h₁ h₂).mp ?_⟩
        · rw [← J.cellSource_coefficient g q h₁,same]
          exact hne
        · dsimp only
          rw [same]
          exact hclass
      exact ⟨J,hk,J.mem_domain_transport key hk y hz ⟨rfl,rfl,hsupport⟩⟩

private def restrictScheduleRow {D : Trial}
    {P : ReservedPairedAppendsV3 D reservedClassExteriorV5} {r : ReservedClassReadoutV5}
    (R : ReservedClassScheduleRowV6 D P r) (S : Set (R.key.Labels r)) (hs : S ⊆ R.domain) :
    ReservedClassScheduleRowV6 D P r := {
  R with
  domain := S
  source := fun y => R.source ⟨y.val,hs y.property⟩
  source_eq := fun y => R.source_eq ⟨y.val,hs y.property⟩
  measurableCoefficient := R.measurableCoefficient.comp measurable_subtype_coe.subtype_mk
  time := fun y => R.time ⟨y.val,hs y.property⟩
  measured := fun j => (R.measured j).comp measurable_subtype_coe.subtype_mk
  valid := fun y => R.valid ⟨y.val,hs y.property⟩
  actual := fun y => R.actual ⟨y.val,hs y.property⟩ }

section FinitePartition

variable {D : Trial} {P : ReservedPairedAppendsV3 D reservedClassExteriorV5}
  {r : ReservedClassReadoutV5} {n : ℕ} (R : Fin n → ReservedClassScheduleRowV6 D P r)

private def rowPiece (key : ReservedClassRankKeyV5) (j : Fin n) : Set (key.Labels r) :=
  if h : (R j).key = key then h ▸ (R j).domain else ∅

private theorem measurable_rowPiece (hR : ∀ j, MeasurableSet (R j).domain)
    (key : ReservedClassRankKeyV5) (j : Fin n) :
    MeasurableSet (rowPiece R key j) := by
  classical
  by_cases h : (R j).key = key
  · subst key
    simpa [rowPiece] using hR j
  · simp [rowPiece,h]

private def rowAssignment (key : ReservedClassRankKeyV5) (y : key.Labels r) : Option (Fin n) :=
  let hits := Finset.univ.filter (fun j => y ∈ rowPiece R key j)
  if h : hits.Nonempty then some (hits.min' h) else none

private theorem rowAssignment_eq (key : ReservedClassRankKeyV5) (y : key.Labels r) (j : Fin n) :
    rowAssignment R key y = some j ↔
      y ∈ rowPiece R key j ∧ ∀ i < j, y ∉ rowPiece R key i := by
  let hits := Finset.univ.filter (fun j => y ∈ rowPiece R key j)
  have hmem (i : Fin n) : i ∈ hits ↔ y ∈ rowPiece R key i := by simp [hits]
  change (if h : hits.Nonempty then some (hits.min' h) else none) = some j ↔ _
  constructor
  · intro he
    split at he
    · rename_i hh
      have hj := Option.some.inj he
      refine ⟨(hmem _).mp (hj ▸ hits.min'_mem hh),fun i hij hi => ?_⟩
      exact hij.not_ge (hj ▸ hits.min'_le i ((hmem _).mpr hi))
    · cases he
  · rintro ⟨hj,hh⟩
    have hm : j ∈ hits := (hmem _).mpr hj
    have hn : hits.Nonempty := ⟨j,hm⟩
    rw [dite_eq_left hn]
    apply congrArg some
    exact le_antisymm (hits.min'_le j hm) (le_of_not_gt (fun h =>
      hh _ h ((hmem _).mp (hits.min'_mem hn))))

private def rowPartition (hR : ∀ j, MeasurableSet (R j).domain)
    (hc : ∀ key (y : key.Labels r), (∃ j, y ∈ rowPiece R key j) ↔ y ∈ key.occupied P r)
    (key : ReservedClassRankKeyV5) : Marked.CreationPartition (key.occupied P r) n where
  assign := rowAssignment R key
  measurable_fiber j := by
    have he : {y | rowAssignment R key y = some j} =
        rowPiece R key j ∩ ⋂ i : Fin n, (if i < j then (rowPiece R key i)ᶜ else univ) := by
      ext y
      rw [Set.mem_ofPred_eq,rowAssignment_eq,Set.mem_inter_iff,Set.mem_iInter]
      refine and_congr_right (fun _ => ⟨?_,?_⟩)
      · intro h i
        by_cases hi : i < j
        · simpa [hi] using h i hi
        · simp [hi]
      · intro h i hi
        simpa [hi] using h i
    rw [he]
    exact (measurable_rowPiece R hR key j).inter (MeasurableSet.iInter (fun i => by
      split
      · exact (measurable_rowPiece R hR key i).compl
      · exact MeasurableSet.univ))
  covers y := by
    rw [← hc key y]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j,((rowAssignment_eq R key y j).mp hj).1⟩
    · rintro ⟨j,hj⟩
      let hits := Finset.univ.filter (fun i => y ∈ rowPiece R key i)
      have h : hits.Nonempty := ⟨j,by simpa [hits]⟩
      exact ⟨hits.min' h, dite_eq_left h⟩

private theorem rowPiece_self (j : Fin n) : rowPiece R (R j).key j = (R j).domain := by
  simp [rowPiece]

private theorem rowPartition_sub (hR : ∀ j, MeasurableSet (R j).domain)
    (hc : ∀ key (y : key.Labels r), (∃ j, y ∈ rowPiece R key j) ↔ y ∈ key.occupied P r)
    (j : Fin n) : (rowPartition R hR hc (R j).key).piece j ⊆ (R j).domain := by
  intro y hy
  have h := ((rowAssignment_eq R (R j).key y j).mp hy).1
  rwa [rowPiece_self] at h

private def disjointRow (hR : ∀ j, MeasurableSet (R j).domain)
    (hc : ∀ key (y : key.Labels r), (∃ j, y ∈ rowPiece R key j) ↔ y ∈ key.occupied P r)
    (j : Fin n) : ReservedClassScheduleRowV6 D P r :=
  restrictScheduleRow (R j) ((rowPartition R hR hc (R j).key).piece j) (rowPartition_sub R hR hc j)

private theorem rowPartition_disjointRow (hR : ∀ j, MeasurableSet (R j).domain)
    (hc : ∀ key (y : key.Labels r), (∃ j, y ∈ rowPiece R key j) ↔ y ∈ key.occupied P r)
    (key : ReservedClassRankKeyV5) (j : Fin n) :
    if h : (disjointRow R hR hc j).key = key then
      (rowPartition R hR hc key).piece j = h ▸ (disjointRow R hR hc j).domain
    else (rowPartition R hR hc key).piece j = ∅ := by
  change if h : (R j).key = key then
    (rowPartition R hR hc key).piece j = h ▸ (rowPartition R hR hc (R j).key).piece j
    else _
  by_cases h : (R j).key = key
  · subst key
    simp
  · rw [dite_eq_right h]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hmem := ((rowAssignment_eq R key y j).mp hy).1
    simp [rowPiece,h] at hmem

end FinitePartition

private def rowNumbering {D : Trial} (choices : SourceChoices D) (r : ReservedClassReadoutV5) :
    Fin (@Fintype.card (RowIndex choices r) (Fintype.ofFinite _)) ≃ RowIndex choices r :=
  letI := Fintype.ofFinite (RowIndex choices r)
  (Fintype.equivFin _).symm

private def geometryCharts {D : Trial} (choices : SourceChoices D) (g : AllGeometry choices) :
    ReservedClassScheduleChartsV6 D (paired choices g) := by
  let n (r : ReservedClassReadoutV5) := @Fintype.card (RowIndex choices r) (Fintype.ofFinite _)
  let R (r : ReservedClassReadoutV5) (j : Fin (n r)) := (rowNumbering choices r j).row g
  have hR r (j : Fin (n r)) : MeasurableSet (R r j).domain := (rowNumbering choices r j).measurable_domain
  have hc r key (y : ReservedClassRankKeyV5.Labels key r) :
      (∃ j, y ∈ rowPiece (R r) key j) ↔ y ∈ key.occupied (paired choices g) r := by
    constructor
    · rintro ⟨j,hj⟩
      by_cases he : (R r j).key = key
      · subst key
        have hm : y ∈ (R r j).domain := (rowPiece_self (R r) j) ▸ hj
        exact (rowNumbering choices r j).domain_occupied g hm
      · simp [rowPiece,he] at hj
    · intro hy
      obtain ⟨J,hk,hJ⟩ := rows_cover choices g r key y hy
      obtain ⟨j,hj⟩ := (rowNumbering choices r).surjective J
      refine ⟨j,?_⟩
      change y ∈ (if h : ((rowNumbering choices r j).row g).key = key then
        h ▸ ((rowNumbering choices r j).row g).domain else ∅)
      rw [hj]
      exact (dite_eq_left hk) ▸ hJ
  exact ⟨n,fun r => disjointRow (R r) (hR r) (hc r),fun r key =>
    ⟨rowPartition (R r) (hR r) (hc r) key, rowPartition_disjointRow (R r) (hR r) (hc r) key⟩⟩

private def firstLeaf : {d : ℕ} → (T : FiniteTerminalGenealogy d) → SpinAddress T
  | _, .leaf => ()
  | _, .advance T => firstLeaf T
  | _, .fork T _ => Sum.inl (firstLeaf T)

end SKUpper

public theorem SKUpper.reservedClassReadoutScheduleGeometryV6_of_deps : SKUpper.SourceRealizationStatement → SKUpper.Marked.ChosenRankSectionsStatement → SKUpper.RowKernelStatement → SKUpper.RowPathCompositionStatement → SKUpper.ReservedClassReadoutScheduleGeometryV6Statement := by
  intro realize _ _ _ D K i E precision X test _ B _
  have hd : ∃ tag, SKUpper.sourceTestDomain D K tag := by
    rcases test.2.2.2 with hard | middle
    · exact ⟨.hard,hard.1.1,hard.1.2.1,hard.1⟩
    · exact ⟨.middle,middle.1.1,middle.1.2.1,middle.1⟩
  obtain ⟨tag,dom⟩ := hd
  obtain ⟨choices,hchoices⟩ := SKUpper.Marked.chooseRealizedSource realize K tag dom
  have geometry : SKUpper.AllGeometry choices := fun k H =>
    (hchoices k H (Nat.zero_lt_of_lt (H.original.labels.symm
      (SKUpper.firstLeaf H.original.tree)).isLt)).1
  exact ⟨SKUpper.paired choices geometry,⟨SKUpper.geometryCharts choices geometry⟩⟩
