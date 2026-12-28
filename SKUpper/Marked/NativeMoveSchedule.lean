module
public import SKUpper.Definitions.Grafts
public import SKUpper.Marked.RankedRealization
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Restarts
public import SKUpper.Marked.ScheduledMoveRows
public import SKUpper.MarkedAdapters.MeasuredMarkedHistoryV5

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
open scoped Classical BigOperators

namespace SKUpper.Marked.NativeSchedule

open SKUpper.Route (AddressSlot MoveSlot)

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def stretch {ι : Type} [Fintype ι] (f g : ι → ℝ) : ℝ :=
  1 + ∑ p : ι × ι, |(g p.2 - g p.1) / (f p.2 - f p.1)|

theorem stretch_pos {ι : Type} [Fintype ι] (f g : ι → ℝ) : 0 < stretch f g := by
  unfold stretch
  positivity

theorem stretch_covers {ι : Type} [Fintype ι] (f g : ι → ℝ) (i j : ι)
    (hi : f i < f j) : g j - g i ≤ stretch f g * (f j - f i) := by
  apply (div_le_iff₀ (sub_pos.mpr hi)).mp
  apply (le_abs_self _).trans
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p => |(g p.2 - g p.1) / (f p.2 - f p.1)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
  exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem interpolateLevels {α ι : Type} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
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

theorem chart_root_onAncestry {v k : ℕ} (T : MarkedSkeleton v k)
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

def timePoint {v : ℕ} (e : Level ≃o Level) (p : TreeAddress v) : TreeAddress v := (p.1,e p.2)

theorem timePoint_inj {v : ℕ} (e : Level ≃o Level) : Function.Injective (timePoint (v := v) e) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change (i,e x) = (j,e y) at h
  obtain ⟨rfl,hy⟩ := Prod.mk.inj h
  exact congrArg (i,·) (e.injective hy)

theorem timeZero (e : Level ≃o Level) : e 0 = 0 := e.map_bot
theorem timeOne (e : Level ≃o Level) : e 1 = 1 := e.map_top

abbrev shiftTree {v k : ℕ} (T : MarkedSkeleton v k) (e : Level ≃o Level) : MarkedSkeleton v k :=
  { level := e ∘ T.level, parent := T.parent, terminal := T.terminal
    rootLevel := (congrArg e T.rootLevel).trans (timeZero e), rootParent := T.rootParent
    parentEarlier := fun i hi => ⟨(T.parentEarlier i hi).1,e.strictMono (T.parentEarlier i hi).2⟩
    ends := fun a => (congrArg e (T.ends a)).trans (timeOne e)
    continues := fun i h => T.continues i (e.lt_iff_lt.mp (h.trans_eq (timeOne e).symm))
    occupied := fun i h => T.occupied i (e.injective (h.trans (timeOne e).symm)) }

structure SameTopology {v k : ℕ} (e : Level ≃o Level) (T U : MarkedSkeleton v k) : Prop where
  level : ∀ i, U.level i = e (T.level i)
  parent : ∀ i, U.parent i = T.parent i

theorem SameTopology.asc {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (i : Fin (v+1)) (n : ℕ) : ascend U i n = ascend T i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ascend,ascend,ih,h.parent]

theorem SameTopology.anc {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (a b : Fin (v+1)) : onAncestry U a b ↔ onAncestry T a b := by
  simp only [onAncestry,h.asc]

theorem SameTopology.legal {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p : TreeAddress v) : legalAddress U (timePoint e p) ↔ legalAddress T p := by
  simp only [legalAddress,timePoint,h.level,h.parent,e.injective.eq_iff,Set.mem_Ioo,e.lt_iff_lt]

theorem SameTopology.segment {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
    (h : SameTopology e T U) (p q : TreeAddress v) :
    samePositiveSegment U (timePoint e p) (timePoint e q) ↔ samePositiveSegment T p q := by
  simp only [samePositiveSegment,timePoint,h.level,h.parent,e.injective.eq_iff,e.lt_iff_lt]

theorem commonMaximum {v k : ℕ} (T : MarkedSkeleton v k) (a b : Fin (v+1)) :
    ∃ c, onAncestry T c a ∧ onAncestry T c b ∧
      ∀ i, onAncestry T i a → onAncestry T i b → T.level i ≤ T.level c := by
  classical
  let S := Finset.univ.filter (fun i => onAncestry T i a ∧ onAncestry T i b)
  have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,chart_root_onAncestry T _,chart_root_onAncestry T _⟩⟩
  obtain ⟨c,hc,he⟩ := Finset.exists_mem_eq_sup' hs T.level
  obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hc
  exact ⟨c,ha,hb,fun i hi hj => he ▸ Finset.le_sup' T.level (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi,hj⟩)⟩

theorem supremumAt {v k : ℕ} (T : MarkedSkeleton v k) {a b c : Fin (v+1)} (ha : onAncestry T c a)
    (hb : onAncestry T c b) (hm : ∀ i, onAncestry T i a → onAncestry T i b → T.level i ≤ T.level c) :
    projIcc 0 1 (by norm_num) (sSup {r : ℝ | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}) =
      T.level c := by
  let S := {r : ℝ | ∃ i, onAncestry T i a ∧ onAncestry T i b ∧ r = (T.level i : ℝ)}
  have hmem : (T.level c : ℝ) ∈ S := ⟨c,ha,hb,rfl⟩
  have hbd : ∀ r ∈ S, r ≤ (T.level c : ℝ) := by rintro _ ⟨i,hi,hj,rfl⟩; exact hm i hi hj
  change projIcc 0 1 _ (sSup S) = _
  rw [le_antisymm (csSup_le ⟨_,hmem⟩ hbd) (le_csSup ⟨_,hbd⟩ hmem),projIcc_of_mem _ (T.level c).property]

theorem SameTopology.meet {v k : ℕ} {e : Level ≃o Level} {T U : MarkedSkeleton v k}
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

abbrev shiftOriginal {k : ℕ} (G : OriginalTree k) (e : Level ≃o Level) : OriginalTree k :=
  { G with level := e ∘ G.level
           schedule := ⟨e.monotone.comp_antitone G.schedule.1,(congrArg e G.schedule.2.1).trans (timeOne e),
             (congrArg e G.schedule.2.2).trans (timeZero e)⟩ }

abbrev shiftHistory {k : ℕ} (J : HistoryTree k) (e : Level ≃o Level) : HistoryTree k := by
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

def shiftMark {v : ℕ} (ranks : ℕ → ℝ) (m : HistoryMark v) : HistoryMark v :=
  { m with rank := m.rank.map (fun _ => ranks m.name) }

abbrev transportHistory {k : ℕ} (H : HistoryTree k) (e : Level ≃o Level)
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

structure HistoryFamily (I : Type) [MeasurableSpace I] (k : ℕ) where
  ref : HistoryTree k
  relevel : I → Level ≃o Level
  measurable_relevel : ∀ t, Measurable (fun i => relevel i t)
  ranks : I → ℕ → ℝ
  measurable_ranks : ∀ n, Measurable (fun i => ranks i n)

abbrev HistoryFamily.history {I : Type} [MeasurableSpace I] {k : ℕ}
    (F : HistoryFamily I k) (x : I) := transportHistory F.ref (F.relevel x) (F.ranks x)

abbrev shiftAppend {I : Type} [MeasurableSpace I] {k : ℕ} {F : HistoryFamily I k}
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

theorem shiftLocated {a : TreeAddress F.ref.vertices}
    {i : Fin (B.after.vertices+1)} (h : Located B a i) :
    Located (shiftAppend B e fixed ranks) (timePoint e a) i := by
  change timePoint e (B.keep.point (timePoint e.symm (timePoint e a))) = _
  rw [show timePoint e.symm (timePoint e a) = a from Prod.ext rfl (e.symm_apply_apply _)]
  exact congrArg (timePoint e) h

theorem shiftOutside {i : Fin (B.after.vertices+1)} (h : OutsideOld B i) :
    OutsideOld (shiftAppend B e fixed ranks) i := by
  have inv : SameTopology e.symm (F.history x).skeleton (F.history x₀).skeleton :=
    ⟨fun j => e.injective (by rw [e.apply_symm_apply,fixed]),fun _ => rfl⟩
  intro p hp he
  exact h _ ((inv.legal p).mpr hp) (timePoint_inj e he)

theorem shiftExit {i : Fin (B.after.vertices+1)} {b : Fin B.arity} (h : FreshExit B i b) :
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

theorem shiftDistinct {i j : Fin (B.after.vertices+1)} (h : DistinctExitFields B i j) :
    DistinctExitFields (shiftAppend B e fixed ranks) i j := fun he =>
  ⟨(h he).1,(congrArg e (h he).2).trans (timeOne e)⟩

theorem shiftOnly {ls : List (TreeAddress F.ref.vertices)}
    {ts : List (Fin (B.after.vertices+1))} (h : OnlyAppendVertices B ls ts) :
    OnlyAppendVertices (shiftAppend B e fixed ranks) (ls.map (timePoint e)) ts := by
  intro i
  rcases h i with he|⟨p,hp,he⟩|he
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,shiftLocated B e fixed ranks he⟩)
  · exact Or.inr (Or.inr he)

theorem shiftMarks {oldExtra newExtra : List (HistoryMark B.after.vertices)}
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

abbrev _root_.SKUpper.Route.AddressSlot.choice {v : ℕ} (s : AddressSlot v) (w : ℝ) : AddressChoice v :=
  s.sample w

def _root_.SKUpper.Route.AddressSlot.ofChoice {v : ℕ} : AddressChoice v → AddressSlot v
  | .inl i => .structural i
  | .inr (i,_) => .free i

def _root_.SKUpper.Route.AddressSlot.rank {v : ℕ} (b : AddressChoice v) : ℝ :=
  b.elim (fun _ => 0) Prod.snd

def _root_.SKUpper.Route.AddressSlot.canonical {v : ℕ} (s : AddressSlot v) (w : ℝ) : ℝ :=
  match s with
  | .structural _ => 0
  | .free _ => w

def _root_.SKUpper.Route.AddressSlot.point {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (s : AddressSlot v) (w : ℝ) : TreeAddress v :=
  choiceAddress D T (s.choice w)

def _root_.SKUpper.Route.MoveSlot.left {v k : ℕ} : MoveSlot v k → AddressSlot v
  | .oldPair _ => .structural 0
  | .oldFresh _ a | .separate a _ | .same a | .branch a => a

def _root_.SKUpper.Route.MoveSlot.right {v k : ℕ} : MoveSlot v k → AddressSlot v
  | .separate _ b => b
  | _ => .structural 0

def _root_.SKUpper.Route.MoveSlot.ofMove {v k : ℕ} : WithinMove v k → MoveSlot v k
  | .oldPair i j h => .oldPair ⟨(i,j), h⟩
  | .oldFresh i a => .oldFresh i (AddressSlot.ofChoice a)
  | .separate a b => .separate (AddressSlot.ofChoice a) (AddressSlot.ofChoice b)
  | .same a => .same (AddressSlot.ofChoice a)
  | .branch a _ => .branch (AddressSlot.ofChoice a)

def _root_.SKUpper.Route.MoveSlot.args {v k : ℕ} : WithinMove v k → ℝ × ℝ
  | .oldPair .. => (0,0)
  | .oldFresh _ a | .same a => (AddressSlot.rank a,0)
  | .separate a b => (AddressSlot.rank a,AddressSlot.rank b)
  | .branch a w => (AddressSlot.rank a,w)

theorem _root_.SKUpper.Route.AddressSlot.choice_ofChoice {v : ℕ} (b : AddressChoice v) :
    (AddressSlot.ofChoice b).choice (AddressSlot.rank b) = b := by
  rcases b with i | ⟨j,w⟩ <;> rfl

def _root_.SKUpper.Route.MoveSlot.canonical {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) : ℝ × ℝ :=
  (s.left.canonical w.1, match s with
    | .branch _ => w.2
    | _ => s.right.canonical w.2)

theorem _root_.SKUpper.Route.AddressSlot.ofChoice_choice {v : ℕ} (s : AddressSlot v) (w : ℝ) :
    AddressSlot.ofChoice (s.choice w) = s := by cases s <;> rfl

theorem _root_.SKUpper.Route.AddressSlot.rank_choice {v : ℕ} (s : AddressSlot v) (w : ℝ) :
    AddressSlot.rank (s.choice w) = s.canonical w := by cases s <;> rfl

theorem _root_.SKUpper.Route.MoveSlot.ofMove_sample {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) :
    MoveSlot.ofMove (s.sample w) = s := by
  cases s <;> simp only [MoveSlot.sample,MoveSlot.ofMove,AddressSlot.ofChoice_choice,Subtype.eta,
    Prod.eta]

theorem _root_.SKUpper.Route.MoveSlot.args_sample {v k : ℕ} (s : MoveSlot v k) (w : ℝ × ℝ) :
    MoveSlot.args (s.sample w) = s.canonical w := by
  cases s <;> simp only [MoveSlot.sample,MoveSlot.args,MoveSlot.canonical,MoveSlot.left,
    MoveSlot.right,AddressSlot.rank_choice] <;> rfl

def _root_.SKUpper.Route.MoveSlot.valid {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (s : MoveSlot v k) (w : ℝ × ℝ) : Prop :=
  match s with
  | .oldPair _ => True
  | .oldFresh _ a | .same a => legalChoice D T (a.choice w.1)
  | .separate a b => legalChoice D T (a.choice w.1) ∧ legalChoice D T (b.choice w.2)
  | .branch a => legalChoice D T (a.choice w.1) ∧ w.2 ∈ Ioo 0 (1-D.s) ∧
      (a.point D T w.1).2 < freeQuantile D w.2

theorem _root_.SKUpper.Route.AddressSlot.measurable_point {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (a : AddressSlot F.ref.vertices)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f) {w : I' → ℝ} (hw : Measurable w) :
    Measurable (fun p => (a.point D (F.history (f p)).skeleton (w p)).2) := by
  cases a with
  | structural i => exact (F.measurable_relevel (F.ref.skeleton.level i)).comp hf
  | free i => exact (QuantitativeFollowup.parisiFreeQuantile_measurable _ _).comp hw

theorem _root_.SKUpper.Route.AddressSlot.measurableSet_legal {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (a : AddressSlot F.ref.vertices)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f) {w : I' → ℝ} (hw : Measurable w) :
    MeasurableSet {p | legalChoice D (F.history (f p)).skeleton (a.choice (w p))} := by
  cases a with
  | structural => exact MeasurableSet.univ
  | free i =>
    let u := (F.measurable_relevel (F.ref.skeleton.level i)).comp hf
    let l := (F.measurable_relevel (F.ref.skeleton.level (F.ref.skeleton.parent i))).comp hf
    let z := (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp hw
    exact (hw measurableSet_Ioo).inter ((measurableSet_eq_fun z u).union
      ((measurableSet_lt (measurable_subtype_coe.comp l) (measurable_subtype_coe.comp z)).inter
        (measurableSet_lt (measurable_subtype_coe.comp z) (measurable_subtype_coe.comp u))))

theorem _root_.SKUpper.Route.MoveSlot.measurableSet_valid {I I' : Type} [MeasurableSpace I] {k : ℕ}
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

theorem _root_.SKUpper.Route.AddressSlot.measurable_coefficient {I I' : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (a : AddressSlot F.ref.vertices)
    {f : I' → I} [MeasurableSpace I'] (hf : Measurable f) {w : I' → ℝ} (hw : Measurable w) :
    Measurable (fun p => addressCoefficient D (F.history (f p)).skeleton (a.choice (w p))) := by
  cases a with
  | structural i =>
    have eq (p : I') : addressCoefficient D (F.history (f p)).skeleton
        (AddressSlot.choice (.structural i) (w p)) =
        ((outgoingCount F.ref.skeleton i : ℝ)-1) *
          cdf D (F.relevel (f p) (F.ref.skeleton.level i)) := by
      unfold addressCoefficient
      rw [ite_eq_left (show legalChoice D (F.history (f p)).skeleton
        (AddressSlot.choice (.structural i) (w p)) from True.intro)]
      rfl
    simp_rw [eq]
    exact ((Paper.parisiCDF_measurable _).comp (measurable_subtype_coe.comp
      ((F.measurable_relevel _).comp hf))).const_mul _
  | free i =>
    exact measurable_const.ite (AddressSlot.measurableSet_legal D F (.free i) hf hw) measurable_const

theorem _root_.SKUpper.Route.MoveSlot.measurable_coefficient {I I' : Type} [MeasurableSpace I] {k : ℕ}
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

abbrev Landmarks (v : ℕ) := Fin (v+1) ⊕ Fin 5
abbrev MovePattern (v : ℕ) := Bool × (Landmarks v → Landmarks v → Bool)

def _root_.SKUpper.Route.MoveSlot.landmarks {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : Landmarks F.ref.vertices → Level :=
  Sum.elim (F.history p.1).skeleton.level
    (![0, (s.left.point D (F.history p.1).skeleton p.2.1).2,
      (s.right.point D (F.history p.1).skeleton p.2.2).2, freeQuantile D p.2.2, 1])

theorem _root_.SKUpper.Route.MoveSlot.measurable_landmark {I : Type} [MeasurableSpace I] {k : ℕ}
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

def _root_.SKUpper.Route.MoveSlot.pattern {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : MovePattern F.ref.vertices :=
  (decide (s.valid D (F.history p.1).skeleton p.2),
    fun i j => decide (s.landmarks D F p i ≤ s.landmarks D F p j))

theorem measurable_decide {I : Type} [MeasurableSpace I] {Q : I → Prop}
    [∀ p, Decidable (Q p)] (h : MeasurableSet {p | Q p}) :
    Measurable (fun p => decide (Q p)) := by
  have he : (fun p => decide (Q p)) = (fun p => if Q p then true else false) := by
    funext p
    by_cases hp : Q p <;> simp [hp]
  rw [he]
  exact measurable_const.ite h measurable_const

theorem _root_.SKUpper.Route.MoveSlot.measurable_pattern {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k) :
    Measurable (s.pattern D F) :=
  (measurable_decide (s.measurableSet_valid D F measurable_fst measurable_snd)).prodMk
    (Measurable.of_eval fun i => Measurable.of_eval fun j =>
      measurable_decide (measurableSet_le (s.measurable_landmark D F i)
        (s.measurable_landmark D F j)))

abbrev Patterns {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k) :=
  Set.range (s.pattern D F)

abbrev PatternFiber {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (c : Patterns D F s) := {p : I × (ℝ × ℝ) // s.pattern D F p = c.val}

def pointPattern {I : Type} [MeasurableSpace I] {k : ℕ}
    (D : Trial) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k) (p : I × (ℝ × ℝ)) :
    Patterns D F s := ⟨s.pattern D F p,p,rfl⟩

structure MoveCell {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (c : Patterns D F s) where
  ref : PatternFiber c
  template : AddressedAppend (F.history ref.val.1)
  relevel : PatternFiber c → Level ≃o Level
  measured : ∀ t, Measurable (fun p => relevel p t)
  landmarks : ∀ p j, relevel p (s.landmarks D F ref.val j) = s.landmarks D F p.val j

def stepRank {I : Type} [MeasurableSpace I] {k : ℕ} (F : HistoryFamily I k)
    (p : I × (ℝ × ℝ)) (n : ℕ) : ℝ :=
  if n = F.ref.nextMark then p.2.1 else if n = F.ref.nextMark + 1 then p.2.2 else F.ranks p.1 n

abbrev MoveCell.output {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    {c : Patterns D F s} (C : MoveCell c) : HistoryFamily (PatternFiber c) C.template.arity :=
  ⟨C.template.after,C.relevel,C.measured,fun p => stepRank F p.val,fun n => by
    have hc : Measurable (fun p : PatternFiber c => p.val) := measurable_subtype_coe
    change Measurable (fun p : PatternFiber c => stepRank F p.val n)
    by_cases a : n = F.ref.nextMark
    · simp only [stepRank, a, ite_true]
      exact hc.snd.fst
    · by_cases b : n = F.ref.nextMark + 1
      · unfold stepRank
        simp only [if_neg a, if_pos b]
        exact hc.snd.snd
      · unfold stepRank
        simp only [if_neg a, if_neg b]
        exact (F.measurable_ranks n).comp hc.fst⟩

abbrev MoveCell.append {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    {c : Patterns D F s} (C : MoveCell c) (p : PatternFiber c) : AddressedAppend (F.history p.val.1) :=
  shiftAppend C.template (C.relevel p) (fun i => C.landmarks p (.inl i)) (stepRank F p.val)

theorem sameDecision (p q : Prop) [Decidable p] [Decidable q]
    (h : decide p = decide q) : p ↔ q := by
  apply Iff.of_eq
  simpa only [Bool.decide_iff] using congrArg (fun b : Bool => b = true) h

def cellOf {I : Type} [MeasurableSpace I] {k : ℕ}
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

def _root_.SKUpper.Route.MoveSlot.geometry {v k : ℕ} {H : HistoryTree k}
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

def _root_.SKUpper.Route.MoveSlot.marks {v k v' : ℕ} (s : MoveSlot v k) (n : ℕ)
    (w : ℝ × ℝ) (i j : Fin (v'+1)) : List (HistoryMark v') :=
  match s with
  | .oldPair _ => []
  | .oldFresh _ a | .same a => newChoiceMark n i (a.choice w.1)
  | .separate a b => newChoiceMark n i (a.choice w.1) ++ newChoiceMark (n+1) j (b.choice w.2)
  | .branch a => newChoiceMark n i (a.choice w.1) ++ [⟨n+1,some w.2,j⟩]

theorem _root_.SKUpper.Route.MoveSlot.geometry_of_canonical {D : Trial} {k : ℕ} {H : HistoryTree k}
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

theorem _root_.SKUpper.Route.MoveSlot.shift_geometry {I : Type} [MeasurableSpace I] {k : ℕ}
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

theorem _root_.SKUpper.Route.AddressSlot.shift_newMark {v v' : ℕ} (a : AddressSlot v) (n : ℕ)
    (i : Fin (v'+1)) (w₀ w : ℝ) (ranks : ℕ → ℝ) (h : ranks n = w) :
    (newChoiceMark n i (a.choice w₀)).map (shiftMark ranks) = newChoiceMark n i (a.choice w) := by
  cases a <;> simp [AddressSlot.choice,AddressSlot.sample,newChoiceMark,shiftMark,h]

theorem _root_.SKUpper.Route.MoveSlot.shift_marks {v k v' : ℕ} (s : MoveSlot v k) (n : ℕ)
    (i j : Fin (v'+1)) (w₀ w : ℝ × ℝ) (ranks : ℕ → ℝ) (h₁ : ranks n = w.1)
    (h₂ : ranks (n+1) = w.2) :
    (s.marks n w₀ i j).map (shiftMark ranks) = s.marks n w i j := by
  cases s <;> simp [MoveSlot.marks,AddressSlot.shift_newMark,shiftMark,h₁,h₂]

theorem _root_.SKUpper.Route.AddressSlot.shift_point {I : Type} [MeasurableSpace I] {k : ℕ}
    {F : HistoryFamily I k} {x₀ x : I} {D : Trial} (a : AddressSlot F.ref.vertices)
    {w₀ w : ℝ} (e : Level ≃o Level)
    (h : e ((a.point D (F.history x₀).skeleton w₀).2) = (a.point D (F.history x).skeleton w).2) :
    timePoint e (a.point D (F.history x₀).skeleton w₀) = a.point D (F.history x).skeleton w := by
  exact Prod.ext (by cases a <;> rfl) h

abbrev AllGeometry {D : Trial} (choices : SourceChoices D) :=
  ∀ k (H : HistoryTree k), CanonicalAppendGeometry (choices k H)

theorem MoveCell.geometry {I : Type} [MeasurableSpace I] {k : ℕ}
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

abbrev step {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : AddressedAppend (F.history p.1) :=
  (cellOf choices (pointPattern D F s p)).append ⟨p,rfl⟩

def sourceAt {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (x : I) :
    AddressedSource D (F.history x) where
  oldPair i j hj := step choices F (.oldPair ⟨(i,j),hj⟩) (x,0,0)
  oldFresh i a := step choices F (.oldFresh i (AddressSlot.ofChoice a)) (x,AddressSlot.rank a,0)
  separate a b := step choices F (.separate (AddressSlot.ofChoice a) (AddressSlot.ofChoice b))
    (x,AddressSlot.rank a,AddressSlot.rank b)
  same a := step choices F (.same (AddressSlot.ofChoice a)) (x,AddressSlot.rank a,0)
  branch a w := step choices F (.branch (AddressSlot.ofChoice a)) (x,AddressSlot.rank a,w)
  independent := (choices k (F.history x)).independent

theorem sourceAt_apply {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (x : I) (u : WithinMove F.ref.vertices k) :
    u.apply (H := F.history x) (sourceAt choices F x) =
      step choices F (MoveSlot.ofMove u) (x,MoveSlot.args u) := by
  cases u <;> rfl

theorem sourceAt_geometry {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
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

abbrev phaseCell {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) := cellOf choices (pointPattern D F s p)

structure SourceStage (D : Trial) {k : ℕ} (H : HistoryTree k) where
  appended : AddressedAppend H
  source : AddressedSource D appended.after

def stageAt {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (s : MoveSlot F.ref.vertices k)
    (p : I × (ℝ × ℝ)) : SourceStage D (F.history p.1) :=
  let C := phaseCell choices F s p
  ⟨C.append ⟨p,rfl⟩,sourceAt choices C.output ⟨p,rfl⟩⟩

def stageMove {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (F : HistoryFamily I k) (x : I) (u : WithinMove F.ref.vertices k) :=
  stageAt choices F (MoveSlot.ofMove u) (x,MoveSlot.args u)

theorem geometry_transport {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A B : AddressedAppend H} (e : A = B) (S : AddressedSource D A.after)
    (g : CanonicalAppendGeometry S) :
    CanonicalAppendGeometry (e ▸ S : AddressedSource D B.after) := by
  cases e
  exact g

def pipeline {I : Type} [MeasurableSpace I] {k : ℕ} {D : Trial}
    (choices : SourceChoices D) (g : AllGeometry choices) (F : HistoryFamily I k) :
    SKUpper.Route.ScheduledAppends D I k where
  base := F.history
  first := sourceAt choices F
  firstGeometry := sourceAt_geometry choices g F
  second x u := (sourceAt_apply choices F x u).symm ▸ (stageMove choices F x u).source
  secondGeometry x u := geometry_transport (sourceAt_apply choices F x u).symm _
    (sourceAt_geometry choices g
      (phaseCell choices F (MoveSlot.ofMove u) (x,MoveSlot.args u)).output ⟨(x,MoveSlot.args u),rfl⟩)

theorem sourceAt_sample {I : Type} [MeasurableSpace I] {k : ℕ}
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

theorem pipeline_sample_second {I : Type} [MeasurableSpace I] {k : ℕ}
    {D : Trial} {F : HistoryFamily I k} {s : MoveSlot F.ref.vertices k}
    (choices : SourceChoices D) (g : AllGeometry choices) (c : Patterns D F s)
    (p : PatternFiber c) (hw : s.canonical p.val.2 = p.val.2) :
    HEq ((pipeline choices g F).second p.val.1 (s.sample p.val.2))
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

end SKUpper.Marked.NativeSchedule
