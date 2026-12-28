module
public import SKUpper.Statements.VI.ReservedClassScheduleChartsV6
public import SKUpper.Marked.RankedSchedule
public import SKUpper.Marked.NativeAppend
public import SKUpper.Marked.NativePromotion

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace SKUpper
open FourPapersCommon

structure ReservedNativeScheduleV7 (Y : Type) [MeasurableSpace Y] (k : ℕ) where
  depth : ℕ
  tree : FiniteTerminalGenealogy depth
  labels : Fin k ≃ SpinAddress tree
  time : Y → ℕ → Level
  measured : ∀ j, Measurable (fun y => time y j)
  valid : ∀ y, Antitone (time y) ∧ time y 0 = 1 ∧ time y depth = 0

namespace ReservedNativeScheduleV7

variable {Y : Type} [MeasurableSpace Y] {k : ℕ}

def original (G : ReservedNativeScheduleV7 Y k) (y : Y) : OriginalTree k :=
  ⟨G.depth, G.tree, G.time y, G.valid y, G.labels⟩

def split (G : ReservedNativeScheduleV7 Y k) (n : Fin G.depth) (q : Y → Level)
    (hq : Measurable q) (lo : ∀ y, G.time y (n.val + 1) ≤ q y)
    (hi : ∀ y, q y ≤ G.time y n.val) : ReservedNativeScheduleV7 Y k where
  depth := G.depth + 1
  tree := Subdivision.splitTree G.tree n
  labels := G.labels.trans (Subdivision.spinEquiv G.tree n)
  time := fun y => Subdivision.splitSchedule (G.time y) n.val (q y)
  measured := Subdivision.measurable_splitSchedule G.measured n.val hq
  valid y := (Subdivision.original (G.original y) n (q y) (lo y) (hi y)).schedule

theorem split_original (G : ReservedNativeScheduleV7 Y k) (n : Fin G.depth)
    (q : Y → Level) (hq : Measurable q) (lo : ∀ y, G.time y (n.val + 1) ≤ q y)
    (hi : ∀ y, q y ≤ G.time y n.val) (y : Y) :
    (G.split n q hq lo hi).original y =
      Subdivision.original (G.original y) n (q y) (lo y) (hi y) := rfl

def appendTerminal (G : ReservedNativeScheduleV7 Y k)
    (v : FiniteCascadeRecordVertex G.tree) : ReservedNativeScheduleV7 Y (k+1) where
  depth := G.depth
  tree := finiteCascadeVertexGraft v
  labels := ((finSuccEquiv' (Fin.last k)).trans (Equiv.optionCongr G.labels)).trans
    (Marked.appendEquiv v)
  time := G.time
  measured := G.measured
  valid := G.valid

theorem appendTerminal_original (G : ReservedNativeScheduleV7 Y k)
    (v : FiniteCascadeRecordVertex G.tree) (y : Y) :
    (G.appendTerminal v).original y = Marked.appendTerminal (G.original y) v := rfl

def pullback {W : Type} [MeasurableSpace W] (G : ReservedNativeScheduleV7 Y k)
    (f : W → Y) (hf : Measurable f) : ReservedNativeScheduleV7 W k where
  depth := G.depth
  tree := G.tree
  labels := G.labels
  time := fun w => G.time (f w)
  measured := fun j => (G.measured j).comp hf
  valid := fun w => G.valid (f w)

def twoCutDomain (G : ReservedNativeScheduleV7 Y k)
    (q₁ : Y → Level) (q₂ : Fin G.depth → Y → Level)
    (n : Fin G.depth) (m : Fin (G.depth + 1)) : Set Y :=
  {y | G.time y (n.val + 1) < q₁ y ∧ q₁ y ≤ G.time y n.val ∧
    Subdivision.splitSchedule (G.time y) n.val (q₁ y) (m.val + 1) < q₂ n y ∧
    q₂ n y ≤ Subdivision.splitSchedule (G.time y) n.val (q₁ y) m.val}

theorem measurableSet_twoCutDomain (G : ReservedNativeScheduleV7 Y k)
    {q₁ : Y → Level} {q₂ : Fin G.depth → Y → Level} (h₁ : Measurable q₁)
    (h₂ : ∀ n, Measurable (q₂ n)) (n : Fin G.depth) (m : Fin (G.depth + 1)) :
    MeasurableSet (G.twoCutDomain q₁ q₂ n m) := by
  have hfirst := Subdivision.measurableSet_splitCut G.measured n.val h₁
  have hsecond := Subdivision.measurableSet_splitCut
    (Subdivision.measurable_splitSchedule G.measured n.val h₁) m.val (h₂ n)
  convert hfirst.inter hsecond using 1
  ext y
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

private theorem cut_unique {d : ℕ} {level : ℕ → Level} (hm : Antitone level) {q : Level}
    {n m : Fin d} (hn : level (n.val + 1) < q ∧ q ≤ level n.val)
    (hk : level (m.val + 1) < q ∧ q ≤ level m.val) : n = m := by
  apply Fin.ext
  rcases lt_trichotomy n.val m.val with h | h | h
  · exact ((hk.2.trans_lt ((hm (Nat.succ_le_of_lt h)).trans_lt hn.1)).false).elim
  · exact h
  · exact ((hn.2.trans_lt ((hm (Nat.succ_le_of_lt h)).trans_lt hk.1)).false).elim

theorem nativePromotion_original {H : HistoryTree k} (a : TreeAddress H.vertices)
    (lo : H.skeleton.level (H.skeleton.parent a.1) < a.2) (hi : a.2 < H.skeleton.level a.1)
    (n : Fin H.original.depth) (lower : H.original.level (n.val + 1) < a.2)
    (upper : a.2 ≤ H.original.level n.val) :
    (Subdivision.nativePromotion H a lo hi).after.original =
      Subdivision.original H.original n a.2 lower.le upper := by
  let cuts := Subdivision.exists_cut (d := H.original.depth) H.original.level (q := a.2)
    (by rw [H.original.schedule.2.1]; exact a.2.property.2)
    (by rw [H.original.schedule.2.2]; exact lt_of_le_of_lt (show (0 : Level) ≤ _ from
      (H.skeleton.level _).property.1) lo)
  have hn : cuts.choose = n :=
    cut_unique H.original.schedule.1 cuts.choose_spec ⟨lower,upper⟩
  subst n
  rfl

theorem twoCutDomain_unique (G : ReservedNativeScheduleV7 Y k)
    {q₁ : Y → Level} {q₂ : Fin G.depth → Y → Level} {y : Y}
    {n n' : Fin G.depth} {m m' : Fin (G.depth + 1)}
    (h : y ∈ G.twoCutDomain q₁ q₂ n m) (h' : y ∈ G.twoCutDomain q₁ q₂ n' m') :
    n = n' ∧ m = m' := by
  have hn := cut_unique (G.valid y).1 ⟨h.1,h.2.1⟩ ⟨h'.1,h'.2.1⟩
  subst n'
  exact ⟨rfl,cut_unique (Subdivision.splitSchedule_antitone (G.valid y).1 h.1.le h.2.1)
    h.2.2 h'.2.2⟩

theorem exists_mem_twoCutDomain (G : ReservedNativeScheduleV7 Y k)
    {q₁ : Y → Level} {q₂ : Fin G.depth → Y → Level} {y : Y}
    (h₁ : 0 < q₁ y) (h₂ : ∀ n, 0 < q₂ n y) :
    ∃ n m, y ∈ G.twoCutDomain q₁ q₂ n m := by
  obtain ⟨n,hlo,hhi⟩ := Subdivision.exists_cut (d := G.depth) (G.time y)
    (q := q₁ y) ((G.valid y).2.1.symm ▸ (q₁ y).property.2)
    ((G.valid y).2.2.symm ▸ h₁)
  let S := Subdivision.original (G.original y) n (q₁ y) hlo.le hhi
  obtain ⟨m,hmlo,hmhi⟩ := Subdivision.exists_cut (d := S.depth) S.level
    (q := q₂ n y) (S.schedule.2.1.symm ▸ (q₂ n y).property.2)
    (S.schedule.2.2.symm ▸ h₂ n)
  exact ⟨n,m,hlo,hhi,hmlo,hmhi⟩

def splitTwice (G : ReservedNativeScheduleV7 Y k)
    (q₁ : Y → Level) (q₂ : Fin G.depth → Y → Level) (h₁ : Measurable q₁)
    (h₂ : ∀ n, Measurable (q₂ n)) (n : Fin G.depth) (m : Fin (G.depth + 1)) :
    ReservedNativeScheduleV7 (G.twoCutDomain q₁ q₂ n m) k := by
  let W := G.twoCutDomain q₁ q₂ n m
  let init := G.pullback (fun y : W => y.val) measurable_subtype_coe
  let first := init.split n (fun y => q₁ y.val) (h₁.comp measurable_subtype_coe)
    (fun y => y.property.1.le) (fun y => y.property.2.1)
  exact first.split m (fun y => q₂ n y.val) ((h₂ n).comp measurable_subtype_coe)
    (fun y => y.property.2.2.1.le) (fun y => y.property.2.2.2)

section Protected

variable {D : Trial} (P : ReservedPairedAppendsV3 D reservedClassExteriorV5)

def protectedSeed (tied : Bool) : ReservedNativeScheduleV7 reservedClassExteriorV5 4 where
  depth := 3
  tree := protectedTree
  labels := protectedLabels
  time := fun z => protectedSchedule (if tied then z.val.2 else z.val.1) z.val.2
  measured j := by
    rcases j with _ | _ | _ | j
    · exact measurable_const
    · cases tied
      · exact measurable_fst.comp measurable_subtype_coe
      · exact measurable_snd.comp measurable_subtype_coe
    · exact measurable_snd.comp measurable_subtype_coe
    · exact measurable_const
  valid z := by
    refine ⟨(Marked.protectedSchedule_antitone_iff _ _).2 ?_, rfl, rfl⟩
    cases tied
    · exact (P.ordered z.val z.property).2.1.le
    · exact le_rfl

theorem protectedSeed_original (tied : Bool) (z : reservedClassExteriorV5) :
    (protectedSeed P tied).original z = (P.appends tied z).base.original := by
  cases tied
  · exact ((P.strict z).property.1.choose_spec).symm
  · exact ((P.tied z).property.1.choose_spec).symm

end Protected
end ReservedNativeScheduleV7

def ReservedClassScheduleRowV6.ofNativeSchedule {D : Trial}
    {P : ReservedPairedAppendsV3 D reservedClassExteriorV5} {r : ReservedClassReadoutV5}
    (key : ReservedClassRankKeyV5) (domain : Set (key.Labels r))
    (source : domain → Marked.SourceMoves D 4)
    (source_eq : ∀ y : domain, P.moves (key.sourceKey r) y.val = some (source y))
    (measured : Measurable (fun y => (source y).coefficient))
    {k : ℕ} (G : ReservedNativeScheduleV7 domain k)
    (original : Fin 4 → Fin k) (first second : Fin k × Fin k)
    (actual : ∀ y : domain, let X := (source y).reservedSummand
      ∃ h : X.arity = k,
        cast (congrArg OriginalTree h) X.history.original = G.original y ∧
        (∀ i, Fin.cast h (X.original i) = original i) ∧
        (Fin.cast h X.first.1, Fin.cast h X.first.2) = first ∧
        (Fin.cast h X.second.1, Fin.cast h X.second.2) = second) :
    ReservedClassScheduleRowV6 D P r :=
  ⟨key,domain,source,source_eq,measured,k,G.depth,G.tree,G.labels,original,first,second,
    G.time,G.measured,G.valid,actual⟩

end SKUpper
