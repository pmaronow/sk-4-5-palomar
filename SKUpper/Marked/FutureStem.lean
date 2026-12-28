module
public import SKUpper.Marked.PromotionAppend
import all SKUpper.Marked.GenealogyHistoryAppend
import all SKUpper.Marked.GenealogyAppendPoints

@[expose] public section
noncomputable section
namespace SKUpper
namespace SourceConstruction

theorem keep_vertex_injective {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} (K : KeepsHistory H J) :
    Function.Injective K.vertex :=
  fun i j h => H.vertexKeyInjective ((K.vertex_key i).symm.trans ((congrArg J.vertexKey h).trans (K.vertex_key j)))

def composeKeep {k l m : ℕ} {H : HistoryTree k} {J : HistoryTree l} {L : HistoryTree m}
    (F : KeepsHistory H J) (G : KeepsHistory J L) : KeepsHistory H L where
  spin := G.spin ∘ F.spin
  spin_injective := G.spin_injective.comp F.spin_injective
  vertex := G.vertex ∘ F.vertex
  vertex_key := fun i => (G.vertex_key _).trans (F.vertex_key i)
  point := G.point ∘ F.point
  point_injective := fun _ _ hx hy h => F.point_injective _ _ hx hy
    (G.point_injective _ _ (F.legality _ hx) (F.legality _ hy) h)
  keep_vertex := fun i => (congrArg G.point (F.keep_vertex i)).trans (G.keep_vertex _)
  same_time := fun _ h => (G.same_time _ (F.legality _ h)).trans (F.same_time _ h)
  legality := fun a h => G.legality _ (F.legality a h)
  ancestry := fun _ _ ha hb => (G.ancestry _ _ (F.legality _ ha) (F.legality _ hb)).trans (F.ancestry _ _ ha hb)
  terminals := fun i => (congrArg G.vertex (F.terminals i)).trans (G.terminals _)

def OffImage {k l : ℕ} {H : HistoryTree k} {J : HistoryTree l} (K : KeepsHistory H J)
    (j : Fin (J.vertices+1)) : Prop :=
  ∀ b, legalAddress H.skeleton b → K.point b ≠ (j,J.skeleton.level j)

theorem OffImage.map {k l m : ℕ} {H : HistoryTree k} {J : HistoryTree l} {L : HistoryTree m}
    {F : KeepsHistory H J} (G : KeepsHistory J L) {j : Fin (J.vertices+1)} (h : OffImage F j) :
    OffImage (composeKeep F G) (G.vertex j) := by
  intro b hb he
  exact h b hb (G.point_injective _ _ (F.legality _ hb) (Or.inl rfl) (he.trans (G.keep_vertex j).symm))

structure FutureStem {k : ℕ} (H : HistoryTree k) (i : Fin (H.vertices+1)) (q : Level) where
  after : HistoryTree (k+1)
  keep : KeepsHistory H after
  fresh : Fin (k+1)
  fresh_spin : ∀ j, keep.spin j ≠ fresh
  exhaust : ∀ j, (∃ a, keep.spin a = j) ∨ j = fresh
  fork : Fin (after.vertices+1)
  time : after.skeleton.level fork = q
  off : OffImage keep fork
  nonroot : fork ≠ 0
  parent : after.skeleton.parent fork = keep.vertex i
  exitAtOne : q = 1 → after.skeleton.terminal fresh = fork
  exitBeforeOne : q ≠ 1 → let t := after.skeleton.terminal fresh
    t ≠ 0 ∧ after.skeleton.parent t = fork ∧ OffImage keep t
  vertices : ∀ j, (∃ a, keep.vertex a = j) ∨ j = fork ∨ j = after.skeleton.terminal fresh

private theorem nonroot_of_pos {v k : ℕ} (T : MarkedSkeleton v k) {i : Fin (v+1)}
    (h : (0 : Level) < T.level i) : i ≠ 0 := by
  rintro rfl
  exact (lt_irrefl 0) (T.rootLevel ▸ h)

theorem futureStem_of_structuralPromotion (promote : StructuralInteriorPromotionStatement) {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices+1)) (q : Level) (hi : H.skeleton.level i < q) :
    Nonempty (FutureStem H i q) := by
  let J := StructuralGraft.history H i
  let K := StructuralGraft.keep H i
  let l := Fin.last k
  let t := J.skeleton.terminal l
  let A := H.skeleton.attachTerminal i
  have hi1 : H.skeleton.level i ≠ 1 :=
    (lt_of_lt_of_le hi (show q ≤ 1 from q.property.2)).ne
  have hx := A.exit
  rw [ite_eq_right hi1] at hx
  have hpar : J.skeleton.parent t = K.vertex i := hx.1
  have hlev : J.skeleton.level (K.vertex i) = H.skeleton.level i := A.keepLevel i
  have tend : J.skeleton.level t = 1 := J.skeleton.ends l
  have offarm (r : Level) (a : TreeAddress H.vertices) : K.point a ≠ (t,r) :=
    fun he => hx.2.1 a.1 (congrArg Prod.fst he.symm)
  have toff : OffImage K t := fun b _ => offarm _ b
  have tn : t ≠ 0 := nonroot_of_pos J.skeleton (tend.symm ▸ (show (0 : ℝ) < 1 by norm_num))
  have hsel : ∀ j, (∃ a, K.spin a = j) ∨ j = l := by
    intro j
    induction j using Fin.lastCases with
    | last => exact Or.inr rfl
    | cast a => exact Or.inl ⟨a,rfl⟩
  by_cases hq : q = 1
  · refine ⟨⟨J,K,l,fun j => Fin.castSucc_ne_last j,hsel,t,tend.trans hq.symm,toff,tn,hpar,
      fun _ => rfl,fun he => (he hq).elim,?_⟩⟩
    intro j
    rcases A.allVertices j with h | e
    · exact Or.inl h
    · exact Or.inr (Or.inl e)
  have hlow : J.skeleton.level (J.skeleton.parent t) < q := hpar ▸ hlev.symm ▸ hi
  have hhigh : q < J.skeleton.level t := tend.symm ▸ lt_of_le_of_ne q.property.2 hq
  obtain ⟨P⟩ := promote (k+1) J (t,q) hlow hhigh
  let F := composeKeep K P.keep
  have hp : legalAddress J.skeleton (t,q) := Or.inr ⟨hlow,hhigh⟩
  have ptime : P.after.skeleton.level P.inserted = q := by
    have h := P.keep.same_time (t,q) hp
    rw [P.position] at h
    exact h
  have poff : OffImage F P.inserted := by
    intro b hb he
    exact offarm q b (P.keep.point_injective _ _ (K.legality b hb) hp (he.trans P.position.symm))
  have pterm : P.after.skeleton.terminal (P.keep.spin l) = P.keep.vertex t := (P.keep.terminals l).symm
  refine ⟨⟨P.after,F,P.keep.spin l,fun j he => Fin.castSucc_ne_last j (P.keep.spin_injective he),?_,
    P.inserted,ptime,poff,nonroot_of_pos _ (ptime.symm ▸ lt_of_le_of_lt (H.skeleton.level i).property.1 hi),
    P.parents.1.trans (congrArg P.keep.vertex hpar),fun he => (hq he).elim,?_,?_⟩⟩
  · intro j
    rcases hsel j with ⟨a,ha⟩ | rfl
    · exact Or.inl ⟨a,(congrArg P.keep.spin ha).trans (P.spin j)⟩
    · exact Or.inr (P.spin l).symm
  · intro _
    rw [pterm]
    exact ⟨nonroot_of_pos _ (by
      have he := P.keep.same_time (t,J.skeleton.level t) (Or.inl rfl)
      rw [P.keep.keep_vertex,tend] at he
      change P.after.skeleton.level (P.keep.vertex t) = 1 at he
      rw [he]
      exact (show (0 : ℝ) < 1 by norm_num)),P.parents.2, OffImage.map P.keep toff⟩
  · intro j
    rcases P.vertices j with ⟨b,hb⟩ | e
    · rcases A.allVertices b with ⟨c,hc⟩ | hc
      · exact Or.inl ⟨c,(congrArg P.keep.vertex hc).trans hb⟩
      · exact Or.inr (Or.inr (hb.symm.trans ((congrArg P.keep.vertex hc).trans pterm.symm)))
    · exact Or.inr (Or.inl e)

theorem futureStem_of_promotion (promote : StrictInteriorPromotionStatement) {k : ℕ} (H : HistoryTree k)
    (i : Fin (H.vertices+1)) (q : Level) (hi : H.skeleton.level i < q) :
    Nonempty (FutureStem H i q) :=
  futureStem_of_structuralPromotion (structuralInterior_of_marked promote) H i q hi

end SourceConstruction
end SKUpper
