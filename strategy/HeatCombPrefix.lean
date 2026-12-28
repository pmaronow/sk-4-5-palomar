module
public import HeatCombPanel

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

variable {a b : Name O} {A V : CompactTree (Name O)}
  {u v : Level} {σ : Times}

open SKSharp.Scalar

variable {R : Route (Name O)} {L M N : CompactForest (Name O)}
  {e f l z c d : Level}

variable {τ : Times} {hn : 0<n} {hρ : D.ρ∈Ioo (0:ℝ) 1}
  {clock : WeakClock D} {mass : VarianceClockMassTransport D}
  {a₀ b₀ : O} {G : (O → Configuration D.N) → ℝ}

variable {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {g : Z → (O → Configuration D.N) → ℝ} {t : Z → Level} {γ : Z × Times → Times}
    {q : Level} {l₀ : List (Name O × ClockLevel)} {C K : ℝ}

variable {Ξ : Z → Times}

variable [Fintype O] {bs : Observations (Name O)} {I : Labels}

variable {U : Finset O}

structure PriorTest {m : ℕ} (a b : O) (U : Finset O) (G : (O → Configuration m) → ℝ) : Prop where
  left : a∉U
  right : b∉U
  supported : ∀ f g, (∀ z∈U, f z=g z) → G f=G g

omit [Fintype O] in
theorem PriorTest.side (hG : PriorTest a₀ b₀ U G) (hS : ∀ z∈U, Sum.inl z∈S.labels) :
    SideTest D S G := fun _ _ he => hG.supported _ _ (fun z hz => he _ (hS z hz))

theorem CombPanel.exterior (H : CombPanel a₀ b₀ p q bs l₀ I)
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hG : PriorTest a₀ b₀ U G) (σ : Times) :
    ∀ z∈U, Sum.inl z ∈ (S.retimeClocks σ).labels := by
  rw [Spine.retime_labels]
  intro z hz
  have h : Sum.inl z∈(historyTree a₀ b₀ p bs).labels := by
    rw [H.names]
    exact active_original _ _
  exact hf.exterior _ h (fun e => hG.left (Sum.inl.inj e ▸ hz))
    (fun e => hG.right (Sum.inl.inj e ▸ hz))

theorem CombPanel.read (ht : 0<D.ρ) (H : CombPanel a₀ b₀ p q bs l₀ I)
    (hr : R∈routes q l₀ (historyTree a₀ b₀ p bs))
    (hf : Frame R.tree p (historyTree a₀ b₀ p bs) (Sum.inl a₀) (Sum.inl b₀) S T)
    (hG : PriorTest a₀ b₀ U G) (hS : (S.retimeClocks σ).sideOrdered) :
    rawPrefixRead D (S.retimeClocks σ) G =ᵐ[law D] rawPrefixRead D ((comb bs).retimeClocks σ) G := by
  have hn := hf.names
  rw [hf.plug,Spine.plug_labels,Multiset.nodup_add] at hn
  have he := rawPrefixRead_trim D ht _ hS G U hG.supported (H.exterior D hf hG σ)
    (by rw [Spine.retime_labels]; exact hn.1) (fun z => z∈emptyNames O) (fun z _ => active_original _ z)
  rw [Spine.trimSide_retime,(H.prune hr hf).1] at he
  exact he

omit [Fintype O] in
theorem prior_retime (h : ∀ q ∈ bs.map Prod.fst, σ q=τ q) :
    (comb bs).retimeClocks σ=(comb bs).retimeClocks τ := by
  induction bs with
  | nil => rfl
  | cons z bs ih =>
    obtain ⟨q,c,d⟩ := z
    simp only [comb,Spine.retimeClocks,CompactForest.retimeClocks,retimeTwig,
      h q List.mem_cons_self,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

end
end SKSharp.Heat.Sites
