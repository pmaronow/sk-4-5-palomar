module
public import SKUpper.Route.Marked.ThirdNativeTerminalMove
public import SKUpper.Route.Marked.ThirdNativeExtraRoot
import SKUpper.Assemblies.VI.ReservedCanonicalMoveRelabelV9
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

open private terminal_degree_one located_level fresh_outside kept_terminals_distinct
  append_distinctFields vertex_legal old_located anc_lt
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

def TapeDrawAt (D : Trial) {n : ℕ} (r : Fin n → ℝ) (used : Finset (Fin n)) (z : Level) : Prop :=
  ∃ i ∈ used, rankDrawAt D (r i) z

def TapeDoubleAt (D : Trial) {n : ℕ} (r : Fin n → ℝ) (used : Finset (Fin n)) (z : Level) : Prop :=
  ∃ i ∈ used, ∃ j ∈ used, i ≠ j ∧ rankDrawAt D (r i) z ∧ rankDrawAt D (r j) z

def RankFunded (D : Trial) {n : ℕ} (r : Fin n → ℝ) (used : Finset (Fin n)) (W : ℝ) (z : Level) : Prop :=
  W ≤ cdf D z ∨ TapeDoubleAt D r used z

structure NativeRankState (D : Trial) (p q : Level) {n : ℕ} (r : Fin n → ℝ)
    (used : Finset (Fin n)) (W : ℝ) {k : ℕ} (H : HistoryTree k) : Prop where
  distinctFields : Function.Injective H.skeleton.terminal
  interior : ∀ i, H.skeleton.level i ≠ 0 → H.skeleton.level i ≠ 1 →
    H.skeleton.level i = p ∨ H.skeleton.level i = q ∨ TapeDrawAt D r used (H.skeleton.level i)
  zero : (¬ TapeDrawAt D r used 0) → PositiveRootMeets H
  ternary : ∀ z, z < p → z < q → HasTripleMeet H.original z → RankFunded D r used W z

theorem NativeRankState.mono {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {s t : Finset (Fin n)} {W V : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : NativeRankState D p q r s W H) (hst : s ⊆ t) (hVW : V ≤ W) :
    NativeRankState D p q r t V H := by
  have draw (z : Level) (hz : TapeDrawAt D r s z) : TapeDrawAt D r t z := by
    obtain ⟨i,hi,hx⟩ := hz
    exact ⟨i,hst hi,hx⟩
  refine ⟨h.distinctFields,fun i h0 h1 => (h.interior i h0 h1).imp_right
    (Or.imp_right (draw _)),fun hn => h.zero (fun h0 => hn (draw _ h0)),?_⟩
  intro z hZp hZq hZ
  rcases h.ternary z hZp hZq hZ with he | ⟨i,hi,j,hj,ne,a,b⟩
  · exact Or.inl (hVW.trans he)
  · exact Or.inr ⟨i,hst hi,j,hst hj,ne,a,b⟩

theorem NativeRankState.pair {D : Trial} {p q : Level} {n : ℕ} {r : Fin n → ℝ}
    {used : Finset (Fin n)} {W : ℝ} {k : ℕ} {H : HistoryTree k}
    (h : NativeRankState D p q r used W H) {i j : Fin k} (hij : i ≠ j) :
    let z := pairMeet H.original (i,j)
    z = p ∨ z = q ∨ TapeDrawAt D r used z := by
  let z := pairMeet H.original (i,j)
  let v := H.testedVertex (i,j)
  have hv : H.skeleton.level v = z := testedVertex_level H (i,j)
  have noTop : z ≠ 1 := by
    intro he
    have h1 : H.skeleton.level v = 1 := hv.trans he
    obtain ⟨ha,hb⟩ := commonPoint_ancestry H i j
    have eq (a : Fin k) (anc : onAncestry H.skeleton v (H.skeleton.terminal a)) :
        v = H.skeleton.terminal a := by
      by_contra ne
      have hh := anc_lt H.skeleton anc ne
      rw [h1,H.skeleton.ends a] at hh
      exact (lt_irrefl _ hh).elim
    exact hij (h.distinctFields ((eq i ha).symm.trans (eq j hb)))
  change z = p ∨ z = q ∨ TapeDrawAt D r used z
  by_cases h0 : z = 0
  · rw [h0]
    refine Or.inr (Or.inr ?_)
    classical
    by_contra none
    exact (h.zero none i j).ne' h0
  · rw [← hv]
    exact h.interior v (hv.trans_ne h0) (hv.trans_ne noTop)

private theorem occupied_address_not_top {D : Trial} {v k : ℕ} {T : MarkedSkeleton v k}
    (inj : Function.Injective T.terminal) {b : AddressChoice v} (occ : occupiedAddress D T b)
    (noTop : ∀ w ∈ choiceRanks b, freeQuantile D w ≠ 1) : (choiceAddress D T b).2 ≠ 1 := by
  cases b with
  | inl i =>
    intro h
    have he := terminal_degree_one T inj h
    have hc : 2 ≤ outgoingCount T i := occ
    rw [he] at hc
    omega
  | inr p => exact noTop p.2 (by simp [choiceRanks])

set_option maxHeartbeats 950000 in

theorem occupiedMove_terminal_injective {D : Trial} {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (geo : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (occ : occupiedMove D H.skeleton u) (old : Function.Injective H.skeleton.terminal)
    (noTop : ∀ w ∈ u.creationRanks, freeQuantile D w ≠ 1) :
    Function.Injective (u.apply A).after.skeleton.terminal := by
  let B := u.apply A
  cases u with
  | oldPair i j ne =>
    obtain ⟨f,s,_,_⟩ := geo.1 i j ne
    apply append_distinctFields B old (Or.inl ⟨i,f.symm⟩) (Or.inl ⟨j,s.symm⟩)
    change B.first = B.keep.spin i at f
    change B.second = B.keep.spin j at s
    rw [f,s]
    exact fun he => ne (kept_terminals_distinct B old he)
  | oldFresh i b =>
    have legal := occupiedAddress_legal occ
    obtain ⟨v,loc,hf,ex,_,_⟩ := geo.2.1 i b legal
    have htop := (located_level (reservedLegalChoice_addressV9 D H.skeleton b legal) loc).trans_ne
      (occupied_address_not_top old occ noTop)
    have out := fresh_outside ex htop
    apply append_distinctFields B old (Or.inl ⟨i,hf.symm⟩) (Or.inr out)
    intro he
    apply out _ (vertex_legal H.skeleton (H.skeleton.terminal i))
    change B.first = B.keep.spin i at hf
    rw [hf] at he
    exact he ▸ old_located B i
  | separate b c =>
    have l := occupiedAddress_legal occ.1
    have r := occupiedAddress_legal occ.2
    obtain ⟨u,v,lu,lv,f,s,d,_,_⟩ := geo.2.2.1 b c l r
    have htop₀ := (located_level (reservedLegalChoice_addressV9 D H.skeleton b l) lu).trans_ne
      (occupied_address_not_top old occ.1 (fun w hw => noTop w (List.mem_append_left _ hw)))
    have htop₁ := (located_level (reservedLegalChoice_addressV9 D H.skeleton c r) lv).trans_ne
      (occupied_address_not_top old occ.2 (fun w hw => noTop w (List.mem_append_right _ hw)))
    exact append_distinctFields B old (Or.inr (fresh_outside f htop₀))
      (Or.inr (fresh_outside s htop₁)) (fun he => htop₀ (d he).2)
  | same b =>
    have l := occupiedAddress_legal occ
    obtain ⟨v,loc,f,s,d,_,_⟩ := geo.2.2.2.1 b l
    have htop := (located_level (reservedLegalChoice_addressV9 D H.skeleton b l) loc).trans_ne
      (occupied_address_not_top old occ noTop)
    exact append_distinctFields B old (Or.inr (fresh_outside f htop))
      (Or.inr (fresh_outside s htop)) (fun he => htop (d he).2)
  | branch b w =>
    obtain ⟨v,z,loc,out,lv,_,_,f,s,d,_,_⟩ := geo.2.2.2.2.1 b w
      (occupiedAddress_legal occ.1) occ.2.1 occ.2.2
    have htop := lv.trans_ne (noTop w (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
    exact append_distinctFields B old (Or.inr (fresh_outside f htop))
      (Or.inr (fresh_outside s htop)) (fun he => htop (d he).2)

end SKUpper.Route.MarkedHeat.ThirdNative
