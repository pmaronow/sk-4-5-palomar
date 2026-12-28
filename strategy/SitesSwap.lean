module
public import SitesGuard
public import SpineExchange
public import ShortThermalWarpNames

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
  (i : ℕ) (T U : CompactTree (Name O))

variable (b : Fin 4 → O)
local instance : DecidableEq (Name O) := Classical.decEq _

abbrev exchangeEnds (b : Fin 4 → O) := Equiv.swap (fourNames b 0) (fourNames b 3)

def OddEnds {m : ℕ} (F : (O → Configuration m) → ℝ) (b : Fin 4 → O) : Prop :=
  ∀ z : Name O → Configuration m,
    F (old (fun x => z ((exchangeEnds b).symm x))) = - F (old z)

lemma odd_delta (hb : Function.Injective b) : OddEnds (delta (n := n) b) b := by
  have hi : Function.Injective (fourNames b) := Sum.inl_injective.comp hb
  have h : (exchangeEnds b) (fourNames b 2) = fourNames b 2 :=
    Equiv.swap_apply_of_ne_of_ne (hi.ne (by decide)) (hi.ne (by decide))
  intro z
  simp only [exchangeEnds,Equiv.symm_swap]
  change overlap _ (z ((exchangeEnds b) (fourNames b 0))) (z ((exchangeEnds b) (fourNames b 2))) -
    overlap _ (z ((exchangeEnds b) (fourNames b 3))) (z ((exchangeEnds b) (fourNames b 2))) = _
  rw [h,show exchangeEnds b (fourNames b 0) = fourNames b 3 from Equiv.swap_apply_left ..,
    show exchangeEnds b (fourNames b 3) = fourNames b 0 from Equiv.swap_apply_right ..]
  exact (neg_sub _ _).symm

lemma odd_side (hb : Function.Injective b) (hx : ∀ k, x ≠ b k) (hy : ∀ k, y ≠ b k)
    (H : Configuration n × Configuration n → ℝ) : OddEnds (withSide b x y H) b := by
  have fix (z : O) (hz : ∀ k, z ≠ b k) : (exchangeEnds b).symm (.inl z) = .inl z := by
    rw [exchangeEnds,Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (fun e => hz _ (Sum.inl.inj e)) (fun e => hz _ (Sum.inl.inj e))
  intro z
  unfold withSide
  rw [odd_delta b hb z,mul_neg]
  simp only [old,fix _ hx,fix _ hy]

lemma clipped_swap (hG : OddEnds G b) (hn : T.labels.Nodup)
    (e : Rearranged T (T.rename (exchangeEnds b))) : clipped D ht G i T = 0 := by
  let E := exchangeEnds b
  have hm (c : Bool) : E.symm (mark i c) = mark i c := by
    simp only [E,exchangeEnds,Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (by simp [fourNames,mark]) (by simp [fourNames,mark])
  have h := clipped_rearranged D ht G i T _ e hn
  rw [clipped_value,clipped_value,← e.level _ _ hn,CompactTree.restore_rename,
    CompactTree.namedEval_renameTree _ _ _ _ E (by rwa [CompactTree.restore_labels])] at h
  have he : ∀ z : Name O → Configuration D.N, atPair i (fun x => z (E.symm x)) = atPair i z := by
    intro z
    simp only [atPair,hm]
  have hF : ∀ z : Name O → Configuration D.N, G (old (fun x => z (E.symm x))) = - G (old z) := hG
  simp only [he,hF,mul_neg,CompactTree.namedEval_neg] at h
  rw [clipped_value]
  linarith

lemma guarded_swap (hG : OddEnds G b)
    (e : T.labels.Nodup → Rearranged T (T.rename (exchangeEnds b))) :
    guarded Q D ht G L i T = 0 := by
  unfold guarded
  split
  next hn => simp [clipped_swap D ht G i T b hG hn (e hn)]
  · rfl

lemma guarded_star (hG : OddEnds G b) (hb : Function.Injective b) (S : Spine (Name O)) :
    guarded Q D ht G L i (S.plug (starTree b p)) = 0 :=
  guarded_swap Q D ht G L i _ b hG (S.exchange (fourNames b) (Sum.inl_injective.comp hb) p)

end
end SKSharp.Heat.Sites
