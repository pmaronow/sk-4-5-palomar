module
public import SKUpper.Route.Marked.ThirdNativeTerminalEnvelope
public import SKUpper.Route.Marked.ThirdNativeTerminalHistory
import all SKUpper.Route.Marked.ThirdNativeRankPrice
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

open private cube_nonneg from SKUpper.Route.Marked.ThirdNativeRankPrice

private theorem repeated_cubeRoot_mul (D : Trial) (z : Level) :
    (∏ _ : Fin 3, cube D z ^ (1/3 : ℝ)) = cube D z := by
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.rpow_natCast,← Real.rpow_mul (cube_nonneg D z)]
  norm_num

set_option maxHeartbeats 900000 in

theorem weightedTerminalEnvelope_of_meets {D : Trial} {p q : Level} {v R W value : ℝ} {n : ℕ}
    (r : Fin n → ℝ) {used : Finset (Fin n)} (meets : Fin 3 → Level)
    (hW : W ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R)
    (origin : ∀ a, meets a = p ∨ meets a = q ∨ TapeDrawAt D r used (meets a))
    (physical : |value| ≤ R * ∏ a, cube D (meets a) ^ (1/3 : ℝ))
    (low : ∀ z, (∀ a, meets a = z) → cdf D z < v →
      |value| ≤ R * ((cutCost D 8 * (varianceMap D z : ℝ)) * cube D z) ∨ RankFunded D r used W z) :
    |W * value| ≤ R * terminalEnvelope D v p q r := by
  let labels : Fin 2 ⊕ Fin n → Level := Sum.elim (![p,q]) (fun i => freeQuantile D (r i))
  have chooseOrigin (a : Fin 3) : ∃ s : Fin 2 ⊕ Fin n, meets a = labels s ∧
      ∀ i, s = .inr i → r i ∈ activeRanks D := by
    rcases origin a with pp | qq | ⟨i,hi,active,he⟩
    · exact ⟨.inl 0,pp,by simp⟩
    · exact ⟨.inl 1,qq,by simp⟩
    · refine ⟨.inr i,he.symm,?_⟩
      intro j eq
      obtain rfl := Sum.inr.inj eq
      exact active
  choose o actual active using chooseOrigin
  rw [abs_mul,abs_of_nonneg hW.1]
  have shrink : W * |value| ≤ |value| := mul_le_of_le_one_left (abs_nonneg _) hW.2
  by_cases regular : SingleFreshRoster o
  · obtain ⟨i,h⟩ := regular
    let z := freeQuantile D (r i)
    have hi := active 0 i (h 0)
    have eq (a : Fin 3) : meets a = z := by rw [actual a,h a]; rfl
    have cubeBound : |value| ≤ R * cube D z := by
      simpa only [eq,repeated_cubeRoot_mul] using physical
    by_cases high : v ≤ cdf D z
    · exact (shrink.trans cubeBound).trans (mul_le_mul_of_nonneg_left
        (terminalEnvelope_ge_upper D v p q r i hi high) hR)
    · have small := lt_of_not_ge high
      rcases low z eq small with scalar | weight | ⟨j,_,l,_,ne,aj,al⟩
      · exact (shrink.trans scalar).trans (mul_le_mul_of_nonneg_left
          (terminalEnvelope_ge_cut D v p q r i hi small) hR)
      · calc
          _ ≤ W * (R * cube D z) := mul_le_mul_of_nonneg_left cubeBound hW.1
          _ = R * (W * cube D z) := by ring
          _ ≤ R * (cdf D z * cube D z) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right weight (cube_nonneg D z)) hR
          _ ≤ _ := mul_le_mul_of_nonneg_left (terminalEnvelope_ge_cdf D v p q r i hi small) hR
      · have distinct : ∃ t : Fin n, i ≠ t ∧ rankDrawAt D (r t) z := by
          by_cases e : i = j
          · exact ⟨l,e.trans_ne ne,al⟩
          · exact ⟨j,e,aj⟩
        obtain ⟨t,ne',ht,he⟩ := distinct
        exact (shrink.trans cubeBound).trans (mul_le_mul_of_nonneg_left
          (terminalEnvelope_ge_equal D v p q r ne' hi ht small he) hR)
  · have each (a : Fin 3) : cube D (meets a) ^ (1/3 : ℝ) =
        cubicOccurrenceRoot D p q r (o a) := by
      rw [actual a]
      cases eq : o a with
      | inl j => fin_cases j <;> rfl
      | inr j => rfl
    have estimate := terminalEnvelope_ge_regular D v p q r o regular active
    simp_rw [← each] at estimate
    exact (shrink.trans physical).trans (mul_le_mul_of_nonneg_left estimate hR)

end SKUpper.Route.MarkedHeat.ThirdNative
