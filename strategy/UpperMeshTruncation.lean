module
public import UpperMeshTrial
public import UpperContactRoom

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SpinGlass Filter Set SKUpper
open scoped Classical Topology NNReal ENNReal

namespace SKSharp.Path
noncomputable section
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true

open LowerTruncation

theorem mesh_clock_scale {t T a : ℝ} (ht : 0 < t) (hT : 432/t^14 ≤ T)
    (ha : t^2 ≤ a) (k : ℕ) :
    10*k.factorial*(432/T)^k/(a^2)^k ≤ 10*k.factorial*t^(10*k) := by
  have hT' := (by positivity : 0 < 432/t^14).trans_le hT
  have hE : 432/T ≤ t^14 := (div_le_iff₀ hT').mpr
    ((div_le_iff₀ (by positivity : 0 < t^14)).mp hT |>.trans_eq (mul_comm _ _))
  have hH : (432/T)/(a^2) ≤ t^10 := by
    refine (div_le_div₀ (by positivity) hE (by positivity : 0 < (t^2)^2)
      (pow_le_pow_left₀ (sq_nonneg _) ha 2)).trans_eq ?_
    field_simp
  rw [mul_div_assoc,← div_pow,pow_mul t 10 k]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH k) (by positivity)

theorem mesh_truncation_all {β : ℝ} (hβ : 1 < β) :
    ∃ H : ℝ, 0 < H ∧ ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ parameter n^32 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
        let D := atProfile O μ
        ∀ q ∈ freeSupport D,
          (law D).real {ω | H*parameter n^2 < |centeredSelf D q ω|} ≤ radius n^m ∧
          (law D).real {ω | H*parameter n^2 < |xi D q ω|} ≤ radius n^m ∧
          (replicaLaw D q).real {ω | H*parameter n^2 < |centeredOverlap D q ω|} ≤ radius n^m := by
  obtain ⟨J⟩ := hasCore hβ
  obtain ⟨C,hC,hTop⟩ := TwoCopy.upper_top_control hβ J
  refine ⟨6*(4*(C+4)+24),by positivity,fun m => ?_⟩
  let M₀ := m+2
  let k := 8*M₀
  filter_upwards [eventually_ge_atTop (2:ℕ),mesh_trial hβ J,mesh_score_small M₀,hTop M₀,
    parameter_small_multiple (A := (C+8)/(1-J.q)) (p := 2) (by decide),
    parameter_small_multiple (A := 10*k.factorial) (p := k) (by unfold k M₀; omega),
    parameter_small_multiple (A := 32) (p := 128) (by decide)] with n hn hnM hnS hnT hnH hnE hnPow
  intro ρ hρ hρ' O hO ho μ hp
  dsimp only
  intro q hq
  let D := atProfile O μ
  let t := parameter n
  let r := radius n
  let h := t^2
  let ε := ENNReal.ofReal (r^M₀)
  have hn' : 0 < n := by omega
  have hN : D.N = n := hO.1
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have ht : 0 < t := parameter_pos hn'
  have ht₁ : t ≤ 1 := parameter_le hn'
  have hh : 0 < h := pow_pos ht 2
  have hr : 0 < r := radius_pos hn'
  have hβD : D.β = β := hO.2.1
  have hDρ : D.ρ = ρ := hO.2.2.1
  have htr : t^64 = r := parameter_pow n
  have G := hnM ρ hρ hρ' O hO ho μ hp
  have hFlank := G.flanks ht hN' hp.1 (64*M₀) hnS
  have hT := hnT D hN hβD (by rwa [hDρ]) (by rwa [hDρ]) hO.2.2.2
  have hUpper : J.q+C*h+8*h ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr J.top.2),one_mul] at hnH
    change (C+8)*h ≤ _ at hnH
    linarith only [hnH]
  have hroom := contact_room hp hUpper (fun p => (hT p).1) q hq
  have htime {a b : Level} (hb : (b:ℝ) = (a:ℝ)+4*h) : 432/t^14 ≤ elapsedClock D a b :=
    G.elapsed ht (by change h ≤ _; linarith only [hb,hh,a.prop.1])
      (by have hsm : t^19 ≤ h/2 := G.small; linarith only [hb,hh,hsm])
  have hClk {a b : Level} (hb : (b:ℝ) = (a:ℝ)+4*h) :
      ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b)^k/
        ((((4*(C+4)+24)*h)/2)^2)^k) ≤ ε := by
    apply ENNReal.ofReal_le_ofReal
    have hHs : h ≤ ((4*(C+4)+24)*h)/2 := by nlinarith only [hh,mul_nonneg hC.le hh.le]
    refine (mesh_clock_scale ht (htime hb) hHs k).trans ?_
    calc
      _ = (10*k.factorial*t^k)*t^(9*k) := by rw [mul_assoc (10*(k.factorial:ℝ)) (t^k),← pow_add]; congr 2; omega
      _ ≤ t^(9*k) := mul_le_of_le_one_left (pow_nonneg ht.le _) hnE
      _ ≤ r^M₀ := by rw [← htr,← pow_mul]; exact pow_le_pow_of_le_one ht.le ht₁ (by unfold k; omega)
  obtain ⟨hOne,hXi,hPair⟩ := global_with_room hN' (hβD.symm ▸ hβ) hp.1 hh hC.le hFlank
    (fun p => (hT p).2) (fun p => (hT p).1) k
    (fun hb => (by positivity : 0 ≤ 432/t^14).trans (htime hb)) hClk q hroom
  let W := (4*(C+4)+24)*h
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hW₂ : 2*W ≤ 6*W := by linarith only [hW]
  have hW₁ : W ≤ 6*W := by linarith only [hW]
  have hB : 32*ε ≤ ENNReal.ofReal (r^m) := by
    rw [show (32:ℝ≥0∞) = ENNReal.ofReal 32 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    change 32*r^(m+2) ≤ r^m
    rw [pow_add,mul_comm (r^m),← mul_assoc]
    have htPow : (32:ℝ)*r^2 ≤ 1 := by
      rw [← htr,← pow_mul]
      exact hnPow
    exact mul_le_of_le_one_left (pow_nonneg hr.le m) htPow
  have hE {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {S : Set Ω}
      (hS : P S ≤ 32*ε) : P.real S ≤ r^m :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS.trans hB)).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg hr.le m))
  have hW₀ : 6*(4*(C+4)+24)*parameter n^2 = 6*W := by
    unfold W h t
    ring
  refine ⟨hE (law D) ?_,hE (law D) ?_,hE (replicaLaw D q) ?_⟩
  · exact ((measure_mono (fun _ hz => (hW₁.trans_eq hW₀.symm).trans_lt hz)).trans hOne).trans
      (mul_le_mul_of_nonneg_right (by norm_num) bot_le)
  · exact ((measure_mono (fun _ hz => (hW₂.trans_eq hW₀.symm).trans_lt hz)).trans hXi).trans (by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) bot_le)
  · exact ((measure_mono (fun _ hz => hW₀.ge.trans_lt hz)).trans hPair).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) bot_le)

theorem mesh_truncation {β : ℝ} (hβ : 1 < β) :
    ∃ H : ℝ, 0 < H ∧ ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ ρ : ℝ, hardStart n ≤ ρ → ρ ≤ parameter n^32 →
      ∀ O : Trial, AtTimeSumNode n β ρ O → Ordinary O →
      ∀ μ : Profile O.s, Penalized (atProfile O μ) (trialCenter O) →
        let D := atProfile O μ
        ∀ q ∈ freeSupport D,
          (replicaLaw D q).real {ω | H*parameter n^2 < |centeredOverlap D q ω|} ≤ radius n^m := by
  obtain ⟨H,hH,h⟩ := mesh_truncation_all hβ
  refine ⟨H,hH,fun m => ?_⟩
  filter_upwards [h m] with n hn
  exact fun ρ hρ hρ' O hO ho μ hp q hq => (hn ρ hρ hρ' O hO ho μ hp q hq).2.2

end
end SKSharp.Path
