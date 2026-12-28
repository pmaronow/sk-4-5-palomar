module
public import LowerTwoPass
public import LowerGlobalFromFlanks
public import LowerReplicaMoments
public import LowerSupport

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper
open scoped ENNReal

namespace SKSharp
noncomputable section
open SKSharp.Path SKSharp.LowerTruncation

set_option maxHeartbeats 1500000

theorem signed_global_estimates {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ H : ℝ, 0 < H ∧ ∀ (A : ℝ) (m : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (b : ℝ), 1 ≤ b →
      ∀ {D : Trial} {i : ℕ} {l : Fin i → ℝ} {B M L δ R : ℝ}
          (_design : Design D J l B M L δ R) {v : Fin i → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ v →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        R ≤ radius n → defect D ≤ A*(radius n)^2 →
        ∀ q : Level, (q:ℝ) ≤ J.q →
          |expectedSelfOverlap D q-(q:ℝ)| ≤ H*Real.sqrt (radius n) ∧
          (law D).real {ω | H*Real.sqrt (radius n) < |centeredSelf D q ω|} ≤ radius n^m ∧
          (law D).real {ω | H*Real.sqrt (radius n) < |xi D q ω|} ≤ radius n^m ∧
          (replicaLaw D q).real {ω | H*Real.sqrt (radius n) < |centeredOverlap D q ω|} ≤ radius n^m := by
  obtain ⟨κ,U,V,hκ,hU,hV,hWindows⟩ := signed_windowGeometry hβ J
  obtain ⟨C₁,hC₁,hTop⟩ := TwoCopy.trial_selfOverlap_tail hβ J
  obtain ⟨C₂,hC₂,hg⟩ := trialUpperMean hβ J
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨6*(4*(C+4)+24),by positivity,?_⟩
  intro A m
  let M₀ := m+2
  let k := 3*M₀
  let A₀ := 10*(k.factorial:ℝ)*(54/(β^2*κ^2))^k
  have hβ₀ := zero_lt_one.trans hβ
  have hSlow := two_pass_flanks (B₀:=A) hβ J.top hκ hU.le hV.le k
  filter_upwards [eventually_ge_atTop (2:ℕ),hTop M₀,hg,hSlow,
    parameter_small_multiple (A:=4/(1-J.q)) (p:=32) (by decide),
    parameter_small_multiple (A:=1/(2*κ)) (p:=224) (by decide),
    parameter_small_multiple (A:=A₀) (p:=k) (by dsimp [k,M₀]; omega),
    parameter_small_multiple (A:=32) (p:=128) (by decide)] with n hn hnT hnG hnS hnH hnF hnE hnPow
  intro b hb D i l B M L δ R d v hf hN hρ hs hR hD q hq
  let t := parameter n
  let r := radius n
  let h := t^32
  let ε := ENNReal.ofReal (r^M₀)
  have hn' : 0 < n := by omega
  have hN' : 2 ≤ D.N := hN.symm ▸ hn
  have ht := parameter_pos hn'
  have ht₁ := parameter_le hn'
  have hh : 0 < h := pow_pos ht 32
  have hr : 0 < r := radius_pos hn'
  have hρ' : 0 < D.ρ := hρ.symm ▸ pow_pos hr 2
  have hβD : 1 < D.β := d.beta.symm ▸ hβ
  have htr : t^64 = r := parameter_pow n
  have hhr : h = Real.sqrt r := parameter_sqrt n
  have hrh : r ≤ h := by
    rw [← htr]
    exact pow_le_pow_of_le_one ht.le ht₁ (by decide)
  have hUpper : J.q+4*h ≤ 1 := by
    have hp : 0 < 1-J.q := sub_pos.mpr J.top.2
    have he : (4/(1-J.q))*h = 4*h/(1-J.q) := by ring
    change (4/(1-J.q))*h ≤ (1:ℝ) at hnH
    rw [he] at hnH
    linarith only [(div_le_iff₀ hp).mp hnH]
  have hs' : D.s ≤ r^4 := by
    rw [hs]
    change (r^4/b^10)/β ≤ r^4
    exact (div_le_self (by positivity) hβ.le).trans (div_le_self (by positivity) (one_le_pow₀ hb))
  have hFloor : D.s/(2*κ) ≤ h := by
    refine (div_le_div_of_nonneg_right hs' (by positivity)).trans ?_
    rw [← htr,← pow_mul]
    change t^256/(2*κ) ≤ h
    have hEq : t^256/(2*κ) = ((1/(2*κ))*t^224)*h := by
      rw [show (256:ℕ)=224+32 by decide,pow_add]
      dsimp [h]
      ring
    exact (le_of_eq hEq).trans (mul_le_of_le_one_left hh.le hnF)
  have F := hWindows d hf hh hFloor (hR.trans hrh)
  have hRaw := hnS hN d.beta hρ hD F
  have hε : ENNReal.ofReal (t^(25*(k+2))) ≤ ε := by
    apply ENNReal.ofReal_le_ofReal
    rw [← htr,← pow_mul]
    exact pow_le_pow_of_le_one ht.le ht₁ (by dsimp [k,M₀]; omega)
  have hFlank : FlankControl D J.q h h ε := by
    refine ⟨?_⟩
    intro a ha ha'
    obtain ⟨π,hπ,hmean,htail⟩ := hRaw.window a ha ha'
    exact ⟨π,hπ,hmean,fun q' => (htail q').trans hε⟩
  have hT (q' : Level) : (law D) {ω | J.q+C*h < ‖x D q' ω‖^2} ≤ ε := by
    let S : Set (Sample D) := {z | J.q+C₁*Real.sqrt r ≤ selfOverlap D q' z}
    have hb' : (physicalLaw D) S ≤ ε :=
      LowerTruncation.ofReal_event _ (hnT b hb D hN d.beta hρ hs q')
    have hsub : {ω : Point D | J.q+C*h < ‖x D q' ω‖^2} ⊆ S := by
      intro ω hw
      change J.q+C₁*Real.sqrt r ≤ selfOverlap D q' ω
      rw [← hhr,selfOverlap_eq_normSq D q' ω]
      exact (add_le_add (le_rfl : J.q ≤ J.q) (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)).trans (le_of_lt hw)
    exact (measure_mono hsub).trans hb'
  have hG (q' : Level) : expectedSelfOverlap D q' ≤ J.q+C*h := by
    rw [hhr]
    exact (hnG b hb D hN d.beta hρ hs q').trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
  have hMass : clockMass D.N D.β D.ρ = D.β^2/t^192 := parameter_mass hn' hN hρ
  have hDclock {a b' : Level} (hb' : (b':ℝ) = (a:ℝ)+4*h) : 0 ≤ elapsedClock D a b' := by
    have he := elapsedClock_four hρ' hκ hh F.cdf_lower hb'
    exact (show 0 ≤ 8*clockMass D.N D.β D.ρ*κ^2*h^3 by rw [hMass]; positivity).trans he
  have hClk {a b' : Level} (hb' : (b':ℝ) = (a:ℝ)+4*h) :
      ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b')^k/
        ((((4*(C+4)+24)*h)/2)^2)^k) ≤ ε := by
    apply ENNReal.ofReal_le_ofReal
    have hHs : t^32 ≤ ((4*(C+4)+24)*h)/2 := by
      change h ≤ ((4*(C+4)+24)*h)/2
      nlinarith only [hh,mul_nonneg hC.le hh.le]
    refine (clock_tail_at_scale hρ' ht hκ hHs hMass F.cdf_lower hb' k).trans ?_
    rw [d.beta]
    change A₀*t^(32*k) ≤ r^M₀
    calc
      _ = (A₀*t^k)*t^(31*k) := by
        rw [show 32*k=k+31*k by omega,pow_add]
        unfold A₀
        ring
      _ ≤ t^(31*k) := mul_le_of_le_one_left (pow_nonneg ht.le _) hnE
      _ ≤ _ := by rw [← htr,← pow_mul]; exact pow_le_pow_of_le_one ht.le ht₁ (by dsimp [k]; omega)
  obtain ⟨hOne,hXi,hPair⟩ := global_from_flanks hN' hβD hρ' hh hC.le hUpper hFlank hT hG k
    hDclock hClk q hq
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
  have hW₀ : 6*(4*(C+4)+24)*Real.sqrt (radius n) = 6*W := by
    rw [← hhr]
    unfold W
    ring
  constructor
  · have he := expectedSelf_centered_flanks hN' hβD hρ' hFlank hh hC.le hG q
    rw [min_eq_left hq] at he
    refine he.trans ?_
    rw [←hhr]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) hh.le
  rw [hW₀]
  refine ⟨hE (law D) ?_,hE (law D) ?_,hE (replicaLaw D q) ?_⟩
  · exact ((measure_mono (fun _ hz => hW₁.trans_lt hz)).trans hOne).trans
      (mul_le_mul_of_nonneg_right (by norm_num) bot_le)
  · exact ((measure_mono (fun _ hz => hW₂.trans_lt hz)).trans hXi).trans (by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) bot_le)
  · exact hPair.trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) bot_le)

theorem signed_global_truncation {β : ℝ} (hβ : 1 < β) (J : Core β) :
    ∃ H : ℝ, 0 < H ∧ ∀ (A : ℝ) (m : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ (b : ℝ), 1 ≤ b →
      ∀ {D : Trial} {i : ℕ} {l : Fin i → ℝ} {B M L δ R : ℝ}
          (_design : Design D J l B M L δ R) {v : Fin i → Bool},
        Formula D.profile (J.spreadCDF D.s R) l L δ v →
        D.N = n → D.ρ = radius n^2 → D.s = (radius n^4/b^10)/β →
        R ≤ radius n → defect D ≤ A*(radius n)^2 →
        ∀ q : Level, (q:ℝ) ≤ J.q →
          (law D).real {ω | H*Real.sqrt (radius n) < |centeredSelf D q ω|} ≤ radius n^m ∧
          (law D).real {ω | H*Real.sqrt (radius n) < |xi D q ω|} ≤ radius n^m ∧
          (replicaLaw D q).real {ω | H*Real.sqrt (radius n) < |centeredOverlap D q ω|} ≤ radius n^m := by
  obtain ⟨H,hH,h⟩ := signed_global_estimates hβ J
  refine ⟨H,hH,fun A m => ?_⟩
  filter_upwards [h A m] with n hn
  intro b hb D i l B M L δ R d v hf hN hρ hs hR hD q hq
  exact (hn b hb d hf hN hρ hs hR hD q hq).2

end
end SKSharp
