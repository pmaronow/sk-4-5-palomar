module
public import LowerMotionFlanks
public import LowerPostPrediction
public import LowerWindowScore

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.Path
noncomputable section

theorem clock_tail_at_scale {D : Trial} (hρ : 0 < D.ρ) {a b : Level}
    {t κ H : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hH : t^32 ≤ H)
    (hM : clockMass D.N D.β D.ρ = D.β^2/t^192)
    (hCDF : ∀ s ∈ Icc (0:ℝ) 1, κ*s ≤ cdf D s)
    (hb : (b:ℝ) = (a:ℝ)+4*t^32) (k : ℕ) :
    10*k.factorial*(432/elapsedClock D a b)^k/(H^2)^k ≤
      (10*k.factorial*(54/(D.β^2*κ^2))^k)*t^(32*k) := by
  have hT := elapsedClock_four hρ hκ (pow_pos ht 32) hCDF hb
  have hB : 0 < D.β := D.positiveBeta
  have hE : 0 < elapsedClock D a b := (by rw [hM]; positivity : 0 <
    8*clockMass D.N D.β D.ρ*κ^2*(t^32)^3).trans_le hT
  have hH' := (pow_pos ht 32).trans_le hH
  have hR : 432 / (elapsedClock D a b*H^2) ≤ (54/(D.β^2*κ^2))*t^32 := by
    have hTH : 8*(D.β^2/t^192)*κ^2*(t^32)^3*(t^32)^2 ≤ elapsedClock D a b*H^2 := by
      rw [hM] at hT
      exact mul_le_mul hT (pow_le_pow_left₀ (pow_nonneg ht.le 32) hH 2) (by positivity) hE.le
    calc
      _ ≤ 432/(8*(D.β^2/t^192)*κ^2*(t^32)^3*(t^32)^2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hTH
      _ = _ := by
        rw [← pow_mul,← pow_mul]
        norm_num only [Nat.reduceMul]
        field_simp; ring
  calc
    _ = 10*k.factorial*(432/(elapsedClock D a b*H^2))^k := by rw [mul_div_assoc,← div_pow,div_div]
    _ ≤ 10*k.factorial*((54/(D.β^2*κ^2))*t^32)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR _) (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul]; ring

theorem global_with_room {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    {ε e : ℝ≥0∞} (F : FlankControl D v h h ε)
    (hTop : ∀ q : Level, (law D) {ω | v+C*h < ‖x D q ω‖^2} ≤ ε)
    (hgTop : ∀ q : Level, expectedSelfOverlap D q ≤ v+C*h) (k : ℕ)
    (hElapsed : ∀ {a b : Level}, (b:ℝ) = (a:ℝ)+4*h → 0 ≤ elapsedClock D a b)
    (hClock : ∀ {a b : Level}, (b:ℝ) = (a:ℝ)+4*h →
      ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b)^k/
        ((((4*(C+4)+24)*h)/2)^2)^k) ≤ e) :
    let H := (4*(C+4)+24)*h
    ∀ q : Level, (q:ℝ)+4*h ≤ 1 →
      (law D) {ω | H < |centeredSelf D q ω|} ≤ 3*ε ∧
      (law D) {ω | 2*H < |xi D q ω|} ≤ 8*ε+e ∧
      (replicaLaw D q) {ω | 6*H < |centeredOverlap D q ω|} ≤ 19*ε+2*e := by
  let K := C+4
  let H := (4*K+24)*h
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hs (q : Level) : (law D) {ω | K*h < |‖x D q ω‖^2-min (q:ℝ) v|} ≤ 3*ε :=
    (selfOverlap_centered_tail hN hβ hρ F hh hC hTop q).trans_eq (by rw [← add_one_mul]; norm_num)
  dsimp only
  intro q hq
  have hgu := expectedSelf_centered_flanks hN hβ hρ F hh hC hgTop q
  have hcenter : (law D) {ω | H < |centeredSelf D q ω|} ≤ 3*ε := by
    have hm : {ω : Point D | H < |centeredSelf D q ω|} ⊆
        {ω | K*h < |‖x D q ω‖^2-min (q:ℝ) v|} := by
      intro ω hw
      by_contra hn
      have hc : |‖x D q ω‖^2-min (q:ℝ) v| ≤ K*h := le_of_not_gt hn
      have ht : |centeredSelf D q ω| ≤ K*h+(C+3)*h := by
        change |selfOverlap D q ω-expectedSelfOverlap D q| ≤ _
        rw [selfOverlap_eq_normSq D q ω]
        exact (abs_sub_le _ (min (q:ℝ) v) _).trans (add_le_add hc (by rwa [abs_sub_comm]))
      have hu : |centeredSelf D q ω| ≤ H := ht.trans (by dsimp [H,K]; nlinarith only [hh,mul_nonneg hC hh.le])
      exact (not_lt.mpr hu) hw
    exact (measure_mono hm).trans (hs q)
  let b : Level := ⟨(q:ℝ)+4*h,⟨by linarith only [q.prop.1,hh],hq⟩⟩
  have hb : (b:ℝ) = (q:ℝ)+4*h := rfl
  have hab : q < b := by change (q:ℝ) < b; rw [hb]; linarith only [hh]
  have hlag : (b:ℝ)-(q:ℝ) ≤ 4*h := by linarith only [hb]
  have hMotion : (law D) {ω | atypicalMotion H (x D q ω) (x D b ω)} ≤ 8*ε :=
    (motion_tail_of_flanks hN hβ hρ F hh hK q b hab.le hlag hs).trans_eq (by ring)
  have hClk := hClock (a:=q) (b:=b) hb
  have hXi := xiReplacement_tail hN hρ hab hH k hMotion
  have hComp : ENNReal.ofReal (10*k.factorial*(432/elapsedClock D q b)^k/(H^2)^k) ≤ e := by
    have hE := hElapsed (a:=q) (b:=b) hb
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left
      (by positivity) (pow_pos (sq_pos_of_pos (half_pos hH)) k)
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (half_pos hH).le (half_le_self hH.le) 2) _))).trans hClk
  have hRecon : (law D) {ω | H < |‖x D q ω‖^2-expectedSelfOverlap D q|} ≤ 3*ε := by
    have he : {ω : Point D | H < |‖x D q ω‖^2-expectedSelfOverlap D q|} =
        {ω : Point D | H < |centeredSelf D q ω|} := by
      ext ω
      change (H < |‖x D q ω‖^2-expectedSelfOverlap D q|) ↔
        (H < |selfOverlap D q ω-expectedSelfOverlap D q|)
      rw [selfOverlap_eq_normSq D q ω]
    rwa [he]
  have hReplica := replicaReplacement_tail hN hρ hab hH k hRecon hMotion
  exact ⟨hcenter,hXi.trans (add_le_add le_rfl hComp),
    hReplica.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hClk bot_le)).trans_eq (by ring))⟩

theorem global_from_flanks {D : Trial} (hN : 2 ≤ D.N) (hβ : 1 < D.β)
    (hρ : 0 < D.ρ) {v h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hv : v+4*h ≤ 1)
    {ε e : ℝ≥0∞} (F : FlankControl D v h h ε)
    (hTop : ∀ q : Level, (law D) {ω | v+C*h < ‖x D q ω‖^2} ≤ ε)
    (hgTop : ∀ q : Level, expectedSelfOverlap D q ≤ v+C*h) (k : ℕ)
    (hElapsed : ∀ {a b : Level}, (b:ℝ) = (a:ℝ)+4*h → 0 ≤ elapsedClock D a b)
    (hClock : ∀ {a b : Level}, (b:ℝ) = (a:ℝ)+4*h →
      ENNReal.ofReal (10*k.factorial*(432/elapsedClock D a b)^k/
        ((((4*(C+4)+24)*h)/2)^2)^k) ≤ e) :
    let H := (4*(C+4)+24)*h
    ∀ q : Level, (q:ℝ) ≤ v →
      (law D) {ω | H < |centeredSelf D q ω|} ≤ 3*ε ∧
      (law D) {ω | 2*H < |xi D q ω|} ≤ 8*ε+e ∧
      (replicaLaw D q) {ω | 6*H < |centeredOverlap D q ω|} ≤ 19*ε+2*e := by
  intro H q hq
  exact global_with_room hN hβ hρ hh hC F hTop hgTop k hElapsed hClock q (by linarith only [hq,hv])

end
end SKSharp.Path
