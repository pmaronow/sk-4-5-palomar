module
public import SX.Short.Statements.OrderedHigh

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open scoped Classical

private theorem listAbs_add_le' {T : Type*} [MeasurableSpace T] {χ : Measure T} {f g : T → ℝ}
    (hf : Integrable f χ) (hg : Integrable g χ) :
    SKSharp.UpperFlank.listAbs χ (fun z => f z + g z) ≤
      SKSharp.UpperFlank.listAbs χ f + SKSharp.UpperFlank.listAbs χ g := by
  unfold SKSharp.UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hf.abs.add hg.abs)
    (.of_forall fun z => abs_add_le (f z) (g z))

private theorem zero_cost {T : Type*} [MeasurableSpace T] (χ : Measure T) {B : ℝ} (hB : 0 ≤ B) :
    Integrable (fun _ : T => (0:ℝ)) χ ∧ SKSharp.UpperFlank.listAbs χ (fun _ : T => (0:ℝ)) ≤ B := by
  refine ⟨?_, ?_⟩
  · exact integrable_zero _ _ _
  · unfold SKSharp.UpperFlank.listAbs
    simp [hB]

private theorem listAbs_congr' {T : Type*} [MeasurableSpace T] {χ : Measure T} {f g : T → ℝ}
    (h : f =ᵐ[χ] g) : SKSharp.UpperFlank.listAbs χ f = SKSharp.UpperFlank.listAbs χ g := by
  unfold SKSharp.UpperFlank.listAbs
  exact integral_congr_ae (h.mono fun z hz => by simp only [hz])

private theorem listAbs_const_mul' {T : Type*} [MeasurableSpace T] (χ : Measure T) (κ : ℝ)
    (f : T → ℝ) :
    SKSharp.UpperFlank.listAbs χ (fun z => κ * f z) = |κ| * SKSharp.UpperFlank.listAbs χ f := by
  unfold SKSharp.UpperFlank.listAbs
  simp only [abs_mul]
  rw [integral_const_mul]

private theorem list_cost {T : Type*} [MeasurableSpace T] {χ : Measure T} {α : Type*}
    (g : α → T → ℝ) (B : ℝ) (L : List α)
    (h : ∀ R ∈ L, Integrable (g R) χ ∧ SKSharp.UpperFlank.listAbs χ (g R) ≤ B) :
    Integrable (fun z => (L.map fun R => g R z).sum) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => (L.map fun R => g R z).sum) ≤
        (L.length : ℝ) * B := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul]
    exact zero_cost χ le_rfl
  | cons R L ih =>
    have hR := h R (by simp)
    have hL := ih (fun R' hR' => h R' (by simp [hR']))
    have e : (fun z => ((R :: L).map fun R' => g R' z).sum) =
        fun z => g R z + (L.map fun R' => g R' z).sum := by
      funext z
      simp
    rw [e]
    refine ⟨hR.1.add hL.1, ?_⟩
    refine (listAbs_add_le' hR.1 hL.1).trans ?_
    rw [List.length_cons]
    push_cast
    nlinarith [hR.2, hL.2]

private theorem list_sum_sub {α : Type*} (f g : α → ℝ) (L : List α) :
    (L.map f).sum - (L.map g).sum = (L.map fun R => f R - g R).sum := by
  induction L with
  | nil => simp
  | cons R L ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [ih]

private theorem core_bounds {s : SKSharp.ShortScope} {n : ℕ}
    (d : SKSharp.ShortOrderedData s n) (k P : ℕ) (hG : d.Good k) (hk : 2 * P ≤ k)
    (a : ℕ) (ha : a ∈ Finset.Icc 3 4) (c : SKSharp.ShortOrderedChart a)
    (hc : c.panels.length ≤ P)
    (hT0 : d.Traces false) (hT1 : d.Traces true) (hPres : d.Prescribed k)
    (hFC : d.FreshCost k) :
    d.Cost (SKSharp.shortOrderedDiff (d.freshTerm a)) ((k:ℝ)^12 * d.err k a) ∧
      ∀ b, d.Cost (fun z => d.taylor a b z - d.freshTerm a b z) ((d.W k)^25 * d.H / d.x.M) := by

  have h1k : 1 ≤ k := le_trans (by norm_num) hG.geom.large
  have hK0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hK1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast h1k
  have hKP' : 2 * (P:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hPr : (c.panels.length : ℝ) ≤ (P:ℝ) := by exact_mod_cast hc
  have hP0 : (0:ℝ) ≤ (P:ℝ) := Nat.cast_nonneg P
  have hPK : (P:ℝ) ≤ (k:ℝ) := by linarith
  have hK2 : (1:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  have hK3 : (1:ℝ) ≤ (k:ℝ)^3 := by nlinarith
  have hK4 : (k:ℝ) ≤ (k:ℝ)^4 := by nlinarith [mul_nonneg hK0 (sub_nonneg.2 hK3)]
  have hK4' : (1:ℝ) ≤ (k:ℝ)^4 := by nlinarith [mul_nonneg (sub_nonneg.2 hK3) (sub_nonneg.2 hK1)]
  have hK5 : (k:ℝ) ≤ (k:ℝ)^5 := by nlinarith [mul_nonneg hK0 (sub_nonneg.2 hK4')]
  have hKP4 : 2 * (P:ℝ) ≤ (k:ℝ)^4 := le_trans hKP' hK4
  have hPK5 : (P:ℝ) ≤ (k:ℝ)^5 := le_trans hPK hK5

  have hβ : d.D.β = s.β := d.x.time.2.1
  have hβle : s.β ≤ (k:ℝ) := hG.geom.constants.1
  have hβpos : 0 < s.β := by linarith [s.beta]
  have hα0 : 0 ≤ d.Q.alpha := (SKSharp.Heat.CompactRow.alpha_pos d.Q).le
  have hαβ : d.Q.alpha ≤ s.β ^ 2 := by
    have h1 := SKSharp.Heat.Sites.alpha_le d.Q
    have h2 : d.Q.beta = s.β := hβ
    rw [h2] at h1
    exact h1
  have hαK : d.Q.alpha ≤ (k:ℝ)^2 := by
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hβle), mul_nonneg hβpos.le (sub_nonneg.2 hβle)]
  have hWK : (k:ℝ) ≤ d.W k := by
    have hl : 0 ≤ Real.log d.x.A := Real.log_nonneg d.x.one
    have e : d.W k = (k:ℝ) * (1 + Real.log d.x.A) := rfl
    rw [e]
    nlinarith
  have hW0 : 0 ≤ d.W k := le_trans hK0 hWK
  have hA0 : 0 ≤ d.x.A := le_trans zero_le_one d.x.one
  have hr : 0 ≤ d.x.r := (SKSharp.radius_pos d.x.D.positiveSize).le
  have hH0 : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hM : 0 < d.x.M := by
    have hNpos : (0:ℝ) < (d.x.D.N : ℝ) := by exact_mod_cast d.x.D.positiveSize
    have e : d.x.M = (d.x.D.N : ℝ) * (d.x.D.β ^ 2 * d.x.D.ρ) := rfl
    rw [e]
    exact mul_pos hNpos (mul_pos (pow_pos d.x.D.positiveBeta 2) d.f.ht.1)
  have hM0 : 0 ≤ d.x.M := hM.le
  have hD2 : 0 ≤ d.D₂ := by
    unfold SKSharp.ShortOrderedData.D₂ SKSharp.Path.replicaMoment
    exact integral_nonneg fun _ => integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have herr : 0 ≤ d.err k a := by
    unfold SKSharp.ShortOrderedData.err SKSharp.ShortOrderedData.price
    have hif : 0 ≤ (if a = 1 then Real.sqrt d.D₂ else d.cut^(a-2) * d.D₂) := by
      split_ifs
      · exact Real.sqrt_nonneg _
      · exact mul_nonneg (pow_nonneg (Real.rpow_nonneg hr _) _) hD2
    have hW5 : 0 ≤ (d.W k)^5 := pow_nonneg hW0 5
    exact add_nonneg (mul_nonneg (mul_nonneg hW5 (sq_nonneg _)) hif)
      (mul_nonneg (mul_nonneg hW5 hH0) (pow_nonneg hr 10))
  have hB2 : 0 ≤ (d.W k)^12 * d.H / d.x.M :=
    div_nonneg (mul_nonneg (pow_nonneg hW0 12) hH0) hM0

  obtain ⟨kap, hkap⟩ : ∃ x : ℝ, x = (d.Q.alpha/2)^a / (a.factorial:ℝ) := ⟨_, rfl⟩
  have hkapB : |kap| ≤ (k:ℝ)^8 := by
    have ha4 : a ≤ 4 := (Finset.mem_Icc.mp ha).2
    have hfac : (1:ℝ) ≤ (a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
    have hh0 : 0 ≤ d.Q.alpha/2 := by linarith
    have hh1 : d.Q.alpha/2 ≤ (k:ℝ)^2 := by linarith
    have hnn : 0 ≤ (d.Q.alpha/2)^a / (a.factorial:ℝ) :=
      div_nonneg (pow_nonneg hh0 a) (Nat.cast_nonneg _)
    rw [hkap, abs_of_nonneg hnn]
    calc (d.Q.alpha/2)^a / (a.factorial:ℝ) ≤ (d.Q.alpha/2)^a :=
          div_le_self (pow_nonneg hh0 a) hfac
      _ ≤ ((k:ℝ)^2)^a := pow_le_pow_left₀ hh0 hh1 a
      _ ≤ ((k:ℝ)^2)^4 := pow_le_pow_right₀ hK2 ha4
      _ = (k:ℝ)^8 := by ring

  have htab : ∀ (o b : Bool) (z : SKSharp.ShortOrderedZ), d.table c o b z =
      kap * (c.panels.map fun R => if SKSharp.shortOrderedLive R (Finset.range a) ∧
        (o → SKSharp.ShortOrderedChart.fresh R (Finset.range a))
        then d.panel c R (Finset.range a) (SKSharp.shortOrderedEnd b) z else 0).sum := by
    intro o b z
    rw [hkap]
    rfl
  have hF1 : ∀ b, d.freshTerm a b =ᵐ[d.χ] d.table c true b := fun b => by
    have h := hT1 a ha c b
    simpa using h
  have hF0 : ∀ b, d.taylor a b =ᵐ[d.χ] d.table c false b := fun b => by
    have h := hT0 a ha c b
    simpa using h
  have e0 : SKSharp.shortOrderedEnd false = Prod.snd := by
    funext z
    rfl
  have e1 : SKSharp.shortOrderedEnd true = Prod.fst := by
    funext z
    rfl
  have hdiff : ∀ z : SKSharp.ShortOrderedZ, d.table c true false z - d.table c true true z =
      kap * (c.panels.map fun R => if SKSharp.shortOrderedLive R (Finset.range a) ∧
        SKSharp.ShortOrderedChart.fresh R (Finset.range a)
        then d.diff c R (Finset.range a) Prod.fst z else 0).sum := by
    intro z
    rw [htab, htab, ← mul_sub, list_sum_sub]
    congr 1
    congr 1
    apply List.map_congr_left
    intro R _
    by_cases hP : SKSharp.shortOrderedLive R (Finset.range a) ∧
        SKSharp.ShortOrderedChart.fresh R (Finset.range a)
    · simp [hP, e0, e1, SKSharp.ShortOrderedData.diff]
    · simp [hP]
  have hid : ∀ (b : Bool) (z : SKSharp.ShortOrderedZ), d.table c false b z - d.table c true b z =
      kap * (c.panels.map fun R => if SKSharp.shortOrderedLive R (Finset.range a) ∧
        ¬ SKSharp.ShortOrderedChart.fresh R (Finset.range a)
        then d.panel c R (Finset.range a) (SKSharp.shortOrderedEnd b) z else 0).sum := by
    intro b z
    rw [htab, htab, ← mul_sub, list_sum_sub]
    congr 1
    congr 1
    apply List.map_congr_left
    intro R _
    by_cases hl : SKSharp.shortOrderedLive R (Finset.range a) <;>
      by_cases hf : SKSharp.ShortOrderedChart.fresh R (Finset.range a) <;> simp [hl, hf]

  have hterm1 : ∀ R ∈ c.panels,
      Integrable (fun z => if SKSharp.shortOrderedLive R (Finset.range a) ∧
        SKSharp.ShortOrderedChart.fresh R (Finset.range a)
        then d.diff c R (Finset.range a) Prod.fst z else 0) d.χ ∧
      SKSharp.UpperFlank.listAbs d.χ (fun z => if SKSharp.shortOrderedLive R (Finset.range a) ∧
        SKSharp.ShortOrderedChart.fresh R (Finset.range a)
        then d.diff c R (Finset.range a) Prod.fst z else 0) ≤ 2 * d.err k a := by
    intro R hR
    by_cases hP : SKSharp.shortOrderedLive R (Finset.range a) ∧
        SKSharp.ShortOrderedChart.fresh R (Finset.range a)
    · have hall : c.allFresh R := by
        unfold SKSharp.ShortOrderedChart.allFresh
        exact ⟨ha, hR, hP.1, hP.2⟩
      have h := hFC c R hall
      unfold SKSharp.ShortOrderedData.Cost at h
      simp only [hP, and_self, ↓reduceIte]
      exact h
    · simp only [hP, ↓reduceIte]
      exact zero_cost d.χ (by linarith [herr])
  have hsum1 := list_cost (fun R z => if SKSharp.shortOrderedLive R (Finset.range a) ∧
      SKSharp.ShortOrderedChart.fresh R (Finset.range a)
      then d.diff c R (Finset.range a) Prod.fst z else 0) (2 * d.err k a) c.panels hterm1
  have hcost1 : SKSharp.shortOrderedDiff (d.freshTerm a) =ᵐ[d.χ]
      fun z => kap * (c.panels.map fun R => if SKSharp.shortOrderedLive R (Finset.range a) ∧
        SKSharp.ShortOrderedChart.fresh R (Finset.range a)
        then d.diff c R (Finset.range a) Prod.fst z else 0).sum := by
    filter_upwards [hF1 false, hF1 true] with z h0 h1
    simp only [SKSharp.shortOrderedDiff]
    rw [h0, h1]
    exact hdiff z
  have part1 : d.Cost (SKSharp.shortOrderedDiff (d.freshTerm a)) ((k:ℝ)^12 * d.err k a) := by
    unfold SKSharp.ShortOrderedData.Cost
    refine ⟨(hsum1.1.const_mul kap).congr hcost1.symm, ?_⟩
    rw [listAbs_congr' hcost1, listAbs_const_mul']
    have h2err : 0 ≤ 2 * d.err k a := by linarith [herr]
    have hb1 := le_trans hsum1.2 (mul_le_mul_of_nonneg_right hPr h2err)
    refine le_trans (mul_le_mul hkapB hb1 (SKSharp.UpperFlank.listAbs_nonneg _ _)
      (by positivity)) ?_
    have key1 : (k:ℝ)^8 * ((P:ℝ) * (2 * d.err k a)) ≤ (k:ℝ)^12 * d.err k a := by
      have e : (k:ℝ)^8 * ((P:ℝ) * (2 * d.err k a)) = ((k:ℝ)^8 * (2 * P)) * d.err k a := by ring
      rw [e]
      have h8 : (k:ℝ)^8 * (2 * P) ≤ (k:ℝ)^8 * (k:ℝ)^4 :=
        mul_le_mul_of_nonneg_left hKP4 (pow_nonneg hK0 8)
      calc ((k:ℝ)^8 * (2 * P)) * d.err k a ≤ ((k:ℝ)^8 * (k:ℝ)^4) * d.err k a :=
            mul_le_mul_of_nonneg_right h8 herr
        _ = (k:ℝ)^12 * d.err k a := by ring
    exact key1

  have part2 : ∀ b, d.Cost (fun z => d.taylor a b z - d.freshTerm a b z)
      ((d.W k)^25 * d.H / d.x.M) := by
    intro b
    have hterm2 : ∀ R ∈ c.panels,
        Integrable (fun z => if SKSharp.shortOrderedLive R (Finset.range a) ∧
          ¬ SKSharp.ShortOrderedChart.fresh R (Finset.range a)
          then d.panel c R (Finset.range a) (SKSharp.shortOrderedEnd b) z else 0) d.χ ∧
        SKSharp.UpperFlank.listAbs d.χ (fun z => if SKSharp.shortOrderedLive R (Finset.range a) ∧
          ¬ SKSharp.ShortOrderedChart.fresh R (Finset.range a)
          then d.panel c R (Finset.range a) (SKSharp.shortOrderedEnd b) z else 0) ≤
          (d.W k)^12 * d.H / d.x.M := by
      intro R hR
      by_cases hP : SKSharp.shortOrderedLive R (Finset.range a) ∧
          ¬ SKSharp.ShortOrderedChart.fresh R (Finset.range a)
      · have h := hPres c ha R hR hP.1 hP.2 b
        simp only [hP]
        exact h
      · simp only [hP, ↓reduceIte]
        exact zero_cost d.χ hB2
    have hsum2 := list_cost (fun R z => if SKSharp.shortOrderedLive R (Finset.range a) ∧
        ¬ SKSharp.ShortOrderedChart.fresh R (Finset.range a)
        then d.panel c R (Finset.range a) (SKSharp.shortOrderedEnd b) z else 0)
      ((d.W k)^12 * d.H / d.x.M) c.panels hterm2
    have hcost2 : (fun z => d.taylor a b z - d.freshTerm a b z) =ᵐ[d.χ]
        fun z => kap * (c.panels.map fun R => if SKSharp.shortOrderedLive R (Finset.range a) ∧
          ¬ SKSharp.ShortOrderedChart.fresh R (Finset.range a)
          then d.panel c R (Finset.range a) (SKSharp.shortOrderedEnd b) z else 0).sum := by
      filter_upwards [hF0 b, hF1 b] with z h0 h1
      rw [h0, h1]
      exact hid b z
    unfold SKSharp.ShortOrderedData.Cost
    refine ⟨(hsum2.1.const_mul kap).congr hcost2.symm, ?_⟩
    rw [listAbs_congr' hcost2, listAbs_const_mul']
    refine le_trans (mul_le_mul hkapB (le_trans hsum2.2 (mul_le_mul_of_nonneg_right hPr hB2))
      (SKSharp.UpperFlank.listAbs_nonneg _ _) (by positivity)) ?_
    have hKW : (k:ℝ)^13 ≤ (d.W k)^13 := pow_le_pow_left₀ hK0 hWK 13
    have hKP8 : (k:ℝ)^8 * (P:ℝ) ≤ (d.W k)^13 := by
      calc (k:ℝ)^8 * (P:ℝ) ≤ (k:ℝ)^8 * (k:ℝ)^5 := mul_le_mul_of_nonneg_left hPK5 (pow_nonneg hK0 8)
        _ = (k:ℝ)^13 := by ring
        _ ≤ (d.W k)^13 := hKW
    calc (k:ℝ)^8 * ((P:ℝ) * ((d.W k)^12 * d.H / d.x.M))
        = ((k:ℝ)^8 * (P:ℝ)) * ((d.W k)^12 * d.H / d.x.M) := by ring
      _ ≤ (d.W k)^13 * ((d.W k)^12 * d.H / d.x.M) :=
          mul_le_mul_of_nonneg_right hKP8 hB2
      _ = (d.W k)^25 * d.H / d.x.M := by ring
  exact ⟨part1, part2⟩

public theorem ShortOrderedTaylorSum : SKSharp.ShortOrderedTaylorSumStatement := by
  unfold SKSharp.ShortOrderedTaylorSumStatement SKSharp.ShortOrderedAlong
  intro _hN hC
  unfold SKSharp.ShortOrderedChartsStatement at hC
  obtain ⟨c3⟩ := hC 3 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
  obtain ⟨c4⟩ := hC 4 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
  obtain ⟨P, hP3, hP4⟩ : ∃ P : ℕ, c3.panels.length ≤ P ∧ c4.panels.length ≤ P :=
    ⟨c3.panels.length + c4.panels.length, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hch : ∀ a (ha : a ∈ Finset.Icc 3 4),
      ∃ c : SKSharp.ShortOrderedChart a, c.panels.length ≤ P := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
    interval_cases a
    · exact ⟨c3, hP3⟩
    · exact ⟨c4, hP4⟩
  choose cf hcf using hch
  intro s
  filter_upwards [Filter.eventually_ge_atTop (2 * P)] with k hk
  refine Filter.Eventually.of_forall fun n => ?_
  intro d _hA hG _hPan hT0 hT1 hPres hFC
  unfold SKSharp.ShortOrderedData.TaylorCost
  intro a ha
  exact core_bounds d k P hG hk a ha (cf a ha) (hcf a ha) hT0 hT1 hPres hFC

end SKSharp.Short.Proofs
