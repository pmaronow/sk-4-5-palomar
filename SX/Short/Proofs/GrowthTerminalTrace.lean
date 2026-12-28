module
public import SX.Short.Statements.GrowthTransfer

namespace SKSharp.Short.Proofs

open MeasureTheory Filter Set
open scoped Classical

private theorem price_nonneg_aux (d j : ℕ) : 0 ≤ SKSharp.Sides.price d j := by
  unfold SKSharp.Sides.price
  positivity

private theorem price_step_aux (d j k : ℕ) (hk : 2*j+1 ≤ k) :
    SKSharp.Sides.price d j * (1 + SKSharp.Sides.price d j) ≤ SKSharp.Sides.price d k := by
  unfold SKSharp.Sides.price
  have hexp : 2*(j*(d+1)^2)+1 ≤ k*(d+1)^2 := by
    have h1 : (2*j+1)*(d+1)^2 ≤ k*(d+1)^2 := Nat.mul_le_mul_right _ hk
    have h2 : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith [h1, h2]
  have ha : (1:ℝ) ≤ (2:ℝ)^(j*(d+1)^2) := one_le_pow₀ (by norm_num)
  calc (2:ℝ)^(j*(d+1)^2) * (1 + (2:ℝ)^(j*(d+1)^2))
      ≤ (2:ℝ)^(j*(d+1)^2) * ((2:ℝ)^(j*(d+1)^2) * 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = (2:ℝ)^(2*(j*(d+1)^2)+1) := by ring
    _ ≤ (2:ℝ)^(k*(d+1)^2) := pow_le_pow_right₀ (by norm_num) hexp

private theorem closure_bound_aux {α : Type*} [TopologicalSpace α] {V U : Set α} {φ : α → ℝ}
    (hUV : U ⊆ V) (hcl : V ⊆ closure U) (hφ : ContinuousOn φ V)
    (hle : ∀ x ∈ U, φ x ≤ 0) : ∀ x ∈ V, φ x ≤ 0 := by
  intro x hx
  exact ContinuousWithinAt.closure_le (hcl hx) ((hφ x hx).mono hUV)
    (continuousWithinAt_const (b := (0:ℝ))) (fun y hy => hle y hy)

private theorem slice_contOn_aux {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {F : α × β → γ} [TopologicalSpace γ] {V : Set α} {W : Set β}
    (hF : ContinuousOn F (V ×ˢ W)) {b : β} (hb : b ∈ W) :
    ContinuousOn (fun a => F (a, b)) V :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ha => ⟨ha, hb⟩)

public theorem GrowthTerminalTrace : SKSharp.GrowthTerminalTraceStatement := by
  intro hO p j
  filter_upwards [eventually_ge_atTop (2*j+1)] with k hk
  refine Filter.Eventually.of_forall (fun N R hR => ?_)
  obtain ⟨hData, hSlope⟩ := hR
  obtain ⟨hBase, hBlocks⟩ := hData
  obtain ⟨⟨hScales, hRanks⟩, -⟩ := hBase
  obtain ⟨⟨-, hChart⟩, ⟨hInv, ⟨-, hCoef⟩⟩⟩ := hBlocks
  intro w Z hZcont hZslope
  dsimp only
  have : IsFiniteMeasure R.χ := R.χfin

  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVar, -, -, -⟩ := hScales
  obtain ⟨-, -, -, -, -, -, hχ1, -, -⟩ := hRanks
  obtain ⟨hTimes, hWeakMeas, hPw, -, -⟩ := hChart w

  obtain ⟨hcl, hcont, -⟩ := hO R.D w.n w.hn w.hN w.ht w.hc hVar w.h 3 (Finset.range 4)
    (by norm_num) (by simp)
  have hUV : w.strict ⊆ w.weak := fun x hx => ⟨hx.1.imp (fun h => h.le), hx.2⟩
  have hSl := hSlope w

  have key : ∀ t ∈ w.weak, ∀ G : JointTest w.h R.D.N,
      SKSharp.Heat.Sites.IgnoresMovingPair (D := R.D) G (none,false) (none,true) →
      |Z (t,G)| ≤ R.price j * (1 + jointExpect R.D w.ht.1 (jointTree t) (fun s => (G s)^2)) := by
    intro t ht G hG
    have hZs : ContinuousOn (fun s => Z (s,G)) w.weak :=
      slice_contOn_aux hZcont (Set.mem_univ G)
    have hLs : ContinuousOn
        (fun s => jointExpect R.D w.ht.1 (jointTree s) (fun s' => (G s')^2)) w.weak :=
      slice_contOn_aux hcont (Set.mem_univ _)
    have hφc : ContinuousOn
        (fun s => |Z (s,G)| - R.price j * (1 + jointExpect R.D w.ht.1 (jointTree s)
          (fun s' => (G s')^2))) w.weak :=
      (continuous_abs.comp_continuousOn hZs).sub
        (continuousOn_const.mul ((continuousOn_const (c := (1:ℝ))).add hLs))
    have hle : ∀ s ∈ w.strict, |Z (s,G)| - R.price j * (1 + jointExpect R.D w.ht.1
        (jointTree s) (fun s' => (G s')^2)) ≤ 0 := by
      intro s hs
      have h1 := hSl s hs G
      rw [hZslope s hs G hG]
      linarith
    have hbd := closure_bound_aux hUV hcl hφc hle t ht
    linarith

  have hfb : ∀ᵐ z ∂ R.χ, |Z (w.times z, w.full z)| ≤ R.price j * (1 + R.price j) := by
    filter_upwards [w.domain, hCoef w] with z hz hcz
    have h1 := key (w.times z) hz (w.full z) (hInv w z).2.2.1
    have h2 : jointExpect R.D w.ht.1 (jointTree (w.times z))
        (fun s => (w.full z s)^2) ≤ R.price j := hcz.2.1
    have hnn := price_nonneg_aux R.m j
    exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hnn)

  have hZm : Measurable ((w.weak ×ˢ (univ : Set (JointTest w.h R.D.N))).piecewise Z
      (fun _ => (0:ℝ))) :=
    ContinuousOn.measurable_piecewise hZcont continuousOn_const
      (MeasurableSet.prod hWeakMeas MeasurableSet.univ)
  have hgm : Measurable (fun z => (w.weak ×ˢ (univ : Set (JointTest w.h R.D.N))).piecewise Z
      (fun _ => (0:ℝ)) (w.times z, if w.times z ∈ w.weak then w.full z else fun _ => 0)) :=
    hZm.comp (hTimes.prodMk hPw)
  have hgf : (fun z => (w.weak ×ˢ (univ : Set (JointTest w.h R.D.N))).piecewise Z
      (fun _ => (0:ℝ)) (w.times z, if w.times z ∈ w.weak then w.full z else fun _ => 0))
      =ᵐ[R.χ] (fun z => Z (w.times z, w.full z)) := by
    filter_upwards [w.domain] with z hz
    have hz' : w.times z ∈ w.weak := hz
    have hite : (if w.times z ∈ w.weak then w.full z
        else (fun _ => (0:ℝ) : JointTest w.h R.D.N)) = w.full z := by
      simp [hz']
    rw [hite]
    have hmem : (w.times z, w.full z) ∈ w.weak ×ˢ (univ : Set (JointTest w.h R.D.N)) :=
      ⟨hz', Set.mem_univ _⟩
    simp [Set.piecewise_eq_of_mem, hmem]
  have hB0 : 0 ≤ R.price j * (1 + R.price j) :=
    mul_nonneg (price_nonneg_aux R.m j) (by linarith [price_nonneg_aux R.m j])
  have hgint : Integrable (fun z => (w.weak ×ˢ (univ : Set (JointTest w.h R.D.N))).piecewise Z
      (fun _ => (0:ℝ)) (w.times z, if w.times z ∈ w.weak then w.full z else fun _ => 0)) R.χ := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (R.price j * (1 + R.price j)) ?_
    filter_upwards [hfb, hgf] with z h1 h2
    simp only [Real.norm_eq_abs, h2]
    exact h1
  have hf_int : Integrable (fun z => Z (w.times z, w.full z)) R.χ := hgint.congr hgf
  refine ⟨hf_int, ?_⟩
  show ∫ z, |Z (w.times z, w.full z)| ∂ R.χ ≤ R.price k
  calc ∫ z, |Z (w.times z, w.full z)| ∂ R.χ
      ≤ ∫ _z, R.price j * (1 + R.price j) ∂ R.χ :=
        integral_mono_ae hf_int.abs (integrable_const _) hfb
    _ = R.χ.real univ * (R.price j * (1 + R.price j)) := by
        rw [integral_const, smul_eq_mul]
    _ ≤ R.price j * (1 + R.price j) := mul_le_of_le_one_left hB0 hχ1
    _ ≤ R.price k := price_step_aux R.m j k hk

end SKSharp.Short.Proofs
