module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

open MeasureTheory Set SKUpper

private theorem spin_expect_sub {X : Type} {n : ℕ} (D : QuantitativeFollowup.AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : Heat.CompactTree X)
    (F : (X → QuantitativePaper.Configuration n) → ℝ) (c : ℝ) :
    Heat.CompactTree.namedEval D μ s T (fun w => F w - c) =
      Heat.CompactTree.namedEval D μ s T F - c := by
  simp only [Heat.CompactTree.namedEval]
  have := Heat.CompactShape.spinLaw_probability D μ s (Heat.CompactShape.shapeOf T).1
    (Heat.CompactShape.shapeOf T).2
  have := Heat.CompactShape.outcomeSingleton (S := QuantitativePaper.Configuration n)
    (Heat.CompactShape.shapeOf T).1
  have hA : Integrable (fun σ => F ((Heat.CompactShape.shapeOf T).1.readName σ))
      (Heat.CompactShape.spinLaw D μ s (Heat.CompactShape.shapeOf T).1
        (Heat.CompactShape.shapeOf T).2) := Integrable.of_finite
  rw [integral_sub hA (integrable_const c)]
  simp

private theorem jointExpect_sub_const {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : Heat.CompactTree (Heat.MarkedNames.Name O))
    (G : (O → QuantitativePaper.Configuration D.N) → ℝ) (c : ℝ) :
    jointExpect D ht T (fun w => G w - c) = jointExpect D ht T G - c := by
  unfold jointExpect
  exact spin_expect_sub _ _ _ T (fun w => G (fun o => w (Sum.inl o))) c

private theorem tie_algebra (f : ℝ → ℝ) (as a0 a1 Z o0 o1 os V : ℝ)
    (h0 : IntervalIntegrable f volume as a0) (h1 : IntervalIntegrable f volume as a1)
    (e0 : ∫ y in as..a0, f y = o0 - os) (e1 : ∫ y in as..a1, f y = o1 - os)
    (hV : V = ∫ y in a0..a1, (f y - Z)) :
    o1 - o0 = V + (a1 - a0) * Z := by
  have h01 : IntervalIntegrable f volume a0 a1 := h0.symm.trans h1
  have hsplit : ∫ y in a0..a1, f y = (∫ y in as..a1, f y) - (∫ y in as..a0, f y) :=
    (intervalIntegral.integral_interval_sub_left h1 h0).symm
  have hsub : ∫ y in a0..a1, (f y - Z) = (∫ y in a0..a1, f y) - ∫ y in a0..a1, Z :=
    intervalIntegral.integral_sub h01 intervalIntegrable_const
  rw [hV, hsub, hsplit, e0, e1, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem tie_core {D : Trial} {m : ℕ} {hm : 0 < m} {ht : D.ρ ∈ Ioo (0:ℝ) 1}
    {hc : WeakClock D} {T : ShortTieCharts D} (hR : ShortTieReady D m hm ht hc T)
    {j : ℕ} (hj : 0 < j) (v : Fin j → Level) (G : JointTest j D.N) (s : Level)
    (p : Bool → Level) (δ W : ℝ) (hW : 0 < W)
    (hδ : δ = ((varianceMap D (p true) : Level) : ℝ) - ((varianceMap D (p false) : Level) : ℝ))
    (hmono : ∀ i k : Fin j, i ≤ k → v i ≤ v k) (hsup : ∀ i, v i ≤ s) (hmax : ∃ i, v i = s)
    (hmem : ∀ c, (v, p c) ∈ jointDomain D j (fun x1 x2 => x1 ≤ x2))
    (hexp : ∀ c, jointExpect D ht.1 (jointTree (v, p c)) G =
      jointExpect D ht.1 (jointTree (v, s)) G)
    (hign : shortTieIgnores D G) (hign' : shortTieIgnores D (shortTieCenter D ht.1 (v, s) G)) :
    ShortTieStep D ht.1 hc T v G s p δ W := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨-, -, -, -, -, -, -, hCI, hVc⟩ := hR n
  have hlast : v (Fin.last n) = s := by
    obtain ⟨i, hi⟩ := hmax
    apply le_antisymm (hsup _)
    rw [← hi]
    exact hmono i (Fin.last n) (Fin.le_last i)
  have hCmem : ∀ c, (v, p c) ∈ jointContinuation D n (fun x1 x2 => x1 ≤ x2) := by
    intro c
    have hpw : (List.ofFn v ++ [p c]).Pairwise (fun x1 x2 => x1 ≤ x2) := (hmem c).1
    have hall : ∀ q ∈ List.ofFn v ++ [p c], q ∈ Ioo (0:Level) 1 ∩ freeSupport D := (hmem c).2
    have hA : (List.ofFn v).Pairwise (fun x1 x2 => x1 ≤ x2) :=
      (List.pairwise_append.1 hpw).1
    have hB : ∀ a ∈ List.ofFn v, a ≤ p c := fun a ha =>
      (List.pairwise_append.1 hpw).2.2 a ha (p c) (by simp)
    refine ⟨hA, fun q hq => hall q (List.mem_append_left _ hq), ?_, ?_⟩
    · exact hB _ (List.mem_ofFn.2 ⟨Fin.last n, rfl⟩)
    · exact (hall (p c) (by simp)).1.2
  have hI : ∀ c, ShortTieIntegral D hc T v G s (p c) := by
    intro c
    have h := hCI (v, p c) (hCmem c) G hign
    dsimp only at h
    rw [hlast] at h
    exact h
  have hX : ∀ c, T.terms (n + 1) ((v, p c), shortTieCenter D ht.1 (v, s) G) 1 =
      T.off (n + 1) ((v, p c), G) := by
    intro c
    rw [(hVc (v, p c) (hmem c) _ hign').1]
    exact (hVc (v, p c) (hmem c) G hign).2.1 (jointExpect D ht.1 (jointTree (v, s)) G)
  unfold ShortTieStep
  dsimp only
  refine ⟨fun c => ⟨hmem c, hexp c, hI c, ?_⟩, ?_⟩
  · have hmix := (hVc (v, p c) (hmem c) _ hign').2.2.1 W hW
    dsimp only at hmix
    unfold shortTieError
    rw [hmix]
    ring
  · have hI0 := hI false
    have hI1 := hI true
    unfold ShortTieIntegral at hI0 hI1
    dsimp only at hI0 hI1
    have key := tie_algebra _ _ _ _ (T.slope (n + 1) ((v, s), G))
      (T.off (n + 1) ((v, p false), G)) (T.off (n + 1) ((v, p true), G))
      (T.off (n + 1) ((v, s), G)) (shortTieVariation D hc T v G s (p false) (p true))
      hI0.1 hI1.1 hI0.2 hI1.2 rfl
    rw [hX true, hX false, key, ← hδ]
    by_cases h0 : δ = 0
    · have hEq : ((varianceMap D (p false) : Level) : ℝ) = ((varianceMap D (p true) : Level) : ℝ) := by
        rw [hδ] at h0
        linarith
      have hV0 : shortTieVariation D hc T v G s (p false) (p true) = 0 := by
        simp only [shortTieVariation]
        rw [hEq, intervalIntegral.integral_same]
      rw [hV0, h0]
      simp
    · have hd : δ * (shortTieVariation D hc T v G s (p false) (p true) / δ) =
          shortTieVariation D hc T v G s (p false) (p true) := by
        field_simp
      rw [mul_add, hd]
      ring

public theorem ShortStep : SKSharp.ShortStepStatement := by
  intro _ s n x Z _ u _ f w hM hS hH
  obtain ⟨-, -, -, -, hMae⟩ := hM
  obtain ⟨-, -, hSae⟩ := hS
  unfold ShortRun.HistoryLaw at hH
  have hA : 0 < x.A := lt_of_lt_of_le one_pos (ShortCase.one x)
  have hr : 0 < x.r := radius_pos (by rw [f.size]; omega)
  have hW : 0 < x.W := by
    show 0 < UpperFlank.width x.r x.A
    unfold UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hseed : 0 < u.seed := by
    unfold ShortRun.seed
    split <;> norm_num
  have hj : 0 < u.len w := by
    unfold ShortRun.len
    omega
  unfold ShortRun.Step
  filter_upwards [hMae, hSae, hH] with z hMz hSz hHz
  obtain ⟨hLow, ⟨i0, hi0⟩, hsupZ⟩ := hMz
  obtain ⟨-, -, -, -, -, -, -, hUp⟩ := hSz
  obtain ⟨hIgn, hb⟩ := hHz
  have hpw : (List.ofFn (u.past w z) ++ [u.base w z]).Pairwise (fun x1 x2 => x1 ≤ x2) :=
    hLow.1
  have hmonoList : (List.ofFn (u.past w z)).Pairwise (fun x1 x2 => x1 ≤ x2) :=
    (List.pairwise_append.1 hpw).1
  have hmono : ∀ i k : Fin (u.len w), i ≤ k → u.past w z i ≤ u.past w z k := by
    intro i k hik
    rcases lt_or_eq_of_le hik with h | h
    · exact List.pairwise_ofFn.1 hmonoList h
    · rw [h]
  have hexp : ∀ c : Bool,
      jointExpect x.D f.ht.1 (jointTree (u.past w z, u.p w.length c z)) (u.raw f w z) =
        jointExpect x.D f.ht.1 (jointTree (u.past w z, u.base w z)) (u.raw f w z) := by
    intro c
    obtain ⟨-, h0, -⟩ := hb c
    have h0' : jointExpect x.D f.ht.1 (jointTree (u.past w z, u.p w.length c z))
        (fun σ => u.raw f w z σ -
          jointExpect x.D f.ht.1 (jointTree (u.past w z, u.base w z)) (u.raw f w z)) = 0 := h0
    have hsub := jointExpect_sub_const x.D f.ht.1 (jointTree (u.past w z, u.p w.length c z))
      (u.raw f w z) (jointExpect x.D f.ht.1 (jointTree (u.past w z, u.base w z)) (u.raw f w z))
    rw [h0'] at hsub
    linarith
  have hδ : u.δ w.length z =
      ((varianceMap x.D (u.p w.length true z) : Level) : ℝ) -
        ((varianceMap x.D (u.p w.length false z) : Level) : ℝ) := by
    simp [ShortRun.δ, ShortRun.p, shortClockGap, UpperFlank.upperChoiceShift]
  have hign' : shortTieIgnores x.D
      (shortTieCenter x.D f.ht.1 (u.past w z, u.base w z) (u.raw f w z)) := (hb false).1
  exact tie_core f.ready hj (u.past w z) (u.raw f w z) (u.base w z)
    (fun b => u.p w.length b z) (u.δ w.length z) x.W hW hδ hmono (fun i => hsupZ i)
    ⟨i0, hi0.symm⟩ hUp hexp hIgn hign'

end SKSharp.Short.Proofs
