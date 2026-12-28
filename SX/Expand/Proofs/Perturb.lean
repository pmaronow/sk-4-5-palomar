module
public import SX.Expand.Statements.Chart

namespace SKSharp.Expand.Proofs

open Set Filter Topology Metric

private theorem core_strict (S : Set SKUpper.Level)
    (hS : ∀ q ∈ S, ∀ W ∈ 𝓝 q, (W ∩ S).Infinite)
    {n : ℕ} (t : Fin n → SKUpper.Level) (ht : ∀ i, t i ∈ S)
    (hmono : ∀ i k : Fin n, i < k → t i ≤ t k) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Fin n → SKUpper.Level, StrictMono u ∧ (∀ i, u i ∈ S) ∧
      ∀ i, dist (u i) (t i) < ε := by
  classical

  have hpos : ∀ i k : Fin n, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      t i < t k → 2 * δ ≤ (t k : ℝ) - (t i : ℝ) := by
    intro i k
    by_cases h : t i < t k
    · have hlt : (t i : ℝ) < (t k : ℝ) := by exact_mod_cast h
      have hgap : (0:ℝ) < ((t k : ℝ) - (t i : ℝ)) / 2 := by linarith
      filter_upwards [Ioo_mem_nhdsGT hgap] with δ hδ
      intro _
      linarith [hδ.2]
    · exact Filter.Eventually.of_forall fun δ h' => absurd h' h
  have hall : ∀ᶠ δ in 𝓝[>] (0:ℝ), (0 < δ ∧ δ < ε) ∧
      ∀ i k : Fin n, t i < t k → 2 * δ ≤ (t k : ℝ) - (t i : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hε,
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => hpos i k]
      with δ hδ hk
    exact ⟨hδ, hk⟩
  obtain ⟨δ, ⟨hδpos, hδε⟩, hδgap⟩ := hall.exists

  have hchoose : ∀ (q : SKUpper.Level) (m : ℕ), ∃ f : Fin m → SKUpper.Level,
      q ∈ S → StrictMono f ∧ ∀ r, f r ∈ ball q δ ∩ S := by
    intro q m
    by_cases hq : q ∈ S
    · obtain ⟨T, hTsub, hTcard⟩ :=
        (hS q hq (ball q δ) (ball_mem_nhds q hδpos)).exists_subset_card_eq m
      refine ⟨fun r => T.orderEmbOfFin hTcard r, fun _ =>
        ⟨(T.orderEmbOfFin hTcard).strictMono,
          fun r => hTsub (Finset.orderEmbOfFin_mem T hTcard r)⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hq⟩
  choose f hf using hchoose

  obtain ⟨M, hM⟩ : ∃ M : SKUpper.Level → ℕ,
      ∀ q, M q = (Finset.univ.filter fun k : Fin n => t k = q).card :=
    ⟨fun q => (Finset.univ.filter fun k : Fin n => t k = q).card, fun q => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : SKUpper.Level → ℕ → SKUpper.Level,
      ∀ q r, F q r = if h : r < M q then f q (M q) ⟨r, h⟩ else 0 :=
    ⟨fun q r => if h : r < M q then f q (M q) ⟨r, h⟩ else 0, fun _ _ => rfl⟩
  obtain ⟨rk, hrk⟩ : ∃ rk : Fin n → ℕ,
      ∀ i, rk i = (Finset.univ.filter fun k : Fin n => t k = t i ∧ k < i).card :=
    ⟨fun i => (Finset.univ.filter fun k : Fin n => t k = t i ∧ k < i).card, fun _ => rfl⟩
  have hrk_lt : ∀ i, rk i < M (t i) := by
    intro i
    rw [hrk i, hM (t i)]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.1
    · simp
    · simp
  have hrk_fib : ∀ i k : Fin n, i < k → t i = t k → rk i < rk k := by
    intro i k hik heq
    rw [hrk i, hrk k]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha.1.trans heq, lt_trans ha.2 hik⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨heq, hik⟩
    · simp
  have hF_mono : ∀ (q : SKUpper.Level) (a b : ℕ), q ∈ S → a < b → b < M q →
      F q a < F q b := by
    intro q a b hq hab hb
    rw [hF q a, hF q b]
    split_ifs <;> first
      | exact (hf q (M q) hq).1 (Fin.mk_lt_mk.2 hab)
      | exact absurd hb ‹_›
      | exact absurd (lt_trans hab hb) ‹_›
  have hF_mem : ∀ (q : SKUpper.Level) (a : ℕ), q ∈ S → a < M q →
      F q a ∈ ball q δ ∩ S := by
    intro q a hq ha
    rw [hF q a]
    split_ifs
    exact (hf q (M q) hq).2 _
  have hu_mem : ∀ i, F (t i) (rk i) ∈ ball (t i) δ ∩ S :=
    fun i => hF_mem (t i) (rk i) (ht i) (hrk_lt i)
  refine ⟨fun i => F (t i) (rk i), ?_, fun i => (hu_mem i).2, fun i => ?_⟩
  · intro i k hik
    show F (t i) (rk i) < F (t k) (rk k)
    rcases (hmono i k hik).lt_or_eq with hlt | heq
    · have hgap := hδgap i k hlt
      have h1 := mem_ball.1 (hu_mem i).1
      have h2 := mem_ball.1 (hu_mem k).1
      rw [Subtype.dist_eq, Real.dist_eq] at h1 h2
      obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
      obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
      have hreal : ((F (t i) (rk i) : SKUpper.Level) : ℝ) <
          ((F (t k) (rk k) : SKUpper.Level) : ℝ) := by
        linarith
      exact_mod_cast hreal
    · have e : F (t i) (rk i) = F (t k) (rk i) := congrArg (fun q => F q (rk i)) heq
      rw [e]
      exact hF_mono (t k) (rk i) (rk k) (ht k) (hrk_fib i k hik heq) (hrk_lt k)
  · have h1 := mem_ball.1 (hu_mem i).1
    exact lt_of_lt_of_le h1 hδε.le

public theorem Perturb : SKSharp.ExpPerturbStatement := by
  unfold SKSharp.ExpPerturbStatement
  intro D hD j x hx
  obtain ⟨hpair, hsup⟩ : (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D :=
    hx
  obtain ⟨t, ht⟩ : ∃ t : Fin (j + 1) → SKUpper.Level,
      t = Fin.snoc (α := fun _ => SKUpper.Level) x.1 x.2 := ⟨_, rfl⟩
  have htc : ∀ i : Fin j, t i.castSucc = x.1 i := by
    intro i
    rw [ht]
    simp
  have htl : t (Fin.last j) = x.2 := by
    rw [ht]
    simp
  have hlist : List.ofFn t = List.ofFn x.1 ++ [x.2] := by
    rw [List.ofFn_succ']
    simp only [htc, htl, List.concat_eq_append]
  have hmono : ∀ i k : Fin (j + 1), i < k → t i ≤ t k := by
    have hp : (List.ofFn t).Pairwise (· ≤ ·) := by
      rw [hlist]
      exact hpair
    intro i k hik
    exact List.pairwise_ofFn.1 hp hik
  have hmem : ∀ i, t i ∈ Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D := by
    intro i
    have hp : t i ∈ List.ofFn t := (List.mem_ofFn' t (t i)).2 ⟨i, rfl⟩
    rw [hlist] at hp
    exact hsup _ hp
  refine Metric.mem_closure_iff.2 ?_
  intro ε hε
  obtain ⟨u, hu, huS, hud⟩ :=
    core_strict (Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D) hD t hmem hmono ε hε
  refine ⟨(fun i => u i.castSucc, u (Fin.last j)), ?_, ?_⟩
  · have hu' : List.ofFn u = List.ofFn (fun i => u i.castSucc) ++ [u (Fin.last j)] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    show (List.ofFn (fun i => u i.castSucc) ++ [u (Fin.last j)]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn (fun i => u i.castSucc) ++ [u (Fin.last j)],
        p ∈ Set.Ioo (0:SKUpper.Level) 1 ∩ SKUpper.freeSupport D
    constructor
    · rw [← hu']
      exact List.pairwise_ofFn.2 (fun i k hik => hu hik)
    · intro p hp
      rw [← hu'] at hp
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' u p).1 hp
      exact huS i
  · rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε]
    constructor
    · intro i
      have h := hud i.castSucc
      rw [htc i] at h
      rw [dist_comm]
      exact h
    · have h := hud (Fin.last j)
      rw [htl] at h
      rw [dist_comm]
      exact h

end SKSharp.Expand.Proofs
