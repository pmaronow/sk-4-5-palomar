module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open SKSharp.Long.Taylor
open SKSharp.Heat SKSharp.Heat.Placement

variable {X : Type}

mutual
  private theorem steps_size_le (x : X) (u a : ClockLevel) (T : CompactTree X)
      {s : Step (CompactTree X)} (hs : s ∈ steps x u a T) : T.size ≤ s.result.size := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;>
        simp [CompactTree.size, CompactTree.branchAt, CompactTree.twig, CompactForest.size]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · have h := forest_size_le x u _ cs hd
        simp only [Step.map, CompactTree.size]
        omega
      · simp [CompactTree.size, CompactForest.size, CompactTree.twig]
      · simp [CompactTree.size, CompactForest.size, CompactTree.branchAt, CompactTree.twig]
        omega
  termination_by structural T

  private theorem forest_size_le (x : X) (u a : ClockLevel) (cs : CompactForest X)
      {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs) : cs.size ≤ s.result.size := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T ts =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · have h := steps_size_le x u a T hd
        simp only [Step.map, CompactForest.size]
        omega
      · have h := forest_size_le x u a ts hd
        simp only [Step.map, CompactForest.size]
        omega
  termination_by structural cs
end

private theorem routes_bound (a : ClockLevel) :
    ∀ (l : List (X × ClockLevel)) (T : CompactTree X) (R : Route X), R ∈ routes a l T →
      T.size ≤ R.tree.size ∧ ∀ e ∈ R.draws, e.degree ≤ R.tree.size
  | [], T, R, h => by
    simp only [routes, List.mem_singleton] at h
    subst h
    simp
  | (x, u) :: l, T, R, h => by
    rw [routes] at h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨h₁, h₂⟩ := routes_bound a l s.result r hr
    have h₃ := steps_size_le x u a T hs
    have h₄ := (step_bound T hs).degree
    refine ⟨by simp only [Route.cons]; omega, ?_⟩
    intro e he
    simp only [Route.cons, List.mem_cons] at he
    rcases he with rfl | he
    · simp only [Route.cons]
      omega
    · exact h₂ e he

private theorem gate_norm_le {w : CompactWeights} {A M : ℝ} (hw : w.Bounded A M) (hA : A ≤ 2)
    (σ : Times) (e : Draw) (hd : e.degree ≤ 18) : ‖e.gate w σ‖ ≤ 39 := by
  have h0 : 0 ≤ A := hw.b_nonneg
  have hdeg : (e.degree : ℝ) ≤ 18 := by exact_mod_cast hd
  have hc := Draw.coeff_norm e hw σ
  unfold Draw.gate
  split_ifs
  · nlinarith [mul_nonneg (sub_nonneg.2 hdeg) h0]
  · simp

private theorem prod_gate_bound (w : CompactWeights) (σ : Times) (B : ℝ) (hB : 0 ≤ B) :
    ∀ ds : List Draw, (∀ e ∈ ds, ‖e.gate w σ‖ ≤ B) →
      ‖(ds.map (Draw.gate w σ)).prod‖ ≤ B ^ ds.length
  | [], _ => by simp
  | e :: ds, h => by
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (h e (List.mem_cons_self ..))
      (prod_gate_bound w σ B hB ds fun f hf => h f (List.mem_cons_of_mem _ hf))
      (norm_nonneg _) hB

private theorem prod_gate_erase_bound (w : CompactWeights) (σ : Times) (ds rest : List Draw)
    (e₀ : Draw) (h₀ : ds.Perm (e₀ :: rest)) (c B : ℝ) (hc : ‖e₀.gate w σ‖ ≤ c) (hB : 0 ≤ B)
    (hrest : ∀ e ∈ rest, ‖e.gate w σ‖ ≤ B) :
    ‖(ds.map (Draw.gate w σ)).prod‖ ≤ c * B ^ rest.length := by
  rw [(h₀.map (Draw.gate w σ)).prod_eq, List.map_cons, List.prod_cons, norm_mul]
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  exact mul_le_mul hc (prod_gate_bound w σ B hB rest hrest) (norm_nonneg _) hc0

private theorem W_bounded (d : Row) : CompactWeights.Bounded (SKSharp.Long.Taylor.W d) 2 1 := by
  have hfin : MeasureTheory.IsFiniteMeasure (SKUpper.freeMeasure d.D) := ⟨by
    unfold SKUpper.freeMeasure
    rw [QuantitativeFollowup.parisiFreeMeasure_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hs1 : 0 < d.D.s := d.D.floorRange.1
  have hs2 : d.D.s ≤ 1 / 2 := d.D.floorRange.2
  have hm : (SKUpper.freeMeasure d.D).real Set.univ = 1 - d.D.s := by
    rw [MeasureTheory.measureReal_def]
    unfold SKUpper.freeMeasure
    rw [QuantitativeFollowup.parisiFreeMeasure_univ, ENNReal.toReal_ofReal (by linarith)]
  have hb := CompactWeights.ofFree_bounded d.D.s (SKUpper.freeMeasure d.D)
  refine ⟨by norm_num, by norm_num, fun p => ?_, fun p => ?_, ?_⟩
  · exact (hb.left p).trans (by rw [hm, Real.norm_eq_abs, abs_of_pos hs1]; linarith)
  · exact (hb.right p).trans (by rw [hm, Real.norm_eq_abs, abs_of_pos hs1]; linarith)
  · exact hb.free.trans (by rw [hm]; linarith)

private theorem coefficient_main (d : Row) (t : ℝ) (ht : (10:ℝ) ^ 18 ≤ t) (hB : Base d)
    (hBirths : Births d) (hBin : ∀ T I u, Binary T I u) (hOdd : OddCoefficient d (t ^ 3)) :
    Coefficient d (t ^ 4) := by
  unfold Coefficient
  unfold Births at hBirths
  unfold OddCoefficient at hOdd
  intro z hz I hI l hl r hr σ hV hA
  have hlen : l.length = 6 := hl.2
  have hbnd := routes_bound 0 l (oldTree d z) r hr
  have hdraws : r.draws.length ≤ 6 := by
    have := (route_size hr).2.1
    omega
  have hsz : r.tree.size ≤ 18 := by
    have h : (r.tree.retimeClocks σ).size ≤ 18 := hV.size
    rwa [CompactTree.retimeClocks_size] at h
  have hdeg : ∀ e ∈ r.draws, e.degree ≤ 18 := fun e he => (hbnd.2 e he).trans hsz
  have hW := W_bounded d
  have hgate : ∀ e ∈ r.draws, ‖e.gate (SKSharp.Long.Taylor.W d) σ‖ ≤ 39 :=
    fun e he => gate_norm_le hW (by norm_num) σ e (hdeg e he)
  have hfac : |r.factor (SKSharp.Long.Taylor.W d) σ| ≤ 39 ^ 6 := by
    rw [← Real.norm_eq_abs]
    unfold Route.factor
    exact (prod_gate_bound _ σ 39 (by norm_num) r.draws hgate).trans
      (pow_le_pow_right₀ (by norm_num) hdraws)
  have hS : |SKSharp.Heat.Sites.scalarFactor d.Q d.D.profile.val
      (SKSharp.Heat.Sites.pair a b) I (realized r σ)| ≤ 65536 := by
    have h := SKSharp.Heat.Sites.abs_scalarFactor d.Q d.D.profile.val
      (SKSharp.Heat.Sites.pair a b) (fun w => (SKSharp.Heat.Sites.pair_abs a b w).le) I
      (realized r σ)
    have hc : SKSharp.Heat.Sites.cumulantBound I ≤ 65536 := by
      unfold SKSharp.Heat.Sites.cumulantBound
      rw [hI]
      norm_num
    linarith
  have ht1 : (1:ℝ) ≤ t := by linarith
  have ht4 : t ≤ t ^ 4 := by nlinarith [one_le_pow₀ ht1 (n := 3)]
  have hK1 : (39:ℝ) ^ 6 * 65536 ≤ t := by norm_num; linarith
  have h1 : |SKSharp.Long.Taylor.coeff d I r σ| ≤ 39 ^ 6 * 65536 := by
    rw [SKSharp.Long.Taylor.coeff, abs_mul]
    exact mul_le_mul hfac hS (abs_nonneg _) (by positivity)
  refine ⟨h1.trans (hK1.trans ht4), ?_⟩
  intro u hu hcross
  rw [SKSharp.Long.Taylor.gain]
  have hcdf : 0 ≤ SKUpper.cdf d.D (σ u) := Paper.parisiCDF_nonneg _ _
  have hφ : (0:ℝ) ≤ ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ) :=
    (SKUpper.varianceMap d.D (σ u)).2.1
  rcases hBirths z hz I hI l hl r hr u hu with ⟨k, hjoin⟩ | hnew
  ·
    have hk : k ≤ 18 := hdeg _ hjoin
    have hk' : ((k:ℝ) + 1) ≤ 19 := by
      have : (k:ℝ) ≤ 18 := by exact_mod_cast hk
      linarith
    have hA' : Draw.Allows σ (Draw.join u k) := trivial
    have hgj : ‖(Draw.join u k).gate (SKSharp.Long.Taylor.W d) σ‖ ≤ 19 * SKUpper.cdf d.D (σ u) := by
      have hc := UpperFlank.prescribed_join_coeff d.D (fun q => hB.noAtoms q) σ u k
      simp only [Draw.gate, hA', ↓reduceIte, Real.norm_eq_abs]
      exact hc.trans (mul_le_mul_of_nonneg_right hk' hcdf)
    obtain ⟨s₁, s₂, hsplit⟩ := List.append_of_mem hjoin
    have hperm : r.draws.Perm (Draw.join u k :: (s₁ ++ s₂)) := by
      rw [hsplit]
      exact List.perm_middle
    have hrest_mem : ∀ e ∈ s₁ ++ s₂, e ∈ r.draws := fun e he =>
      hperm.symm.subset (List.mem_cons_of_mem _ he)
    have hlen' := hperm.length_eq
    simp only [List.length_cons, List.length_append] at hlen'
    have hF : |r.factor (SKSharp.Long.Taylor.W d) σ| ≤ 19 * SKUpper.cdf d.D (σ u) * 39 ^ 6 := by
      rw [← Real.norm_eq_abs]
      unfold Route.factor
      have hrest : ∀ e ∈ s₁ ++ s₂, ‖e.gate (SKSharp.Long.Taylor.W d) σ‖ ≤ 39 :=
        fun e he => gate_norm_le hW (by norm_num) σ e (hdeg e (hrest_mem e he))
      refine (prod_gate_erase_bound _ σ r.draws (s₁ ++ s₂) (Draw.join u k) hperm _ 39 hgj
        (by norm_num) hrest).trans ?_
      have hle : (s₁ ++ s₂).length ≤ 6 := by
        simp only [List.length_append]
        omega
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hle)
        (mul_nonneg (by norm_num) hcdf)
    have hG : |SKSharp.Long.Taylor.coeff d I r σ| ≤ 19 * SKUpper.cdf d.D (σ u) * 39 ^ 6 * 65536 := by
      rw [SKSharp.Long.Taylor.coeff, abs_mul]
      exact mul_le_mul hF hS (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hcdf) (by positivity))
    have hconst : (19:ℝ) * 39 ^ 6 * 65536 ≤ t ^ 4 := by
      have : (19:ℝ) * 39 ^ 6 * 65536 ≤ t := by norm_num; linarith
      linarith
    have hmul : (19:ℝ) * 39 ^ 6 * 65536 * SKUpper.cdf d.D (σ u)
        ≤ t ^ 4 * SKUpper.cdf d.D (σ u) :=
      mul_le_mul_of_nonneg_right hconst hcdf
    have hcg : t ^ 4 * SKUpper.cdf d.D (σ u) ≤
        t ^ 4 * (SKUpper.cdf d.D (σ u) + ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ)) := by
      have : 0 ≤ t ^ 4 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ) :=
        mul_nonneg (by positivity) hφ
      nlinarith
    have hG' : (19 * SKUpper.cdf d.D (σ u) * 39 ^ 6 * 65536 : ℝ)
        = (19:ℝ) * 39 ^ 6 * 65536 * SKUpper.cdf d.D (σ u) := by ring
    linarith [hG, hmul, hcg, hG']
  ·
    have hnc : NewChild (realized r σ) (σ u) := by
      unfold NewChild at hnew ⊢
      obtain ⟨S, V, U, hT, hU⟩ := hnew
      refine ⟨S.retimeClocks σ, V.retimeClocks σ, U.retimeClocks σ, ?_, ?_⟩
      · unfold realized
        rw [hT, Spine.retime_plug]
        rfl
      · intro o
        rw [CompactTree.retime_labels]
        exact hU o
    have hord := hV.order hA
    have hOB := hBin (realized r σ) I (σ u) hord.1 hV.labels hV.unique hnc hcross
    have hsc := hOdd (realized r σ) I hI hV.size hord.2 hV.labels (σ u) hOB
    have hG : |SKSharp.Long.Taylor.coeff d I r σ|
        ≤ 39 ^ 6 * (26 * t ^ 3 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ)) := by
      rw [SKSharp.Long.Taylor.coeff, abs_mul]
      exact mul_le_mul hfac hsc (abs_nonneg _) (by positivity)
    have hA1 : (39:ℝ) ^ 6 * 26 ≤ t := by norm_num; linarith
    have hφ3 : (0:ℝ) ≤ t ^ 3 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ) :=
      mul_nonneg (by positivity) hφ
    have e1 : (39:ℝ) ^ 6 * (26 * t ^ 3 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ))
        = ((39:ℝ) ^ 6 * 26) * (t ^ 3 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ)) := by
      ring
    have e2 : t * (t ^ 3 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ))
        = t ^ 4 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ) := by ring
    have hmain : (39:ℝ) ^ 6 * (26 * t ^ 3 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ))
        ≤ t ^ 4 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ) := by
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_right hA1 hφ3
    have hcg : t ^ 4 * ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ)
        ≤ t ^ 4 * (SKUpper.cdf d.D (σ u) + ((SKUpper.varianceMap d.D (σ u) : SKUpper.Level) : ℝ)) := by
      have : 0 ≤ t ^ 4 * SKUpper.cdf d.D (σ u) := mul_nonneg (by positivity) hcdf
      nlinarith
    linarith [hG, hmain, hcg]

public theorem TaylorCoefficient : SKSharp.Long.Taylor.CoefficientStatement := by
  unfold SKSharp.Long.Taylor.CoefficientStatement SKSharp.Long.Across
  intro β _ K R _
  refine ⟨(10:ℝ) ^ 18, 0, by norm_num, le_refl _,
    Filter.Eventually.of_forall fun n d _ _ _ _ t ht => ?_⟩
  have ht' : (10:ℝ) ^ 18 ≤ t := by simpa [Real.rpow_zero] using ht
  exact fun hB hBirths hBin hOdd => coefficient_main d t ht' hB hBirths hBin hOdd

end SKSharp.Long.Proofs
