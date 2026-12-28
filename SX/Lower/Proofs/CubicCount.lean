module
public import SX.Lower.Statements.Cubic

namespace SKSharp.Lower.Proofs

private lemma small_mono {d A B : ℕ} {x : ℝ} (h : SKSharp.Sides.Small d A x) (hAB : A ≤ B) :
    SKSharp.Sides.Small d B x := by
  refine ⟨h.1, h.2.trans ?_⟩
  unfold SKSharp.Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hAB le_rfl)

private lemma small_pow6 {d A : ℕ} {x : ℝ} (h : SKSharp.Sides.Small d A x) :
    SKSharp.Sides.Small d (A+A+A+A+A+A) (x^6) := by
  have h2 := h.mul h
  have h3 := h2.mul h
  have h4 := h3.mul h
  have h5 := h4.mul h
  have h6 := h5.mul h
  have e : x^6 = x*x*x*x*x*x := by ring
  rw [e]
  exact h6

public theorem CubicCount : SKSharp.Low.CubicCountStatement := by
  unfold SKSharp.Low.CubicCountStatement
  intro P D
  refine ⟨70000, ?_⟩
  intro X Z _ μ f j Y A hA S

  have hsz : S.tree.size = 3 * S.bs.length + 3 :=
    SKSharp.Heat.Placement.comb_size _ _ _ _
  have hlen := S.length
  have hk := Y.size
  have harity := S.arity
  have hcount : 2 * (S.tree.size + 2 * 6) ≤ 36 * (j+1) := by omega
  have hamp_arith : 3 + 2 * (S.tree.size + 2 * 6) ≤ 39 * (j+1) := by omega

  have hx : SKSharp.Sides.Small j 36 ((2 * (S.tree.size + 2 * 6) : ℕ) : ℝ) :=
    SKSharp.Sides.Small.of_nat hcount
  have hroutes : ((SKSharp.Heat.Placement.routes 0 S.slots S.tree).length : ℝ) ≤
      ((2 * (S.tree.size + 2 * 6) : ℕ) : ℝ)^6 := by
    have h := SKSharp.Heat.Placement.route_count 0 S.slots S.tree
    rw [harity] at h
    have h' : (SKSharp.Heat.Placement.routes 0 S.slots S.tree).length ≤
        (2 * (S.tree.size + 2 * 6))^6 := h
    exact_mod_cast h'
  have hL := (small_pow6 hx).lower (Nat.cast_nonneg _) hroutes
  have hLK : SKSharp.Sides.Small j 70000
      ((SKSharp.Heat.Placement.routes 0 S.slots S.tree).length : ℝ) :=
    small_mono hL (by omega)

  have hcard : SKSharp.Heat.Sites.cumulantBound A = 2^16 := by
    unfold SKSharp.Heat.Sites.cumulantBound
    rw [hA]
    norm_num
  have hbase : SKSharp.Sides.Small j 39 ((3 + 2 * (S.tree.size + 2 * 6) : ℕ) : ℝ) :=
    SKSharp.Sides.Small.of_nat hamp_arith
  have h16 : SKSharp.Sides.Small j 65536 ((2:ℝ)^16) := by
    have e : ((65536:ℕ):ℝ) = (2:ℝ)^16 := by norm_num
    rw [← e]
    exact SKSharp.Sides.Small.of_nat (by omega)
  have hamp : S.amp = ((3 + 2 * (S.tree.size + 2 * 6) : ℕ) : ℝ)^6 * (2:ℝ)^16 := by
    unfold SKSharp.Low.CubicStamp.amp
    rw [harity, hcard]
    push_cast
    ring
  have hAmpS : SKSharp.Sides.Small j 70000 S.amp := by
    rw [hamp]
    exact small_mono ((small_pow6 hbase).mul h16) (by omega)

  refine ⟨?_, hAmpS.2, ?_⟩
  · exact hLK.2
  · intro R hR
    have h := SKSharp.Heat.Placement.freeSlots_sub
      (show R ∈ SKSharp.Heat.Placement.routes 0 S.slots S.tree from hR)
    have h2 := h.length_le
    rw [List.length_map, harity] at h2
    exact h2

end SKSharp.Lower.Proofs
