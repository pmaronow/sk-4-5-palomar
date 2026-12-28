module
public import SX.Short.Statements.PrimitivePanels

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKSharp.Primitive

private theorem list_sum_le_len {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ)
    (h : ∀ R ∈ L, f R ≤ c) : (L.map f).sum ≤ (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 : f a ≤ c := h a (by simp)
    have h2 : (L.map f).sum ≤ (L.length : ℝ) * c :=
      ih (fun R hR => h R (by simp [hR]))
    rw [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc f a + (L.map f).sum ≤ c + (L.length : ℝ) * c := add_le_add h1 h2
      _ = ((L.length : ℝ) + 1) * c := by ring

private theorem abs_list_sum_le_map {α : Type*} (L : List α) (f : α → ℝ) :
    |(L.map f).sum| ≤ (L.map fun R => |f R|).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have := abs_add_le (f a) (L.map f).sum
    linarith

private theorem map_sum_sub_list {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun R => f R - g R).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem weak_mk {β : ℝ} {r : SKSharp.Primitive.Row β}
    (o : SKSharp.Primitive.Order r) (x : SKSharp.Primitive.oldTimes o)
    (h1 : (SKSharp.Primitive.stamps o x).Pairwise (· ≤ ·))
    (h2 : ∀ p ∈ SKSharp.Primitive.stamps o x, p ∈ Set.Ioo (0 : SKUpper.Level) 1) :
    SKSharp.Primitive.weak o x := by
  unfold SKSharp.Primitive.weak
  exact ⟨h1, h2⟩

private theorem weak_of_strict {β : ℝ} {r : SKSharp.Primitive.Row β}
    (o : SKSharp.Primitive.Order r) (x : SKSharp.Primitive.oldTimes o)
    (hx : SKSharp.Primitive.strict o x) : SKSharp.Primitive.weak o x := by
  obtain ⟨h1, h2⟩ := hx
  exact weak_mk o x (h1.imp fun h => h.le) h2

public theorem PrimitiveSum : SKSharp.Primitive.SumStatement := by
  unfold SKSharp.Primitive.SumStatement
  intro β r o T hE k j hcount hRV hRVar
  have hV : 0 ≤ r.V := integral_nonneg (replicaVariance_nonneg r.D)
  have hamt : 0 ≤ amount o := by
    show 0 ≤ o.C * o.b ^ (o.a - 2)
    exact mul_nonneg o.nonneg (pow_nonneg o.pos.le _)
  unfold StrictPrice
  refine ⟨?_, ?_⟩
  ·
    intro x hx G hG
    have hw : weak o x := weak_of_strict o x hx
    have hsum := (abs_list_sum_le_map T.activeRoutes (fun R => T.integral R x G)).trans
      (list_sum_le_len T.activeRoutes (fun R => |T.integral R x G|)
        (512 * price o k * amount o * r.V) (fun R hR => hRV R hR x hx G hG))
    have hval := hE x hw G hG
    calc |value o x G|
        = |coeff o| * |(T.activeRoutes.map fun R => T.integral R x G).sum| := by
          rw [hval, abs_mul]
      _ ≤ |coeff o| * ((T.activeRoutes.length : ℝ) * (512 * price o k * amount o * r.V)) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = (512 * |coeff o| * (T.activeRoutes.length : ℝ) * price o k) * amount o * r.V := by
          ring
      _ ≤ price o j * amount o * r.V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcount hamt) hV
  ·
    intro Z _ d hd
    have hdS : d.Strict := hd
    obtain ⟨hstr, hbd⟩ := hd
    have hRVd : ∀ R ∈ T.activeRoutes, Integrable (routeCost T d R) d.χ ∧
        ∫ z, |routeCost T d R z| ∂d.χ ≤ 512 * price o k * amount o * d.e * r.V :=
      hRVar d hdS

    have hwAE : ∀ᵐ z ∂d.χ, weak o (d.x z) ∧ weak o (d.other z) := by
      filter_upwards [hstr, d.good] with z hs hg
      obtain ⟨hw, -, -⟩ := hg
      obtain ⟨-, -, hxt, ht, -⟩ := hw
      obtain ⟨hs1, hs2⟩ := hs
      have hP : (List.ofFn (d.x z).1 ++ [(d.x z).2]).Pairwise (· ≤ ·) :=
        hs1.imp fun h => h.le
      have hP' : (List.ofFn (d.x z).1 ++ [d.t z]).Pairwise (· ≤ ·) := by
        obtain ⟨h1, -, h3⟩ := List.pairwise_append.1 hP
        refine List.pairwise_append.2 ⟨h1, by simp, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.1 hb]
        exact (h3 a ha (d.x z).2 (by simp)).trans hxt
      refine ⟨weak_mk o (d.x z) hP hs2, weak_mk o (d.other z) hP' ?_⟩
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hs2 p (List.mem_append.2 (Or.inl hp))
      · rw [List.mem_singleton.1 hp]
        exact ht

    have hcostAE : ∀ᵐ z ∂d.χ,
        coeff o * (T.activeRoutes.map fun y => routeCost T d y z).sum = d.cost z := by
      filter_upwards [hwAE] with z hz
      obtain ⟨hxz, hoz⟩ := hz
      have e1 := hE (d.other z) hoz (d.G z) (hbd z).2
      have e2 := hE (d.x z) hxz (d.G z) (hbd z).2
      have hsub : (T.activeRoutes.map fun y => routeCost T d y z).sum =
          (T.activeRoutes.map fun R => T.integral R (d.other z) (d.G z)).sum -
            (T.activeRoutes.map fun R => T.integral R (d.x z) (d.G z)).sum :=
        map_sum_sub_list T.activeRoutes (fun R => T.integral R (d.other z) (d.G z))
          (fun R => T.integral R (d.x z) (d.G z))
      show coeff o * (T.activeRoutes.map fun y => routeCost T d y z).sum =
        value o (d.other z) (d.G z) - value o (d.x z) (d.G z)
      rw [e1, e2, hsub]
      ring
    have hS : Integrable (fun z => (T.activeRoutes.map fun y => routeCost T d y z).sum) d.χ :=
      (SKSharp.Heat.Placement.integral_list_sum d.χ T.activeRoutes
        (fun y => routeCost T d y) (fun y hy => (hRVd y hy).1)).1
    have hA : Integrable (fun z => (T.activeRoutes.map fun y => |routeCost T d y z|).sum) d.χ :=
      (SKSharp.Heat.Placement.integral_list_sum d.χ T.activeRoutes
        (fun y z => |routeCost T d y z|) (fun y hy => (hRVd y hy).1.abs)).1
    have hAeq : ∫ z, (T.activeRoutes.map fun y => |routeCost T d y z|).sum ∂d.χ =
        (T.activeRoutes.map fun y => ∫ z, |routeCost T d y z| ∂d.χ).sum :=
      (SKSharp.Heat.Placement.integral_list_sum d.χ T.activeRoutes
        (fun y z => |routeCost T d y z|) (fun y hy => (hRVd y hy).1.abs)).2
    have hBound : (T.activeRoutes.map fun y => ∫ z, |routeCost T d y z| ∂d.χ).sum ≤
        (T.activeRoutes.length : ℝ) * (512 * price o k * amount o * d.e * r.V) :=
      list_sum_le_len T.activeRoutes (fun y => ∫ z, |routeCost T d y z| ∂d.χ)
        (512 * price o k * amount o * d.e * r.V) (fun y hy => (hRVd y hy).2)
    have hcostInt : Integrable (fun z => d.cost z) d.χ :=
      (hS.const_mul (coeff o)).congr hcostAE
    have hpt : ∀ᵐ z ∂d.χ,
        |d.cost z| ≤ |coeff o| * (T.activeRoutes.map fun y => |routeCost T d y z|).sum := by
      filter_upwards [hcostAE] with z hz
      rw [← hz, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_list_sum_le_map T.activeRoutes (fun y => routeCost T d y z)) (abs_nonneg _)
    refine ⟨hcostInt, ?_⟩
    show ∫ z, |d.cost z| ∂d.χ ≤ price o j * o.C * o.b ^ (o.a - 2) * d.e * r.V
    calc ∫ z, |d.cost z| ∂d.χ
        ≤ ∫ z, |coeff o| * (T.activeRoutes.map fun y => |routeCost T d y z|).sum ∂d.χ :=
          integral_mono_ae hcostInt.abs (hA.const_mul _) hpt
      _ = |coeff o| * ∫ z, (T.activeRoutes.map fun y => |routeCost T d y z|).sum ∂d.χ :=
          integral_const_mul _ _
      _ = |coeff o| * (T.activeRoutes.map fun y => ∫ z, |routeCost T d y z| ∂d.χ).sum := by
          rw [hAeq]
      _ ≤ |coeff o| * ((T.activeRoutes.length : ℝ) * (512 * price o k * amount o * d.e * r.V)) :=
          mul_le_mul_of_nonneg_left hBound (abs_nonneg _)
      _ = (512 * |coeff o| * (T.activeRoutes.length : ℝ) * price o k) *
            (amount o * d.e * r.V) := by ring
      _ ≤ price o j * (amount o * d.e * r.V) :=
          mul_le_mul_of_nonneg_right hcount (mul_nonneg (mul_nonneg hamt d.he) hV)
      _ = price o j * o.C * o.b ^ (o.a - 2) * d.e * r.V := by
          rw [show amount o = o.C * o.b ^ (o.a - 2) from rfl]
          ring

end SKSharp.Short.Proofs
