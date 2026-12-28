module
public import Signs
public import Readout
public import LowerBudget

@[expose] public section

open SKUpper MeasureTheory Set
open scoped Classical
namespace SKSharp
noncomputable section

def signVal (s : Bool) : ℝ := if s then 1 else -1

theorem absSign (s : Bool) : |signVal s| = 1 := by cases s <;> norm_num [signVal]

structure Cells (O : Trial) (n : ℕ) (B L δ : ℝ) where
  smooth : (Fin n → Bool) → Profile O.s
  left : Fin n → ℝ
  base : ℝ → ℝ
  location : ∀ i, Baseline base (left i) L B
  positive : ∀ i, 2 ≤ B * base (left i)
  interior : ∀ s, (1 : Level) ∉ freeSupport (atProfile O (smooth s))
  noAtoms : ∀ s, ∀ z : Level, z ≠ 0 → ((smooth s).val : Measure Level) {z} = 0
  band : ∀ s i, stencil O (smooth s) base (left i) L δ (signVal (s i))
  outside : ∀ s, ∀ z ∈ Icc (0:ℝ) 1, (∀ i, z ∉ Ioc (left i) (left i+L)) →
    Paper.parisiCDF (smooth s).val z = base z
  increments : ∀ s, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
    let a := Paper.parisiCDF (smooth s).val y - Paper.parisiCDF (smooth s).val x
    4*(base y-base x) ≤ 5*a ∧ 5*a ≤ 6*(base y-base x)
  density : ∀ s, (∑ i, window (left i) L) ≤
    ENNReal.ofReal (B*n) • freeMeasure (atProfile O (smooth s))

variable {O : Trial} {n : ℕ} {B L δ M K r b : ℝ} (e : Cells O n B L δ)

theorem bandSubset (l : ℝ) (hL : 0 < L) :
    Icc l (l+L) ⊆ Icc (l-L) (l+2*L) := Icc_subset_Icc (by linarith) (by linarith)

theorem Cells.adjacent (hB : 0 < B) (hL : 0 < L) (hd : 0 < δ) (hm : ShapeBound M)
    (ht : (B + 2*M)^2*δ*L ≤ 1/2) (s : Fin n → Bool) (i : Fin n) :
    CellChange O (e.smooth (flipSign i s)) (e.smooth s) (window (e.left i) L)
      (e.left i) L δ (B+2*M) := by
  let p := flipSign i s
  have hM := hm.pos
  have hu := bandSubset (e.left i) hL
  have hi := hu.trans (e.location i).inside
  refine ⟨fun z hz => Ioo_subset_Ioc_self (hi (Ioc_subset_Icc_self hz)),?_,?_,windowCover _ hL⟩
  · intro z hz hn
    have hz' : z ∈ Ioc (e.left i) (e.left i+L) := by
      by_contra h
      by_cases hall : ∀ j, z ∉ Ioc (e.left j) (e.left j+L)
      · exact hn ((e.outside p z hz hall).trans (e.outside s z hz hall).symm)
      push Not at hall
      obtain ⟨j,hj⟩ := hall
      have hji : j ≠ i := by rintro rfl; exact h hj
      have hx := bandSubset _ hL (Ioc_subset_Icc_self hj)
      apply hn
      rw [e.band _ j _ hx,e.band s j _ hx,show flipSign i s j = s j by simp [flipSign,hji]]
    have hz'' := Ioc_subset_Icc_self hz'
    have hx : (z-e.left i)/L ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hz''.1) hL.le,
        (div_le_one hL).mpr (by linarith [hz''.2])⟩
    have hsize : |cutShape ((z-e.left i)/L)| ≤ M := by
      rw [cutShape,min_eq_right hx.2,max_eq_right hx.1]
      exact hm.size _ hx
    have hp (t : Fin n → Bool) : 2 ≤ (B+2*M)*Paper.parisiCDF (e.smooth t).val z := by
      have h₀ : Paper.parisiCDF (e.smooth t).val (e.left i) = e.base (e.left i) := by
        rw [e.band t i _ (hu (left_mem_Icc.mpr (by linarith)))]
        norm_num [cutShape,shapeBoundary.1]
      refine (e.positive i).trans ?_
      rw [← h₀]
      exact mul_le_mul (by linarith) (Paper.parisiCDF_monotone _ hz''.1)
        (Paper.parisiCDF_nonneg _ _) (by positivity)
    have hdiff : |Paper.parisiCDF (e.smooth p).val z - Paper.parisiCDF (e.smooth s).val z| ≤
        (B+2*M)*δ*L := by
      rw [e.band p i _ (hu hz''),e.band s i _ (hu hz''),add_sub_add_left_eq_sub,
        ← sub_mul,← sub_mul,← sub_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hL,abs_of_pos hd]
      have htwo := (abs_sub (signVal (p i)) (signVal (s i))).trans_eq
        (show |signVal (p i)| + |signVal (s i)| = 2 by rw [absSign,absSign]; norm_num)
      refine (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right htwo hd.le) hL.le) hsize (abs_nonneg _) (by positivity)).trans ?_
      linarith only [show 0 ≤ B*δ*L by positivity]
    refine ⟨hz',hdiff,hp p,hp s,?_⟩
    rw [abs_mul,abs_of_pos (by positivity : 0 < B+2*M)]
    exact (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ B+2*M)).trans
      (by linarith only [ht])
  · intro x hx y hy hxy
    have hu := e.increments (flipSign i s) x hx y hy hxy
    have hv := e.increments s x hx y hy hxy
    dsimp only at hu hv ⊢
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]

def oscillates (D : Trial) (l L E : ℝ) : Prop :=
  ∃ a : ℝ, (∫ x in (0:ℝ)..1, |Scalar.response (scalarSpeed D) (imageProfile D) l L a x|) ≤ E

def localBudget (B K : ℝ) := 4*B*allowance K

theorem localBudget_pos (hB : 0 < B) (hK : 0 ≤ K) : 0 < localBudget B K := by
  unfold localBudget allowance
  positivity

private theorem mark (P : Fin n → Prop) (f : Fin n → ℝ) {Z : ℝ} (hz : 0 < Z)
    (hn : 3*n < 4*(Finset.univ.filter P).card)
    (h0 : ∀ i, 0 ≤ f i) (hs : 4*∑ i, f i ≤ n*Z) :
    Fintype.card (Fin n) < 2*(Finset.univ.filter (fun i => P i ∧ f i ≤ Z)).card := by
  let b := Finset.univ.filter (fun i => Z < f i)
  let g := Finset.univ.filter (fun i => P i ∧ f i ≤ Z)
  have h : (b.card:ℝ)*Z ≤ ∑ i, f i := by
    calc
      _ = ∑ _i ∈ b, Z := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ b, f i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i)
  have h1 : 4*b.card ≤ n := by
    have hh : (4:ℝ)*b.card ≤ n := by
      apply le_of_mul_le_mul_right _ hz
      linarith only [hs,h]
    exact_mod_cast hh
  have h2 : (Finset.univ.filter P).card ≤ g.card + b.card := by
    refine (Finset.card_le_card (show Finset.univ.filter P ⊆ g ∪ b from ?_)).trans
      (Finset.card_union_le g b)
    intro i hi
    have hp := (Finset.mem_filter.mp hi).2
    simp only [g,b,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,hp]
    exact le_or_gt _ _
  rw [Fintype.card_fin]
  change n < 2*g.card
  omega

def Cells.good (s : Fin n → Bool) (E F : ℝ) (i : Fin n) : Prop :=
  oscillates (atProfile O (e.smooth s)) (e.left i) L E ∧
  windowCost (atProfile O (e.smooth s)) (e.left i) L ≤ F

theorem Cells.majority (hρ : 0 < O.ρ) (s : Fin n → Bool)
    (hB : 0 < B) (hK : 0 ≤ K) {E R : ℝ} (hR : 0 < R)
    (hd : defect (atProfile O (e.smooth s)) ≤ allowance K * R)
    (ho : 3*n < 4*(Finset.univ.filter (fun i =>
      oscillates (atProfile O (e.smooth s)) (e.left i) L E)).card) :
    Fintype.card (Fin n) <
      2*(Finset.univ.filter (e.good s E (localBudget B K * R))).card := by
  let D := atProfile O (e.smooth s)
  have hmark := mark _ (fun i => windowCost D (e.left i) L) (mul_pos (localBudget_pos hB hK) hR)
    ho (fun i => windowCost_nonneg _ _ _)
  have hu := (windowSum D hρ e.left (by positivity) (e.density s)).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have hsum : 4*∑ i, windowCost D (e.left i) L ≤ n*(localBudget B K * R) :=
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)).trans (le_of_eq (by
      unfold localBudget
      ring))
  convert! hmark hsum using 3
  ext i
  simp only [Cells.good,Finset.mem_filter,D]

structure Experiments (O : Trial) (K B r b : ℝ) where
  count : ℕ
  raw : (Fin count → Bool) → Profile O.s
  cells : Cells O count B (r*b^4) (1/b^11)
  price : ∀ s, scalarExcess O.β (raw s).val ≤ K * (O.ρ * (r/b^3)^2)
  move : ∀ s, rankDistanceSq O.s (canonicalFreeRank (atProfile O (cells.smooth s)))
    (canonicalFreeRank (atProfile O (raw s))) ≤ (r/b^3)^2
  single : ∀ s, defect (atProfile O (cells.smooth s)) ≤ allowance K * (r/b^3)^2 →
    3*count < 4*(Finset.univ.filter (fun i =>
      oscillates (atProfile O (cells.smooth s)) (cells.left i) (r*b^4) (B*r^3))).card

end
end SKSharp
