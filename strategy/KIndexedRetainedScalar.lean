module
public import KIndexedRetainedRun
public import Fork

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper SKSharp.Heat SKSharp.Thermal
open scoped Classical BigOperators

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

private theorem scalarForestValue_indexed (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (v : ℝ) :
    scalarForestValue β μ q (indexedForest T) v = ∏ i, scalarTreeValue β μ q (T i) v := by
  induction n with
  | zero => simp [indexedForest,scalarForestValue]
  | succ n ih =>
    rw [indexedForest,scalarForestValue,Fin.prod_univ_succ,ih]

theorem scalarTreeValue_indexedFork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (v : ℝ) :
    scalarTreeValue β μ q (indexedFork q T) v = ∏ i, scalarTreeValue β μ q (T i) v := by
  rw [indexedFork,scalarTreeValue_fork_on_level β hβ μ,scalarForestValue_indexed]

private theorem scalarTreeValue_atFork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (x : X) (v : ℝ) :
    scalarTreeValue β μ q (atFork q T x) v =
      scalarMagnetization β μ q v*(∏ i, scalarTreeValue β μ q (T i) v) := by
  simp only [atFork,scalarTreeValue_fork_on_level β hβ μ,scalarForestValue,scalarTreeValue_twig,
    scalarForestValue_indexed]

private theorem scalarTreeValue_atFork₂ (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    {n : ℕ} (T : Fin n → CompactTree X) (x y : X) (v : ℝ) :
    scalarTreeValue β μ q (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) v =
      (scalarMagnetization β μ q v)^2*(∏ i, scalarTreeValue β μ q (T i) v) := by
  simp only [scalarTreeValue_fork_on_level β hβ μ,scalarForestValue,scalarTreeValue_twig,
    scalarForestValue_indexed,sq,mul_assoc]

def productExcept {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase i,v j

def productExceptTwo {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ (Finset.univ.erase i).erase j,v k

private theorem valueProd_update {n : ℕ} (T : Fin n → CompactTree X) (f : CompactTree X → ℝ) (i : Fin n)
    (U : CompactTree X) :
    (∏ j, f (Function.update T i U j)) = f U*productExcept (fun j => f (T j)) i := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem valueProd_update_two {n : ℕ} (T : Fin n → CompactTree X) (f : CompactTree X → ℝ)
    (i j : Fin n) (hji : j ≠ i) (U V : CompactTree X) :
    (∏ k, f (Function.update (Function.update T i U) j V k)) =
      f U*f V*productExceptTwo (fun k => f (T k)) i j := by
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ _⟩
  rw [←Finset.mul_prod_erase _ _ hi,Function.update_of_ne hji.symm,Function.update_self]
  rw [←mul_assoc,mul_comm (f V) (f U)]
  congr 1
  have hs : (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
    ext k
    simp [and_comm]
  apply Finset.prod_congr hs
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]

def retainedScalarPolynomial {n : ℕ} (v u w : Fin n → ℝ) (m a b : ℝ) : ℝ :=
  (∑ i,u i*((∑ j,if j=i then 0 else w j*productExceptTwo v i j)+a*m*productExcept v i))+
    a*((∑ j,w j*(m*productExcept v j))+b*(m^2*(∏ i,v i)))

set_option maxHeartbeats 1000000 in

theorem retainedIndexedGrouped_scalar (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (w : CompactWeights) (q : ClockLevel) {n : ℕ} (T : Fin n → CompactTree X) (x y : X)
    (v : ℝ) :
    let f (U : CompactTree X) := scalarTreeValue β μ q U v
    retainedIndexedGrouped w q T x y f =
      retainedScalarPolynomial (fun i => f (T i))
        (fun i => CompactTree.choose w x q (T i) f) (fun i => CompactTree.choose w y q (T i) f)
        (scalarMagnetization β μ q v) (w.left q-(n:ℝ)*w.right q) (w.left q-((n:ℝ)+1)*w.right q) := by
  intro f
  let m := scalarMagnetization β μ q v
  let a := w.left q-(n:ℝ)*w.right q
  let b := w.left q-((n:ℝ)+1)*w.right q
  let V (i : Fin n) := f (T i)
  let C (z : X) (j : Fin n) := CompactTree.choose w z q (T j)
  have hD (i j : Fin n) (hji : j ≠ i) (U : CompactTree X) :
      C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))) =
        f U*(C y j f*productExceptTwo V i j) := by
    have he (W : CompactTree X) : f (indexedFork q (Function.update (Function.update T i U) j W)) =
        (f U*productExceptTwo V i j)*f W := by
      unfold f
      rw [scalarTreeValue_indexedFork β hβ μ, valueProd_update_two T (fun U => scalarTreeValue β μ q U v) i j hji U W]
      change f U*f W*productExceptTwo V i j = _
      ring
    change CompactTree.choose w y q (T j) _ = _
    rw [funext he,CompactTree.choose_mulConst]
    change (f U*productExceptTwo V i j)*C y j f = _
    ring
  have hBirth (i : Fin n) (U : CompactTree X) (z : X) :
      f (atFork q (Function.update T i U) z) = f U*(m*productExcept V i) := by
    change scalarTreeValue β μ q (atFork q (Function.update T i U) z) v = _
    rw [scalarTreeValue_atFork β hβ μ, valueProd_update T (fun U => scalarTreeValue β μ q U v) i U]
    change m*(f U*productExcept V i) = _
    ring
  have hFirst (i : Fin n) (U : CompactTree X) :
      (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))))+
        a*f (atFork q (Function.update T i U) y) =
      ((∑ j, if j=i then 0 else C y j f*productExceptTwo V i j)+a*m*productExcept V i)*f U := by
    have hSum : (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W)))) =
        f U*(∑ j, if j=i then 0 else C y j f*productExceptTwo V i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i
      · simp [hji]
      · rw [ite_eq_right hji,ite_eq_right hji,hD i j hji U]
    rw [hSum,hBirth]
    ring
  have hRow (i : Fin n) :
      C x i (fun U =>
        (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))))+
          a*f (atFork q (Function.update T i U) y)) =
        C x i f*((∑ j, if j=i then 0 else C y j f*productExceptTwo V i j)+a*m*productExcept V i) := by
    change CompactTree.choose w x q (T i) _ = _
    rw [funext (hFirst i),CompactTree.choose_mulConst]
    exact mul_comm _ _
  have hSecond (j : Fin n) : C y j (fun U => f (atFork q (Function.update T j U) x)) =
      C y j f*(m*productExcept V j) := by
    have he (U : CompactTree X) : f (atFork q (Function.update T j U) x) = (m*productExcept V j)*f U := by
      rw [hBirth]
      exact mul_comm _ _
    change CompactTree.choose w y q (T j) _ = _
    rw [funext he,CompactTree.choose_mulConst]
    exact mul_comm _ _
  have hBoth : f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T)))) = m^2*(∏ j,V j) :=
    scalarTreeValue_atFork₂ β hβ μ q T x y v
  change (∑ i,C x i (fun U =>
    (∑ j, if j=i then 0 else C y j (fun W => f (indexedFork q (Function.update (Function.update T i U) j W))))+
      a*f (atFork q (Function.update T i U) y)))+
    a*((∑ j,C y j (fun U => f (atFork q (Function.update T j U) x)))+
      b*f (.fork q (.cons (.twig y) (.cons (.twig x) (indexedForest T))))) = _
  simp only [hRow,hSecond,hBoth]
  rfl

theorem productExcept_eq_prod_ite {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    productExcept v i = ∏ j, if j=i then 1 else v j := by
  unfold productExcept
  have h : Finset.univ.erase i = Finset.univ.filter (fun j => j ≠ i) := by ext j; simp
  rw [h,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [hj]

theorem productExceptTwo_eq_prod_ite {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    productExceptTwo v i j = ∏ k, if k=i ∨ k=j then 1 else v k := by
  unfold productExceptTwo
  have h : (Finset.univ.erase i).erase j = Finset.univ.filter (fun k => ¬(k = i ∨ k = j)) := by
    ext k
    simp [not_or,and_comm]
  rw [h,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k=i ∨ k=j <;> simp [hk]

end
end SKSharp.Scalar
