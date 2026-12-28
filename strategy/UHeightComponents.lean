module
public import UActualNearGeometry

@[expose] public section

open Set Filter MeasureTheory SKUpper
open scoped Topology Classical BigOperators ENNReal

namespace SKSharp
noncomputable section

def SignedHeightGeometryOn (f g : Level → ℝ) (I : Set Level) (v C : ℝ) : Prop :=
  IsIntervalPart I ∧
  ContinuousOn f (closure I) ∧
  cutHullWidth ((fun p : Level => (p : ℝ)) '' I) ≤ C*v ∧
  eVariationOn g (closure I) < ⊤ ∧
  (eVariationOn g (closure I)).toReal ≤ C*v ∧
  ∀ x ∈ closure I, ∀ y ∈ closure I, x ≤ y →
    let w := fun p : ℝ => g (projIcc 0 1 (by norm_num) p)
    IntervalIntegrable w volume (x : ℝ) (y : ℝ) ∧
    f y - f x = ∫ p in (x : ℝ)..(y : ℝ), w p

def SignedHeightComponent (ξ : ℝ) (f : Level → ℝ) (I G : Set Level) : Prop :=
  ∃ p ∈ I, ξ/8 < f p - 1 ∧ ξ/4 ≤ f p - 1 ∧
    G = connectedComponentIn (I ∩ {x | ξ/8 < f x - 1}) p

def SignedHeightComponentsOn (ξ : ℝ) (f : Level → ℝ) (I : Set Level) (v C : ℝ)
    (parts : List (Set Level)) : Prop :=
  parts.Nodup ∧ (∀ G, G ∈ parts ↔ SignedHeightComponent ξ f I G) ∧
  (∀ G ∈ parts, MeasurableSet G ∧ IsIntervalPart G ∧ G ⊆ I) ∧
  (∀ G ∈ parts, ∀ G' ∈ parts, G ≠ G' → Disjoint G G') ∧
  (∀ G ∈ parts, ∀ G' ∈ parts, ∀ p,
    (lowerEnd I p ∧ p ∈ closure G ∧ p ∈ closure G' ∨
      upperEnd I p ∧ p ∈ closure G ∧ p ∈ closure G') → G = G') ∧
  (parts.length : ℝ) ≤ C*(1+v/Real.sqrt ξ)

set_option maxHeartbeats 1600000

private theorem selectedHeightComponent_subset_interval
    (ξ : ℝ) (mulF : Level → ℝ) (I G : Set Level) (hG : SignedHeightComponent ξ mulF I G) :
    G ⊆ I := by
  rcases hG with ⟨p, hp, hheight, hpeak, rfl⟩
  exact (connectedComponentIn_subset _ _).trans inter_subset_left

private theorem selectedHeightComponent_interval
    (ξ : ℝ) (mulF : Level → ℝ) (I G : Set Level) (hG : SignedHeightComponent ξ mulF I G) :
    IsIntervalPart G := by
  rcases hG with ⟨p, hp, hheight, hpeak, rfl⟩
  change ∀ x ∈ connectedComponentIn
    (I ∩ {x | ξ / 8 < mulF x - 1}) p,
      ∀ y ∈ connectedComponentIn
        (I ∩ {x | ξ / 8 < mulF x - 1}) p,
          Icc x y ⊆ connectedComponentIn
            (I ∩ {x | ξ / 8 < mulF x - 1}) p
  exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out

private theorem selectedHeightComponent_measurable
    (ξ : ℝ) (mulF : Level → ℝ) (I G : Set Level) (hG : SignedHeightComponent ξ mulF I G) :
    MeasurableSet G := by
  rcases hG with ⟨p, hp, hheight, hpeak, rfl⟩
  exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).measurableSet

private theorem comp_eq_of_mem (S G G' : Set Level) (a b x : Level)
    (hG : G = connectedComponentIn S a) (hG' : G' = connectedComponentIn S b)
    (hxG : x ∈ G) (hxG' : x ∈ G') : G = G' := by
  have h1 : connectedComponentIn S a = connectedComponentIn S x :=
    connectedComponentIn_eq (by rw [← hG]; exact hxG)
  have h2 : connectedComponentIn S b = connectedComponentIn S x :=
    connectedComponentIn_eq (by rw [← hG']; exact hxG')
  rw [hG, hG', h1, h2]

private theorem mem_of_closure_selected (S G : Set Level) (a x : Level)
    (hG : G = connectedComponentIn S a) (ha : a ∈ G) (hxS : x ∈ S)
    (hx : x ∈ closure G) : x ∈ G := by
  have hGpre : IsPreconnected G := by
    rw [hG]; exact isPreconnected_connectedComponentIn
  have hGS : G ⊆ S := by
    rw [hG]; exact connectedComponentIn_subset _ _
  have hins : IsPreconnected (insert x G) :=
    hGpre.subset_closure (subset_insert x G)
      (insert_subset_iff.mpr ⟨hx, subset_closure⟩)
  have hsub := hins.subset_connectedComponentIn (mem_insert_of_mem x ha)
    (insert_subset_iff.mpr ⟨hxS, hGS⟩)
  rw [← hG] at hsub
  exact hsub (mem_insert x G)

private theorem ray_mem_right (G : Set Level) (hGint : IsIntervalPart G)
    (p t z : Level) (hpc : p ∈ closure G) (hpt : p < t) (htz : t ≤ z) (hz : z ∈ G)
    (hlow : ∀ x ∈ G, p ≤ x) : t ∈ G := by
  have hε : (0:ℝ) < (t:ℝ) - (p:ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hpt)
  obtain ⟨x, hxG, hdist⟩ := Metric.mem_closure_iff.mp hpc _ hε
  have hpx : (p:ℝ) ≤ (x:ℝ) := Subtype.coe_le_coe.mpr (hlow x hxG)
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpx)] at hdist
  have hxt : x ≤ t := le_of_lt (Subtype.coe_lt_coe.mp (by linarith))
  exact hGint x hxG z hz ⟨hxt, htz⟩

private theorem ray_mem_left (G : Set Level) (hGint : IsIntervalPart G)
    (p t z : Level) (hpc : p ∈ closure G) (htp : t < p) (hzt : z ≤ t) (hz : z ∈ G)
    (hup : ∀ x ∈ G, x ≤ p) : t ∈ G := by
  have hε : (0:ℝ) < (p:ℝ) - (t:ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr htp)
  obtain ⟨x, hxG, hdist⟩ := Metric.mem_closure_iff.mp hpc _ hε
  have hxp : (x:ℝ) ≤ (p:ℝ) := Subtype.coe_le_coe.mpr (hup x hxG)
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxp)] at hdist
  have htx : t ≤ x := le_of_lt (Subtype.coe_lt_coe.mp (by linarith))
  exact hGint z hz x hxG ⟨hzt, htx⟩

private theorem eq_of_lower_end (I S G G' : Set Level) (a b p : Level)
    (hSI : S ⊆ I) (hG : G = connectedComponentIn S a) (ha : a ∈ S)
    (hG' : G' = connectedComponentIn S b) (hb : b ∈ S)
    (hlow : ∀ x ∈ I, p ≤ x) (hpG : p ∈ closure G) (hpG' : p ∈ closure G') : G = G' := by
  have haG : a ∈ G := by rw [hG]; exact mem_connectedComponentIn ha
  have hbG' : b ∈ G' := by rw [hG']; exact mem_connectedComponentIn hb
  have hGS : G ⊆ S := by rw [hG]; exact connectedComponentIn_subset _ _
  have hG'S : G' ⊆ S := by rw [hG']; exact connectedComponentIn_subset _ _
  have hGint : IsIntervalPart G := by
    rw [hG]; exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out
  have hG'int : IsIntervalPart G' := by
    rw [hG']; exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out
  by_cases hpS : p ∈ S
  · have h1 : p ∈ G := mem_of_closure_selected S G a p hG haG hpS hpG
    have h2 : p ∈ G' := mem_of_closure_selected S G' b p hG' hbG' hpS hpG'
    exact comp_eq_of_mem S G G' a b p hG hG' h1 h2
  · have hpnG : p ∉ G := fun h => hpS (hGS h)
    have hpnG' : p ∉ G' := fun h => hpS (hG'S h)
    have hGlow : ∀ x ∈ G, p ≤ x := fun x hx => hlow x (hSI (hGS hx))
    have hG'low : ∀ x ∈ G', p ≤ x := fun x hx => hlow x (hSI (hG'S hx))
    obtain ⟨z, hzG, hpz⟩ : ∃ z ∈ G, p < z := by
      obtain ⟨x, hxG, -⟩ := Metric.mem_closure_iff.mp hpG 1 one_pos
      exact ⟨x, hxG, lt_of_le_of_ne (hGlow x hxG) (fun h => hpnG (by rw [h]; exact hxG))⟩
    obtain ⟨z', hz'G, hpz'⟩ : ∃ z ∈ G', p < z := by
      obtain ⟨x, hxG, -⟩ := Metric.mem_closure_iff.mp hpG' 1 one_pos
      exact ⟨x, hxG, lt_of_le_of_ne (hG'low x hxG) (fun h => hpnG' (by rw [h]; exact hxG))⟩
    have hpt : p < min z z' := lt_min hpz hpz'
    have htG : min z z' ∈ G :=
      ray_mem_right G hGint p (min z z') z hpG hpt (min_le_left _ _) hzG hGlow
    have htG' : min z z' ∈ G' :=
      ray_mem_right G' hG'int p (min z z') z' hpG' hpt (min_le_right _ _) hz'G hG'low
    exact comp_eq_of_mem S G G' a b (min z z') hG hG' htG htG'

private theorem eq_of_upper_end (I S G G' : Set Level) (a b p : Level)
    (hSI : S ⊆ I) (hG : G = connectedComponentIn S a) (ha : a ∈ S)
    (hG' : G' = connectedComponentIn S b) (hb : b ∈ S)
    (hup : ∀ x ∈ I, x ≤ p) (hpG : p ∈ closure G) (hpG' : p ∈ closure G') : G = G' := by
  have haG : a ∈ G := by rw [hG]; exact mem_connectedComponentIn ha
  have hbG' : b ∈ G' := by rw [hG']; exact mem_connectedComponentIn hb
  have hGS : G ⊆ S := by rw [hG]; exact connectedComponentIn_subset _ _
  have hG'S : G' ⊆ S := by rw [hG']; exact connectedComponentIn_subset _ _
  have hGint : IsIntervalPart G := by
    rw [hG]; exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out
  have hG'int : IsIntervalPart G' := by
    rw [hG']; exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out
  by_cases hpS : p ∈ S
  · have h1 : p ∈ G := mem_of_closure_selected S G a p hG haG hpS hpG
    have h2 : p ∈ G' := mem_of_closure_selected S G' b p hG' hbG' hpS hpG'
    exact comp_eq_of_mem S G G' a b p hG hG' h1 h2
  · have hpnG : p ∉ G := fun h => hpS (hGS h)
    have hpnG' : p ∉ G' := fun h => hpS (hG'S h)
    have hGup : ∀ x ∈ G, x ≤ p := fun x hx => hup x (hSI (hGS hx))
    have hG'up : ∀ x ∈ G', x ≤ p := fun x hx => hup x (hSI (hG'S hx))
    obtain ⟨z, hzG, hzp⟩ : ∃ z ∈ G, z < p := by
      obtain ⟨x, hxG, -⟩ := Metric.mem_closure_iff.mp hpG 1 one_pos
      exact ⟨x, hxG, lt_of_le_of_ne (hGup x hxG) (fun h => hpnG (by rw [← h]; exact hxG))⟩
    obtain ⟨z', hz'G, hz'p⟩ : ∃ z ∈ G', z < p := by
      obtain ⟨x, hxG, -⟩ := Metric.mem_closure_iff.mp hpG' 1 one_pos
      exact ⟨x, hxG, lt_of_le_of_ne (hG'up x hxG) (fun h => hpnG' (by rw [← h]; exact hxG))⟩
    have htp : max z z' < p := max_lt hzp hz'p
    have htG : max z z' ∈ G :=
      ray_mem_left G hGint p (max z z') z hpG htp (le_max_left _ _) hzG hGup
    have htG' : max z z' ∈ G' :=
      ray_mem_left G' hG'int p (max z z') z' hpG' htp (le_max_right _ _) hz'G hG'up
    exact comp_eq_of_mem S G G' a b (max z z') hG hG' htG htG'

private theorem gap_of_ne (ξ : ℝ) (mulF : Level → ℝ) (I : Set Level) (hI : IsIntervalPart I)
    (p q : Level) (hp : p ∈ I) (hq : q ∈ I) (hpq : p ≤ q)
    (hne : connectedComponentIn (I ∩ {x | ξ / 8 < mulF x - 1}) p ≠
      connectedComponentIn (I ∩ {x | ξ / 8 < mulF x - 1}) q) :
    ∃ x ∈ I, p ≤ x ∧ x ≤ q ∧ mulF x ≤ 1 + ξ / 8 := by
  by_contra hno
  apply hne
  have hsub : Icc p q ⊆ I ∩ {x | ξ / 8 < mulF x - 1} := by
    intro x hx
    refine ⟨hI p hp q hq hx, ?_⟩
    by_contra hlow
    have hlow' : ¬ (ξ / 8 < mulF x - 1) := hlow
    exact hno ⟨x, hI p hp q hq hx, hx.1, hx.2, by linarith [not_lt.mp hlow']⟩
  have hpc : IsPreconnected (Icc p q) := isPreconnected_iff_ordConnected.mpr ordConnected_Icc
  have hqmem : q ∈ connectedComponentIn (I ∩ {x | ξ / 8 < mulF x - 1}) p :=
    hpc.subset_connectedComponentIn ⟨le_refl p, hpq⟩ hsub ⟨hpq, le_refl q⟩
  exact connectedComponentIn_eq hqmem

private theorem gap_between (ξ : ℝ) (mulF : Level → ℝ) (I G H : Set Level) (p q : Level)
    (hI : IsIntervalPart I) (hp : p ∈ I) (hq : q ∈ I)
    (hG : G = connectedComponentIn (I ∩ {x | ξ / 8 < mulF x - 1}) p)
    (hH : H = connectedComponentIn (I ∩ {x | ξ / 8 < mulF x - 1}) q)
    (hne : G ≠ H) (hpq : p ≤ q) :
    ∃ x ∈ I, p ≤ x ∧ x ≤ q ∧ mulF x ≤ 1 + ξ / 8 := by
  apply gap_of_ne ξ mulF I hI p q hp hq hpq
  rw [← hG, ← hH]
  exact hne

private theorem exists_greatest_low (ξ : ℝ) (mulF : Level → ℝ) (I : Set Level)
    (hcont : ContinuousOn (fun x : Level => mulF x) (closure I))
    (q : Level) (hne : ∃ x0, x0 ∈ closure I ∧ x0 ≤ q ∧ mulF x0 ≤ 1 + ξ / 8) :
    ∃ a : Level, (a ∈ closure I ∧ a ≤ q ∧ mulF a ≤ 1 + ξ / 8) ∧
      ∀ x : Level, (x ∈ closure I ∧ x ≤ q ∧ mulF x ≤ 1 + ξ / 8) → x ≤ a := by
  obtain ⟨x0, hx0⟩ := hne
  have hcl : IsClosed (closure I ∩ (fun x : Level => mulF x) ⁻¹' Iic (1 + ξ / 8) ∩ Iic q) :=
    (hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic).inter isClosed_Iic
  obtain ⟨a, ha⟩ := hcl.isCompact.exists_isGreatest ⟨x0, ⟨⟨hx0.1, hx0.2.2⟩, hx0.2.1⟩⟩
  exact ⟨a, ⟨ha.1.1.1, ha.1.2, ha.1.1.2⟩, fun x hx => ha.2 ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩⟩

private theorem exists_least_high (ξ : ℝ) (mulF : Level → ℝ) (I : Set Level)
    (hcont : ContinuousOn (fun x : Level => mulF x) (closure I))
    (q : Level) (hne : ∃ x0, x0 ∈ closure I ∧ q ≤ x0 ∧ mulF x0 ≤ 1 + ξ / 8) :
    ∃ b : Level, (b ∈ closure I ∧ q ≤ b ∧ mulF b ≤ 1 + ξ / 8) ∧
      ∀ x : Level, (x ∈ closure I ∧ q ≤ x ∧ mulF x ≤ 1 + ξ / 8) → b ≤ x := by
  obtain ⟨x0, hx0⟩ := hne
  have hcl : IsClosed (closure I ∩ (fun x : Level => mulF x) ⁻¹' Iic (1 + ξ / 8) ∩ Ici q) :=
    (hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic).inter isClosed_Ici
  obtain ⟨b, hb⟩ := hcl.isCompact.exists_isLeast ⟨x0, ⟨⟨hx0.1, hx0.2.2⟩, hx0.2.1⟩⟩
  exact ⟨b, ⟨hb.1.1.1, hb.1.2, hb.1.1.2⟩, fun x hx => hb.2 ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩⟩

private theorem proj_mem_Icc (a b : Level) (t : ℝ) (ht : t ∈ Icc (a:ℝ) (b:ℝ)) :
    projIcc (0:ℝ) 1 (by norm_num) t ∈ Icc a b := by
  have ha01 : (0:ℝ) ≤ (a:ℝ) := (Set.mem_Icc.mp a.2).1
  have hb01 : (b:ℝ) ≤ 1 := (Set.mem_Icc.mp b.2).2
  have ht01 : t ∈ Icc (0:ℝ) 1 := ⟨le_trans ha01 ht.1, le_trans ht.2 hb01⟩
  rw [projIcc_of_mem (by norm_num) ht01]
  exact ⟨Subtype.mk_le_mk.mpr ht.1, Subtype.mk_le_mk.mpr ht.2⟩

private theorem osc_lower (ξ : ℝ) (mulF curvF : Level → ℝ) (I : Set Level) (v C : ℝ)
    (hgeom : SignedHeightGeometryOn mulF curvF I v C) (hρ : 0 < ξ)
    (a p b : Level) (ha : a ∈ closure I) (hp : p ∈ closure I) (hb : b ∈ closure I)
    (hap : a ≤ p) (hpb : p ≤ b)
    (hma : mulF a ≤ 1 + ξ / 8)
    (hmp : 1 + ξ / 4 ≤ mulF p)
    (hmb : mulF b ≤ 1 + ξ / 8) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      ξ / (8 * ((b : ℝ) - (a : ℝ))) < |curvF x - curvF y| := by
  have hfund := hgeom.2.2.2.2.2
  have hlt1 : a < p := by
    rcases eq_or_lt_of_le hap with h | h
    · rw [h] at hma; linarith
    · exact h
  have hlt2 : p < b := by
    rcases eq_or_lt_of_le hpb with h | h
    · rw [← h] at hmb; linarith
    · exact h
  have hap' : (a:ℝ) ≤ (p:ℝ) := Subtype.coe_le_coe.mpr hap
  have hpb' : (p:ℝ) ≤ (b:ℝ) := Subtype.coe_le_coe.mpr hpb
  have hab' : (a:ℝ) ≤ (b:ℝ) := le_trans hap' hpb'
  have hab : a ≤ b := le_trans hap hpb
  have hA : (0:ℝ) < (p:ℝ) - (a:ℝ) := by linarith [Subtype.coe_lt_coe.mpr hlt1]
  have hCc : (0:ℝ) < (b:ℝ) - (p:ℝ) := by linarith [Subtype.coe_lt_coe.mpr hlt2]
  obtain ⟨hint1, heq1⟩ := hfund a ha p hp hap
  obtain ⟨hint2, heq2⟩ := hfund p hp b hb hpb
  have e1 : mulF p - mulF a =
      ∫ t in (a:ℝ)..(p:ℝ), curvF (projIcc (0:ℝ) 1 (by norm_num) t) := heq1
  have e2 : mulF b - mulF p =
      ∫ t in (p:ℝ)..(b:ℝ), curvF (projIcc (0:ℝ) 1 (by norm_num) t) := heq2
  have i1 : IntervalIntegrable (fun t : ℝ => curvF (projIcc (0:ℝ) 1 (by norm_num) t))
      MeasureTheory.volume (a:ℝ) (p:ℝ) := hint1
  have i2 : IntervalIntegrable (fun t : ℝ => curvF (projIcc (0:ℝ) 1 (by norm_num) t))
      MeasureTheory.volume (p:ℝ) (b:ℝ) := hint2
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ξ / (8 * ((b:ℝ) - (a:ℝ))) := ⟨_, rfl⟩
  rw [← hδ] at hcon
  have hδpos : 0 < δ := by rw [hδ]; apply div_pos hρ; nlinarith
  have hℓne : (b:ℝ) - (a:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hδeq : δ * (8 * ((b:ℝ) - (a:ℝ))) = ξ := by
    rw [hδ]; field_simp
  have hbound : ∀ t ∈ Icc (a:ℝ) (b:ℝ),
      |curvF (projIcc (0:ℝ) 1 (by norm_num) t) - curvF a| ≤ δ := by
    intro t ht
    exact hcon _ (proj_mem_Icc a b t ht) a (left_mem_Icc.mpr hab)
  have hU : ∫ t in (a:ℝ)..(p:ℝ), curvF (projIcc (0:ℝ) 1 (by norm_num) t) ≤
      ∫ t in (a:ℝ)..(p:ℝ), (curvF a + δ) := by
    apply intervalIntegral.integral_mono_on hap' i1 intervalIntegrable_const
    intro t ht
    have h := abs_le.mp (hbound t ⟨ht.1, le_trans ht.2 hpb'⟩)
    linarith [h.2]
  have hL : ∫ t in (p:ℝ)..(b:ℝ), (curvF a - δ) ≤
      ∫ t in (p:ℝ)..(b:ℝ), curvF (projIcc (0:ℝ) 1 (by norm_num) t) := by
    apply intervalIntegral.integral_mono_on hpb' intervalIntegrable_const i2
    intro t ht
    have h := abs_le.mp (hbound t ⟨le_trans hap' ht.1, ht.2⟩)
    linarith [h.1]
  have cU : ∫ t in (a:ℝ)..(p:ℝ), (curvF a + δ) = ((p:ℝ) - (a:ℝ)) * (curvF a + δ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have cL : ∫ t in (p:ℝ)..(b:ℝ), (curvF a - δ) = ((b:ℝ) - (p:ℝ)) * (curvF a - δ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have h1 : ξ / 8 ≤ ((p:ℝ) - (a:ℝ)) * (curvF a + δ) := by
    linarith
  have h2 : ((b:ℝ) - (p:ℝ)) * (curvF a - δ) ≤ -(ξ / 8) := by
    linarith
  have s1 : ((b:ℝ) - (p:ℝ)) * (ξ / 8) ≤
      ((b:ℝ) - (p:ℝ)) * (((p:ℝ) - (a:ℝ)) * (curvF a + δ)) :=
    mul_le_mul_of_nonneg_left h1 hCc.le
  have s2 : ((p:ℝ) - (a:ℝ)) * (ξ / 8) ≤
      ((p:ℝ) - (a:ℝ)) * (-(((b:ℝ) - (p:ℝ)) * (curvF a - δ))) :=
    mul_le_mul_of_nonneg_left (by linarith) hA.le
  have E : (((p:ℝ) - (a:ℝ)) + ((b:ℝ) - (p:ℝ))) * (ξ / 8) ≤
      2 * ((p:ℝ) - (a:ℝ)) * ((b:ℝ) - (p:ℝ)) * δ := by
    nlinarith [s1, s2]
  have E2 : (((b:ℝ) - (a:ℝ))) * (((b:ℝ) - (a:ℝ))) * ξ ≤
      2 * ((p:ℝ) - (a:ℝ)) * ((b:ℝ) - (p:ℝ)) * ξ := by
    have hm := mul_le_mul_of_nonneg_right E (by linarith : (0:ℝ) ≤ 8 * ((b:ℝ) - (a:ℝ)))
    have hr : 2 * ((p:ℝ) - (a:ℝ)) * ((b:ℝ) - (p:ℝ)) * δ * (8 * ((b:ℝ) - (a:ℝ))) =
        2 * ((p:ℝ) - (a:ℝ)) * ((b:ℝ) - (p:ℝ)) * ξ := by
      rw [← hδeq]; ring
    nlinarith [hm, hr]
  nlinarith [mul_pos hρ (add_pos (pow_pos hA 2) (pow_pos hCc 2))]

private theorem variation_sum_le (f : Level → ℝ) (A : Set Level → Set Level)
    (κ : Set Level → Level) (T : Finset (Set Level))
    (hord : ∀ G ∈ T, ∀ H ∈ T, G ≠ H → κ G ≤ κ H → ∀ x ∈ A G, ∀ y ∈ A H, x ≤ y) :
    ∑ G ∈ T, eVariationOn f (A G) ≤ eVariationOn f (⋃ G ∈ T, A G) := by
  classical
  revert hord
  induction T using Finset.induction_on_min_value κ with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    exact zero_le
  | insert a s has hmin ih =>
    intro hord
    have hord_s : ∀ G ∈ s, ∀ H ∈ s, G ≠ H → κ G ≤ κ H → ∀ x ∈ A G, ∀ y ∈ A H, x ≤ y :=
      fun G hG H hH hne hle => hord G (Finset.mem_insert_of_mem hG) H (Finset.mem_insert_of_mem hH) hne hle
    have ih' := ih hord_s
    rw [Finset.sum_insert has, Finset.set_biUnion_insert]
    have hab : ∀ x ∈ A a, ∀ y ∈ ⋃ G ∈ s, A G, x ≤ y := by
      intro x hx y hy
      obtain ⟨H, hH, hyH⟩ := Set.mem_iUnion₂.mp hy
      exact hord a (Finset.mem_insert_self _ _) H (Finset.mem_insert_of_mem hH)
        (fun h => has (by rw [h]; exact hH)) (hmin H hH) x hx y hyH
    calc eVariationOn f (A a) + ∑ G ∈ s, eVariationOn f (A G)
        ≤ eVariationOn f (A a) + eVariationOn f (⋃ G ∈ s, A G) := add_le_add le_rfl ih'
      _ ≤ eVariationOn f (A a ∪ ⋃ G ∈ s, A G) := eVariationOn.add_le_union f hab

private theorem card_int_bound (ξ : ℝ) (mulF curvF : Level → ℝ) (I : Set Level) (v C : ℝ)
    (hgeom : SignedHeightGeometryOn mulF curvF I v C) (hρ : 0 < ξ) (hv : 0 < v) (hC : 0 < C)
    (Fint : Finset (Set Level)) (pk : Set Level → Level)
    (hpkI : ∀ G ∈ Fint, pk G ∈ I)
    (hpkH : ∀ G ∈ Fint, 1 + ξ / 4 ≤ mulF (pk G))
    (hpkG : ∀ G ∈ Fint, G = connectedComponentIn (I ∩ {x | ξ / 8 < mulF x - 1}) (pk G))
    (hL : ∀ G ∈ Fint, ∃ x ∈ closure I, x ≤ pk G ∧ mulF x ≤ 1 + ξ / 8)
    (hR : ∀ G ∈ Fint, ∃ x ∈ closure I, pk G ≤ x ∧ mulF x ≤ 1 + ξ / 8) :
    (Fint.card : ℝ) ≤ 9 * C * v / (2 * Real.sqrt ξ) := by
  classical
  have hCv : 0 ≤ C * v := (mul_pos hC hv).le
  rcases Fint.eq_empty_or_nonempty with hempty | ⟨G0, hG0⟩
  · rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by nlinarith [mul_pos hC hv]) (by positivity)
  have hIint : IsIntervalPart I := hgeom.1
  have hcont : ContinuousOn (fun x : Level => mulF x) (closure I) := hgeom.2.1
  have hcw : cutHullWidth ((fun p : Level => (p : ℝ)) '' I) ≤ C * v := hgeom.2.2.1
  have hvar : eVariationOn curvF (closure I) < ⊤ := hgeom.2.2.2.1
  have hvarR : (eVariationOn curvF (closure I)).toReal ≤ C * v := hgeom.2.2.2.2.1
  have hρne : ξ ≠ 0 := hρ.ne'

  have hexA : ∀ G ∈ Fint, ∃ a : Level, (a ∈ closure I ∧ a ≤ pk G ∧ mulF a ≤ 1 + ξ / 8) ∧
      ∀ x : Level, (x ∈ closure I ∧ x ≤ pk G ∧ mulF x ≤ 1 + ξ / 8) → x ≤ a :=
    fun G hG => exists_greatest_low ξ mulF I hcont (pk G) (hL G hG)
  have hexB : ∀ G ∈ Fint, ∃ b : Level, (b ∈ closure I ∧ pk G ≤ b ∧ mulF b ≤ 1 + ξ / 8) ∧
      ∀ x : Level, (x ∈ closure I ∧ pk G ≤ x ∧ mulF x ≤ 1 + ξ / 8) → b ≤ x :=
    fun G hG => exists_least_high ξ mulF I hcont (pk G) (hR G hG)
  choose! aF haF using hexA
  choose! bF hbF using hexB
  have hap_lt : ∀ G ∈ Fint, aF G < pk G := by
    intro G hG
    refine lt_of_le_of_ne (haF G hG).1.2.1 (fun h => ?_)
    have h2 := (haF G hG).1.2.2
    rw [h] at h2
    linarith [hpkH G hG]
  have hpb_lt : ∀ G ∈ Fint, pk G < bF G := by
    intro G hG
    refine lt_of_le_of_ne (hbF G hG).1.2.1 (fun h => ?_)
    have h2 := (hbF G hG).1.2.2
    rw [← h] at h2
    linarith [hpkH G hG]
  have hℓpos : ∀ G ∈ Fint, (0:ℝ) < (bF G : ℝ) - (aF G : ℝ) := by
    intro G hG
    have h1 := Subtype.coe_lt_coe.mpr (hap_lt G hG)
    have h2 := Subtype.coe_lt_coe.mpr (hpb_lt G hG)
    linarith
  have hIord : I.OrdConnected := ⟨by intro x hx y hy; exact hIint x hx y hy⟩
  have hOrd : (closure I).OrdConnected :=
    isPreconnected_iff_ordConnected.mp (isPreconnected_iff_ordConnected.mpr hIord).closure
  have hsubcl : ∀ G ∈ Fint, Icc (aF G) (bF G) ⊆ closure I := fun G hG =>
    hOrd.out (haF G hG).1.1 (hbF G hG).1.1
  have hord : ∀ G ∈ Fint, ∀ H ∈ Fint, G ≠ H → pk G ≤ pk H →
      ∀ x ∈ Icc (aF G) (bF G), ∀ y ∈ Icc (aF H) (bF H), x ≤ y := by
    intro G hG H hH hne hle x hx y hy
    obtain ⟨x0, hx0I, hx01, hx02, hx03⟩ := gap_between ξ mulF I G H (pk G) (pk H) hIint
      (hpkI G hG) (hpkI H hH) (hpkG G hG) (hpkG H hH) hne hle
    have hx0cl : x0 ∈ closure I := subset_closure hx0I
    have h1 : bF G ≤ x0 := (hbF G hG).2 x0 ⟨hx0cl, hx01, hx03⟩
    have h2 : x0 ≤ aF H := (haF H hH).2 x0 ⟨hx0cl, hx02, hx03⟩
    exact hx.2.trans (h1.trans (h2.trans hy.1))

  have hVw : ∀ G ∈ Fint, ENNReal.ofReal (ξ / (8 * ((bF G : ℝ) - (aF G : ℝ)))) ≤
      eVariationOn curvF (Icc (aF G) (bF G)) := by
    intro G hG
    obtain ⟨x, hx, y, hy, hxy⟩ := osc_lower ξ mulF curvF I v C hgeom hρ (aF G) (pk G) (bF G)
      (haF G hG).1.1 (subset_closure (hpkI G hG)) (hbF G hG).1.1
      (haF G hG).1.2.1 (hbF G hG).1.2.1 (haF G hG).1.2.2 (hpkH G hG) (hbF G hG).1.2.2
    calc ENNReal.ofReal (ξ / (8 * ((bF G : ℝ) - (aF G : ℝ))))
        ≤ ENNReal.ofReal |curvF x - curvF y| :=
          ENNReal.ofReal_le_ofReal hxy.le
      _ = edist (curvF x) (curvF y) := by
          rw [edist_dist, Real.dist_eq]
      _ ≤ eVariationOn curvF (Icc (aF G) (bF G)) := eVariationOn.edist_le _ hx hy
  have hnn : ∀ G ∈ Fint, 0 ≤ ξ / (8 * ((bF G : ℝ) - (aF G : ℝ))) := fun G hG =>
    div_nonneg hρ.le (by linarith [hℓpos G hG])
  have hQ : ∑ G ∈ Fint, ξ / (8 * ((bF G : ℝ) - (aF G : ℝ))) ≤ C * v := by
    have hbig : ∑ G ∈ Fint, eVariationOn curvF (Icc (aF G) (bF G)) ≤
        eVariationOn curvF (closure I) :=
      le_trans (variation_sum_le curvF (fun G => Icc (aF G) (bF G)) pk Fint
          (fun G hG H hH hne hle => hord G hG H hH hne hle))
        (eVariationOn.mono _ (Set.iUnion₂_subset (fun G hG => hsubcl G hG)))
    have hV : eVariationOn curvF (closure I) ≤ ENNReal.ofReal (C * v) :=
      (ENNReal.le_ofReal_iff_toReal_le hvar.ne hCv).mpr hvarR
    have h : ∑ G ∈ Fint, ENNReal.ofReal (ξ / (8 * ((bF G : ℝ) - (aF G : ℝ)))) ≤ ENNReal.ofReal (C * v) :=
      le_trans (le_trans (Finset.sum_le_sum (fun G hG => hVw G hG)) hbig) hV
    rw [← ENNReal.ofReal_sum_of_nonneg hnn] at h
    exact (ENNReal.ofReal_le_ofReal_iff hCv).mp h

  have hcoe : ∑ G ∈ Fint, ((bF G : ℝ) - (aF G : ℝ)) ≤ C * v := by
    obtain ⟨a0, ha0⟩ := (isClosed_closure.isCompact).exists_isLeast
      ⟨pk G0, subset_closure (hpkI G0 hG0)⟩
    obtain ⟨b0, hb0⟩ := (isClosed_closure.isCompact).exists_isGreatest
      ⟨pk G0, subset_closure (hpkI G0 hG0)⟩
    have hsubab : closure I ⊆ Icc a0 b0 := fun x hx => ⟨ha0.2 hx, hb0.2 hx⟩
    have hmono : MonotoneOn (fun x : Level => (x : ℝ)) (closure I) :=
      fun x _ y _ hxy => Subtype.coe_le_coe.mpr hxy
    have hV0 : eVariationOn (fun x : Level => (x : ℝ)) (closure I) ≤
        ENNReal.ofReal ((b0 : ℝ) - (a0 : ℝ)) := by
      have h := (hmono.eVariationOn_eq ha0.1 hb0.1).le
      rw [inter_eq_left.mpr hsubab] at h
      exact h
    obtain ⟨img, himg⟩ : ∃ img : Set ℝ, img = (fun p : Level => (p : ℝ)) '' I := ⟨_, rfl⟩
    rw [← himg] at hcw
    have himg_ne : img.Nonempty := by
      rw [himg]; exact ⟨(pk G0 : ℝ), pk G0, hpkI G0 hG0, rfl⟩
    have hbdd_above : BddAbove img := by
      refine ⟨1, ?_⟩
      rw [himg]; rintro _ ⟨x, _, rfl⟩; exact (Set.mem_Icc.mp x.2).2
    have hbdd_below : BddBelow img := by
      refine ⟨0, ?_⟩
      rw [himg]; rintro _ ⟨x, _, rfl⟩; exact (Set.mem_Icc.mp x.2).1
    have hclosedT : IsClosed ((fun x : Level => (x : ℝ)) ⁻¹' Icc (sInf img) (sSup img)) :=
      isClosed_Icc.preimage continuous_subtype_val
    have hIT : I ⊆ (fun x : Level => (x : ℝ)) ⁻¹' Icc (sInf img) (sSup img) := by
      intro x hx
      have hxi : (x : ℝ) ∈ img := by rw [himg]; exact ⟨x, hx, rfl⟩
      exact ⟨csInf_le hbdd_below hxi, le_csSup hbdd_above hxi⟩
    have hclT := closure_minimal hIT hclosedT
    have ha0T : sInf img ≤ (a0 : ℝ) := (hclT ha0.1).1
    have hb0T : (b0 : ℝ) ≤ sSup img := (hclT hb0.1).2
    have hwid : sSup img - sInf img ≤ C * v := by
      unfold cutHullWidth at hcw
      rwa [ite_eq_right himg_ne.ne_empty] at hcw
    have hab0 : (b0 : ℝ) - (a0 : ℝ) ≤ C * v := by linarith
    have hVc : ∀ G ∈ Fint, ENNReal.ofReal ((bF G : ℝ) - (aF G : ℝ)) ≤
        eVariationOn (fun x : Level => (x : ℝ)) (Icc (aF G) (bF G)) := by
      intro G hG
      have hle : aF G ≤ bF G := le_trans (haF G hG).1.2.1 (hbF G hG).1.2.1
      have hlec : (aF G : ℝ) ≤ (bF G : ℝ) := Subtype.coe_le_coe.mpr hle
      calc ENNReal.ofReal ((bF G : ℝ) - (aF G : ℝ))
          = ENNReal.ofReal |(aF G : ℝ) - (bF G : ℝ)| := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlec)]
        _ = edist (aF G : ℝ) (bF G : ℝ) := by rw [edist_dist, Real.dist_eq]
        _ ≤ eVariationOn (fun x : Level => (x : ℝ)) (Icc (aF G) (bF G)) :=
            eVariationOn.edist_le (fun x : Level => (x : ℝ)) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    have hbig2 : ∑ G ∈ Fint, eVariationOn (fun x : Level => (x : ℝ)) (Icc (aF G) (bF G)) ≤
        eVariationOn (fun x : Level => (x : ℝ)) (closure I) :=
      le_trans (variation_sum_le (fun x : Level => (x : ℝ)) (fun G => Icc (aF G) (bF G)) pk Fint
          (fun G hG H hH hne hle => hord G hG H hH hne hle))
        (eVariationOn.mono _ (Set.iUnion₂_subset (fun G hG => hsubcl G hG)))
    have h : ∑ G ∈ Fint, ENNReal.ofReal ((bF G : ℝ) - (aF G : ℝ)) ≤ ENNReal.ofReal (C * v) :=
      calc ∑ G ∈ Fint, ENNReal.ofReal ((bF G : ℝ) - (aF G : ℝ))
          ≤ ∑ G ∈ Fint, eVariationOn (fun x : Level => (x : ℝ)) (Icc (aF G) (bF G)) :=
            Finset.sum_le_sum hVc
        _ ≤ eVariationOn (fun x : Level => (x : ℝ)) (closure I) := hbig2
        _ ≤ ENNReal.ofReal ((b0 : ℝ) - (a0 : ℝ)) := hV0
        _ ≤ ENNReal.ofReal (C * v) := ENNReal.ofReal_le_ofReal hab0
    have hnn2 : ∀ G ∈ Fint, 0 ≤ (bF G : ℝ) - (aF G : ℝ) := fun G hG => (hℓpos G hG).le
    rw [← ENNReal.ofReal_sum_of_nonneg hnn2] at h
    exact (ENNReal.ofReal_le_ofReal_iff hCv).mp h

  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt ξ := ⟨_, rfl⟩
  rw [← ht]
  have htpos : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr hρ
  have ht2 : t ^ 2 = ξ := by rw [ht]; exact Real.sq_sqrt hρ.le
  have hterm : ∀ G ∈ Fint, 2 / t - ((bF G : ℝ) - (aF G : ℝ)) / t ^ 2 ≤
      1 / ((bF G : ℝ) - (aF G : ℝ)) := by
    intro G hG
    have hl := hℓpos G hG
    rw [div_sub_div _ _ htpos.ne' (by positivity), div_le_div_iff₀ (by positivity) hl]
    nlinarith [mul_nonneg htpos.le (sq_nonneg (t - ((bF G : ℝ) - (aF G : ℝ))))]
  have hsum_terms := Finset.sum_le_sum hterm
  have hLHS : ∑ G ∈ Fint, (2 / t - ((bF G : ℝ) - (aF G : ℝ)) / t ^ 2) =
      (Fint.card : ℝ) * (2 / t) - (∑ G ∈ Fint, ((bF G : ℝ) - (aF G : ℝ))) / t ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.sum_div, nsmul_eq_mul]
  have hRHS : ∑ G ∈ Fint, 1 / ((bF G : ℝ) - (aF G : ℝ)) =
      (8 / ξ) * ∑ G ∈ Fint, ξ / (8 * ((bF G : ℝ) - (aF G : ℝ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G hG
    have hl := (hℓpos G hG).ne'
    field_simp
  have hkey : (Fint.card : ℝ) * (2 / t) - (∑ G ∈ Fint, ((bF G : ℝ) - (aF G : ℝ))) / t ^ 2 ≤
      (8 / ξ) * (C * v) := by
    have h1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0:ℝ) ≤ 8 / ξ)
    rw [← hLHS]
    rw [← hRHS] at h1
    linarith
  have hS : (∑ G ∈ Fint, ((bF G : ℝ) - (aF G : ℝ))) / t ^ 2 ≤ C * v / ξ := by
    rw [ht2]
    exact div_le_div_of_nonneg_right hcoe hρ.le
  have h9 : (Fint.card : ℝ) * (2 / t) ≤ 9 * C * v / ξ := by
    have e : (8 / ξ) * (C * v) + C * v / ξ = 9 * C * v / ξ := by
      field_simp; ring
    linarith

  have hfin : (Fint.card : ℝ) ≤ 9 * C * v / (2 * t) := by
    have e1 : (Fint.card : ℝ) = (Fint.card : ℝ) * (2 / t) * t / 2 := by
      field_simp
    have e2 : 9 * C * v / (2 * t) = (9 * C * v / ξ) * t / 2 := by
      rw [← ht2]; field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right h9 htpos.le
  exact hfin

private theorem height_count (ξ : ℝ) (mulF curvF : Level → ℝ) (I : Set Level) (v C : ℝ)
    (hgeom : SignedHeightGeometryOn mulF curvF I v C) (hρ : 0 < ξ) (hv : 0 < v) (hC : 0 < C)
    (F : Finset (Set Level)) (hF : ∀ G ∈ F, SignedHeightComponent ξ mulF I G) :
    (F.card : ℝ) ≤ (2 + 5 * C) * (1 + v / Real.sqrt ξ) := by
  classical
  have hIint : IsIntervalPart I := hgeom.1
  have hw : ∀ G ∈ F, ∃ p : Level, p ∈ I ∧ 1 + ξ / 4 ≤ mulF p ∧
      G = connectedComponentIn (I ∩ {x | ξ / 8 < mulF x - 1}) p := by
    intro G hG
    obtain ⟨p, hpI, hlow, hup, hGeq⟩ := hF G hG
    exact ⟨p, hpI, by linarith, hGeq⟩
  choose! pk hpkI hpkH hpkG using hw
  have hgap : ∀ G ∈ F, ∀ H ∈ F, G ≠ H → pk G ≤ pk H →
      ∃ x ∈ I, pk G ≤ x ∧ x ≤ pk H ∧ mulF x ≤ 1 + ξ / 8 := fun G hG H hH hne hle =>
    gap_between ξ mulF I G H (pk G) (pk H) hIint (hpkI G hG) (hpkI H hH) (hpkG G hG) (hpkG H hH) hne hle
  obtain ⟨hL, hLdef⟩ : ∃ hL : Set Level → Prop, ∀ G, hL G ↔
      ∃ x ∈ closure I, x ≤ pk G ∧ mulF x ≤ 1 + ξ / 8 :=
    ⟨_, fun G => Iff.rfl⟩
  obtain ⟨hR, hRdef⟩ : ∃ hR : Set Level → Prop, ∀ G, hR G ↔
      ∃ x ∈ closure I, pk G ≤ x ∧ mulF x ≤ 1 + ξ / 8 :=
    ⟨_, fun G => Iff.rfl⟩
  obtain ⟨Fint, hFint⟩ : ∃ Fint : Finset (Set Level), ∀ G, G ∈ Fint ↔ G ∈ F ∧ hL G ∧ hR G :=
    ⟨F.filter (fun G => hL G ∧ hR G), fun G => by rw [Finset.mem_filter]⟩
  have hcover : F ⊆ Fint ∪ F.filter (fun G => ¬ hR G) ∪ F.filter (fun G => ¬ hL G) := by
    intro G hG
    by_cases h1 : hL G <;> by_cases h2 : hR G
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((hFint G).2 ⟨hG, h1, h2⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, h1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, h2⟩))
  have hnoR : (F.filter (fun G => ¬ hR G)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro G hG H hH
    rw [Finset.mem_filter] at hG hH
    by_contra hne
    rcases lt_trichotomy (pk G) (pk H) with hlt | heq | hgt
    · obtain ⟨x, hxI, hx1, -, hx3⟩ := hgap G hG.1 H hH.1 hne hlt.le
      exact hG.2 ((hRdef G).2 ⟨x, subset_closure hxI, hx1, hx3⟩)
    · exact hne ((hpkG G hG.1).trans (by rw [heq]; exact (hpkG H hH.1).symm))
    · obtain ⟨x, hxI, hx1, -, hx3⟩ := hgap H hH.1 G hG.1 (Ne.symm hne) hgt.le
      exact hH.2 ((hRdef H).2 ⟨x, subset_closure hxI, hx1, hx3⟩)
  have hnoL : (F.filter (fun G => ¬ hL G)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro G hG H hH
    rw [Finset.mem_filter] at hG hH
    by_contra hne
    rcases lt_trichotomy (pk G) (pk H) with hlt | heq | hgt
    · obtain ⟨x, hxI, -, hx2, hx3⟩ := hgap G hG.1 H hH.1 hne hlt.le
      exact hH.2 ((hLdef H).2 ⟨x, subset_closure hxI, hx2, hx3⟩)
    · exact hne ((hpkG G hG.1).trans (by rw [heq]; exact (hpkG H hH.1).symm))
    · obtain ⟨x, hxI, -, hx2, hx3⟩ := hgap H hH.1 G hG.1 (Ne.symm hne) hgt.le
      exact hG.2 ((hLdef G).2 ⟨x, subset_closure hxI, hx2, hx3⟩)
  have hcard : F.card ≤ Fint.card + 2 := by
    have h1 : F.card ≤ (Fint ∪ F.filter (fun G => ¬ hR G) ∪ F.filter (fun G => ¬ hL G)).card :=
      Finset.card_le_card hcover
    have h2 := Finset.card_union_le (Fint ∪ F.filter (fun G => ¬ hR G)) (F.filter (fun G => ¬ hL G))
    have h3 := Finset.card_union_le Fint (F.filter (fun G => ¬ hR G))
    omega
  have hint := card_int_bound ξ mulF curvF I v C hgeom hρ hv hC Fint pk
    (fun G hG => hpkI G ((hFint G).1 hG).1)
    (fun G hG => hpkH G ((hFint G).1 hG).1)
    (fun G hG => hpkG G ((hFint G).1 hG).1)
    (fun G hG => (hLdef G).1 ((hFint G).1 hG).2.1)
    (fun G hG => (hRdef G).1 ((hFint G).1 hG).2.2)
  have hcardR : (F.card : ℝ) ≤ (Fint.card : ℝ) + 2 := by exact_mod_cast hcard
  have hsq : 0 < Real.sqrt ξ := Real.sqrt_pos.mpr hρ
  have hx : 9 * C * v / (2 * Real.sqrt ξ) = (9 / 2) * C * (v / Real.sqrt ξ) := by
    field_simp
  have hxnn : 0 ≤ v / Real.sqrt ξ := div_nonneg hv.le hsq.le
  rw [hx] at hint
  nlinarith [mul_nonneg hC.le hxnn]

theorem signedHeightComponents (ξ : ℝ) (mulF curvF : Level → ℝ)
    (I : Set Level) (v C : ℝ) (hρ : 0 < ξ) (hv : 0 < v) (hC : 0 < C)
    (hgeom : SignedHeightGeometryOn mulF curvF I v C) :
    ∃ parts : List (Set Level), SignedHeightComponentsOn ξ mulF I v (2+5*C) parts := by
  have hfin : {G : Set Level | SignedHeightComponent ξ mulF I G}.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈(2 + 5 * C) * (1 + v / Real.sqrt ξ)⌉₊ + 1)
    have h1 := height_count ξ mulF curvF I v C hgeom hρ hv hC F
      (fun G hG => hFsub (Finset.mem_coe.mpr hG))
    rw [hFcard] at h1
    have h2 := Nat.le_ceil ((2 + 5 * C) * (1 + v / Real.sqrt ξ))
    push_cast at h1
    linarith
  refine ⟨hfin.toFinset.toList, ?_⟩
  have hmem : ∀ G, G ∈ hfin.toFinset.toList ↔ SignedHeightComponent ξ mulF I G := by
    intro G
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]
    rfl
  have hlen : ((hfin.toFinset.toList).length : ℝ) ≤ (2 + 5 * C) * (1 + v / Real.sqrt ξ) := by
    rw [Finset.length_toList]
    exact height_count ξ mulF curvF I v C hgeom hρ hv hC hfin.toFinset
      (fun G hG => (Set.Finite.mem_toFinset hfin).mp hG)
  unfold SignedHeightComponentsOn
  refine ⟨Finset.nodup_toList _, hmem, ?_, ?_, ?_, hlen⟩
  · intro G hG
    have hs := (hmem G).mp hG
    exact ⟨selectedHeightComponent_measurable ξ mulF I G hs,
      selectedHeightComponent_interval ξ mulF I G hs,
      selectedHeightComponent_subset_interval ξ mulF I G hs⟩
  · intro G hG G' hG' hne
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨p, -, -, -, hGeq⟩ := (hmem G).mp hG
    obtain ⟨p', -, -, -, hG'eq⟩ := (hmem G').mp hG'
    exact hne (comp_eq_of_mem _ G G' p p' x hGeq hG'eq hx hx')
  · intro G hG G' hG' p hp
    obtain ⟨p1, hp1I, hp1A, -, hG1⟩ := (hmem G).mp hG
    obtain ⟨p2, hp2I, hp2A, -, hG2⟩ := (hmem G').mp hG'
    have ha1 : p1 ∈ I ∩ {x | ξ / 8 < mulF x - 1} := ⟨hp1I, hp1A⟩
    have ha2 : p2 ∈ I ∩ {x | ξ / 8 < mulF x - 1} := ⟨hp2I, hp2A⟩
    rcases hp with ⟨hlow, hpG, hpG'⟩ | ⟨hup, hpG, hpG'⟩
    · exact eq_of_lower_end I _ G G' p1 p2 p inter_subset_left hG1 ha1 hG2 ha2
        hlow.2.2 hpG hpG'
    · exact eq_of_upper_end I _ G G' p1 p2 p inter_subset_left hG1 ha1 hG2 ha2
        hup.2.2 hpG hpG'

end
end SKSharp
