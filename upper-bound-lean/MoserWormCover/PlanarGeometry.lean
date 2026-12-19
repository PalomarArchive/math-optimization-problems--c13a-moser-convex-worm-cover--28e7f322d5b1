module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
public import MoserWormCover.WormDefs


@[expose] public section

section GeomArea
/-
Copyright (c) 2026 Ethan Keller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ethan Keller
-/


open MeasureTheory Complex Set
open scoped ENNReal

namespace MoserWorm

noncomputable def cross (u v : Plane) : ℝ := u.re * v.im - u.im * v.re

@[simp] theorem cross_apply (u v : Plane) : cross u v = u.re * v.im - u.im * v.re := rfl

theorem cross_eq_im_conj_mul (u v : Plane) : cross u v = ((starRingEnd Plane) u * v).im := by
  simp only [cross_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem cross_self (u : Plane) : cross u u = 0 := by simp only [cross_apply]; ring

theorem cross_swap (u v : Plane) : cross u v = -cross v u := by simp only [cross_apply]; ring

theorem cross_isLinearMap_right (u : Plane) : IsLinearMap ℝ (cross u) := by
  constructor
  · intro x y
    simp only [cross_apply, Complex.add_re, Complex.add_im]
    ring
  · intro t x
    simp only [cross_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

noncomputable def crossL (u : Plane) : Plane →ₗ[ℝ] ℝ :=
  IsLinearMap.mk' (cross u) (cross_isLinearMap_right u)

@[simp] theorem crossL_apply (u z : Plane) : crossL u z = cross u z := rfl

theorem cross_smul_right (u : Plane) (t : ℝ) (v : Plane) : cross u (t • v) = t * cross u v := by
  simp only [cross_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring


theorem volume_setOf_cross_eq (u : Plane) (hu : u ≠ 0) (c : ℝ) :
    volume {z : Plane | cross u z = c} = 0 := by
  have hN : 0 < u.re * u.re + u.im * u.im := by
    simpa [Complex.normSq_apply] using Complex.normSq_pos.mpr hu
  have hIu : cross u (Complex.I * u) = u.re * u.re + u.im * u.im := by
    simp only [cross_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hker : volume {z : Plane | cross u z = 0} = 0 := by
    have hset : {z : Plane | cross u z = 0} = (LinearMap.ker (crossL u) : Set Plane) := by
      ext z
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, crossL_apply]
    rw [hset]
    refine Measure.addHaar_submodule volume _ fun htop => ?_
    have hmem : Complex.I * u ∈ LinearMap.ker (crossL u) := by rw [htop]; trivial
    rw [LinearMap.mem_ker, crossL_apply, hIu] at hmem
    exact absurd hmem (ne_of_gt hN)
  have hcp : cross u ((c / (u.re * u.re + u.im * u.im)) • (Complex.I * u)) = c := by
    rw [cross_smul_right, hIu]
    exact div_mul_cancel₀ c (ne_of_gt hN)
  set p : Plane := (c / (u.re * u.re + u.im * u.im)) • (Complex.I * u) with hp
  have hshift : {z : Plane | cross u z = c} = (fun w => p + w) '' {z : Plane | cross u z = 0} := by
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨z - p, ?_, by ring⟩
      have e : cross u (z - p) = cross u z - cross u p := by
        simp only [cross_apply, Complex.sub_re, Complex.sub_im]
        ring
      rw [e, hz, hcp, sub_self]
    · rintro ⟨y, hy, rfl⟩
      have e : cross u (p + y) = cross u p + cross u y := by
        simp only [cross_apply, Complex.add_re, Complex.add_im]
        ring
      rw [e, hy, hcp, add_zero]
  have himg : (fun w : Plane => p + w) '' {z : Plane | cross u z = 0}
      = (fun w : Plane => -p + w) ⁻¹' {z : Plane | cross u z = 0} := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hz
      exact ⟨-p + z, hz, by ring⟩
  rw [hshift, himg, measure_preimage_add]
  exact hker

theorem volume_cross_line (u p : Plane) (hu : u ≠ 0) :
    volume {z : Plane | cross u (z - p) = 0} = 0 := by
  have h : {z : Plane | cross u (z - p) = 0} = {z : Plane | cross u z = cross u p} := by
    ext z
    have e : cross u (z - p) = cross u z - cross u p := by
      simp only [cross_apply, Complex.sub_re, Complex.sub_im]
      ring
    simp only [Set.mem_ofPred_eq, e, sub_eq_zero]
  rw [h]
  exact volume_setOf_cross_eq u hu _


private theorem volume_image_add (a : Plane) (s : Set Plane) :
    volume ((fun z => a + z) '' s) = volume s := by
  simp


private def stdTriangle : Set Plane := {z : Plane | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

private def stdTriangleR : Set Plane := {z : Plane | z.re ≤ 1 ∧ z.im ≤ 1 ∧ 1 ≤ z.re + z.im}

private def unitSquare : Set Plane :=
  {z : Plane | z.re ∈ Set.Icc (0 : ℝ) 1 ∧ z.im ∈ Set.Icc (0 : ℝ) 1}

private theorem convex_stdTriangle : Convex ℝ stdTriangle := by
  intro x hx y hy s t hs ht hst
  simp only [stdTriangle, Set.mem_ofPred_eq] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg hs hx1) (mul_nonneg ht hy1),
    add_nonneg (mul_nonneg hs hx2) (mul_nonneg ht hy2), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx3 hs, mul_le_mul_of_nonneg_left hy3 ht]

private theorem measurableSet_stdTriangle : MeasurableSet stdTriangle := by
  have h1 : MeasurableSet {z : Plane | 0 ≤ z.re} :=
    measurableSet_le measurable_const Complex.measurable_re
  have h2 : MeasurableSet {z : Plane | 0 ≤ z.im} :=
    measurableSet_le measurable_const Complex.measurable_im
  have h3 : MeasurableSet {z : Plane | z.re + z.im ≤ 1} :=
    measurableSet_le (Complex.measurable_re.add Complex.measurable_im) measurable_const
  have h : stdTriangle =
      {z : Plane | 0 ≤ z.re} ∩ ({z : Plane | 0 ≤ z.im} ∩ {z : Plane | z.re + z.im ≤ 1}) := by
    ext z
    simp only [stdTriangle, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [h]
  exact h1.inter (h2.inter h3)

private theorem measurableSet_stdTriangleR : MeasurableSet stdTriangleR := by
  have h1 : MeasurableSet {z : Plane | z.re ≤ 1} :=
    measurableSet_le Complex.measurable_re measurable_const
  have h2 : MeasurableSet {z : Plane | z.im ≤ 1} :=
    measurableSet_le Complex.measurable_im measurable_const
  have h3 : MeasurableSet {z : Plane | 1 ≤ z.re + z.im} :=
    measurableSet_le measurable_const (Complex.measurable_re.add Complex.measurable_im)
  have h : stdTriangleR
      = {z : Plane | z.re ≤ 1} ∩ ({z : Plane | z.im ≤ 1} ∩ {z : Plane | 1 ≤ z.re + z.im}) := by
    ext z
    simp only [stdTriangleR, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [h]
  exact h1.inter (h2.inter h3)

private theorem stdTriangle_eq_hull : convexHull ℝ ({0, 1, I} : Set Plane) = stdTriangle := by
  apply Subset.antisymm
  · apply convexHull_min _ convex_stdTriangle
    rintro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · simp only [stdTriangle, Set.mem_ofPred_eq, Complex.zero_re, Complex.zero_im]
      norm_num
    · simp only [stdTriangle, Set.mem_ofPred_eq, Complex.one_re, Complex.one_im]
      norm_num
    · simp only [stdTriangle, Set.mem_ofPred_eq, Complex.I_re, Complex.I_im]
      norm_num
  · intro z hz
    simp only [stdTriangle, Set.mem_ofPred_eq] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    have h0 : (0 : Plane) ∈ convexHull ℝ ({0, 1, I} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have hone : (1 : Plane) ∈ convexHull ℝ ({0, 1, I} : Set Plane) :=
      subset_convexHull ℝ _ (by simp)
    have hI : I ∈ convexHull ℝ ({0, 1, I} : Set Plane) := subset_convexHull ℝ _ (by simp)
    rcases eq_or_lt_of_le (add_nonneg h1 h2) with heq | hpos
    · have hre : z.re = 0 := by linarith
      have him : z.im = 0 := by linarith
      have hz0 : z = 0 := Complex.ext hre him
      rw [hz0]
      exact h0
    · have hσ0 : z.re + z.im ≠ 0 := ne_of_gt hpos
      have hw : ((z.re / (z.re + z.im)) • (1 : Plane) + (z.im / (z.re + z.im)) • I)
          ∈ convexHull ℝ ({0, 1, I} : Set Plane) :=
        (convex_convexHull ℝ _) hone hI (div_nonneg h1 hpos.le) (div_nonneg h2 hpos.le)
          (by field_simp)
      have hcomb := (convex_convexHull ℝ ({0, 1, I} : Set Plane)) hw h0 hpos.le
        (by linarith : (0 : ℝ) ≤ 1 - (z.re + z.im)) (by ring)
      have hzeq : (z.re + z.im) • ((z.re / (z.re + z.im)) • (1 : Plane)
          + (z.im / (z.re + z.im)) • I) + (1 - (z.re + z.im)) • (0 : Plane) = z := by
        apply Complex.ext <;>
          · simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
              Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re,
              Complex.zero_im, smul_eq_mul]
            field_simp
            ring
      rw [← hzeq]
      exact hcomb

private theorem volume_unitSquare : volume unitSquare = 1 := by
  have h : unitSquare = Complex.measurableEquivRealProd ⁻¹' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    ext z
    simp only [unitSquare, Set.mem_preimage, Complex.measurableEquivRealProd_apply,
      Set.mem_prod, Set.mem_ofPred_eq]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl]
  rw [Measure.prod_prod, Real.volume_Icc]
  norm_num

private theorem volume_stdTriangleR : volume stdTriangleR = volume stdTriangle := by
  have h : stdTriangleR =
      (fun z : Plane => -z) ⁻¹' ((fun z : Plane => (1 + I) + z) ⁻¹' stdTriangle) := by
    ext z
    simp only [stdTriangle, stdTriangleR, Set.mem_preimage, Set.mem_ofPred_eq,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  rw [h, show (fun z : Plane => -z) = Neg.neg from rfl, Measure.measure_preimage_neg]
  exact measure_preimage_add volume _ _

private theorem volume_stdTriangle : volume stdTriangle = ENNReal.ofReal (1 / 2) := by
  have hunion : stdTriangle ∪ stdTriangleR = unitSquare := by
    ext z
    simp only [stdTriangle, stdTriangleR, unitSquare, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
      · exact ⟨⟨by linarith, h1⟩, ⟨by linarith, h2⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rcases le_total (z.re + z.im) 1 with h | h
      · exact Or.inl ⟨h1, h3, h⟩
      · exact Or.inr ⟨h2, h4, h⟩
  have hinter : volume (stdTriangle ∩ stdTriangleR) = 0 := by
    apply measure_mono_null _
      (volume_setOf_cross_eq (1 - I) (by norm_num [Complex.ext_iff]) 1)
    rintro z ⟨hz1, hz2⟩
    simp only [stdTriangle, stdTriangleR, Set.mem_ofPred_eq] at hz1 hz2
    obtain ⟨-, -, h3⟩ := hz1
    obtain ⟨-, -, h6⟩ := hz2
    change cross (1 - I) z = 1
    simp only [cross_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im]
    linarith
  have hkey := measure_union_add_inter (μ := volume) stdTriangle measurableSet_stdTriangleR
  rw [hunion, hinter, volume_unitSquare, add_zero, volume_stdTriangleR] at hkey
  have hfin : volume stdTriangle ≠ ⊤ := by
    intro htop
    rw [htop] at hkey
    simp at hkey
  have h2 := congrArg ENNReal.toReal hkey
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at h2
  rw [← ENNReal.ofReal_toReal hfin, show (volume stdTriangle).toReal = 1 / 2 by linarith]


private noncomputable def spanMap (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun z := z.re • u + z.im • v
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  map_smul' t z := by
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_smul]

@[simp] private theorem spanMap_apply (u v z : Plane) : spanMap u v z = z.re • u + z.im • v := rfl

private theorem spanMap_one (u v : Plane) : spanMap u v 1 = u := by simp

private theorem spanMap_I (u v : Plane) : spanMap u v I = v := by simp

private theorem det_spanMap (u v : Plane) : LinearMap.det (spanMap u v) = cross u v := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    spanMap_apply, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul,
    add_zero, zero_add]
  ring

private noncomputable def addConst (a : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun z := a + z
  linear := LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.id_coe, id_eq]
    ring

@[simp] private theorem addConst_apply (a z : Plane) : addConst a z = a + z := rfl


theorem volume_triangle (a b c : Plane) :
    volume (convexHull ℝ ({a, b, c} : Set Plane))
      = ENNReal.ofReal (|cross (b - a) (c - a)| / 2) := by
  have himg : (fun z : Plane => a + z) '' convexHull ℝ ({0, b - a, c - a} : Set Plane)
      = convexHull ℝ ({a, b, c} : Set Plane) := by
    have h := (addConst a).image_convexHull ({0, b - a, c - a} : Set Plane)
    rw [show ⇑(addConst a) = fun z : Plane => a + z from rfl] at h
    rw [h]
    congr 1
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rw [show a + 0 = a from add_zero a, show a + (b - a) = b by ring,
      show a + (c - a) = c by ring]
  have h2 : convexHull ℝ ({0, b - a, c - a} : Set Plane)
      = ⇑(spanMap (b - a) (c - a)) '' stdTriangle := by
    rw [← stdTriangle_eq_hull, LinearMap.image_convexHull]
    congr 1
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rw [map_zero, spanMap_one, spanMap_I]
  rw [← himg, volume_image_add, h2, Measure.addHaar_image_linearMap, det_spanMap,
    volume_stdTriangle, ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

theorem triangle_area_le_volume {K : Set Plane} (hK : Convex ℝ K) {a b c : Plane}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    ENNReal.ofReal (|cross (b - a) (c - a)| / 2) ≤ volume K := by
  rw [← volume_triangle]
  refine measure_mono (convexHull_min ?_ hK)
  rintro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

noncomputable def shoelace (l : List Plane) : ℝ :=
  (∑ i ∈ Finset.range l.length, cross (l.getD i 0) (l.getD ((i + 1) % l.length) 0)) / 2

theorem cyclic_fan (w : ℕ → Plane) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 3), cross (w i) (w ((i + 1) % (m + 3)))
      = ∑ j ∈ Finset.range (m + 1), cross (w (j + 1) - w 0) (w (j + 2) - w 0) := by
  have h0 : ∑ i ∈ Finset.range (m + 3), cross (w i) (w ((i + 1) % (m + 3)))
      = (∑ i ∈ Finset.range (m + 2), cross (w i) (w ((i + 1) % (m + 3))))
        + cross (w (m + 2)) (w 0) := by
    have h := Finset.sum_range_succ (fun i => cross (w i) (w ((i + 1) % (m + 3)))) (m + 2)
    rwa [show (m + 2 + 1) % (m + 3) = 0 from by
      rw [show m + 2 + 1 = m + 3 from rfl, Nat.mod_self]] at h
  have h1 : ∑ i ∈ Finset.range (m + 2), cross (w i) (w ((i + 1) % (m + 3)))
      = ∑ i ∈ Finset.range (m + 2), cross (w i) (w (i + 1)) :=
    Finset.sum_congr rfl fun i hi => by
      rw [Nat.mod_eq_of_lt (show i + 1 < m + 3 by
        have := Finset.mem_range.mp hi; omega)]
  have h2 : ∑ i ∈ Finset.range (m + 2), cross (w i) (w (i + 1))
      = (∑ i ∈ Finset.range (m + 1), cross (w (i + 1)) (w (i + 2))) + cross (w 0) (w 1) :=
    Finset.sum_range_succ' (fun i => cross (w i) (w (i + 1))) (m + 1)
  have tel : ∑ j ∈ Finset.range (m + 1), (cross (w 0) (w (j + 1)) - cross (w 0) (w (j + 2)))
      = cross (w 0) (w 1) - cross (w 0) (w (m + 2)) :=
    Finset.sum_range_sub' (fun i => cross (w 0) (w (i + 1))) (m + 1)
  have expand : ∀ j : ℕ, cross (w (j + 1) - w 0) (w (j + 2) - w 0)
      = cross (w (j + 1)) (w (j + 2))
        + (cross (w 0) (w (j + 1)) - cross (w 0) (w (j + 2))) := by
    intro j
    simp only [cross_apply, Complex.sub_re, Complex.sub_im]
    ring
  calc ∑ i ∈ Finset.range (m + 3), cross (w i) (w ((i + 1) % (m + 3)))
      = (∑ i ∈ Finset.range (m + 1), cross (w (i + 1)) (w (i + 2)))
        + cross (w 0) (w 1) + cross (w (m + 2)) (w 0) := by
        rw [h0, h1, h2]
    _ = ∑ j ∈ Finset.range (m + 1), cross (w (j + 1) - w 0) (w (j + 2) - w 0) := by
        rw [Finset.sum_congr rfl fun j _ => expand j, Finset.sum_add_distrib, tel]
        simp only [cross_apply]
        ring

theorem shoelace_eq_fan (l : List Plane) (h3 : 3 ≤ l.length) :
    shoelace l = ∑ j ∈ Finset.range (l.length - 2),
      cross (l.getD (j + 1) 0 - l.getD 0 0)
        (l.getD (j + 2) 0 - l.getD 0 0) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 3 := ⟨l.length - 3, by omega⟩
  unfold shoelace
  rw [hm, cyclic_fan, show m + 3 - 2 = m + 1 by omega, Finset.sum_div]

theorem shoelace_triangle (a b c : Plane) :
    shoelace [a, b, c] = cross (b - a) (c - a) / 2 := by
  rw [shoelace_eq_fan _ (by norm_num)]
  norm_num [Finset.sum_range_succ, List.getD]

theorem shoelace_quad (a b c d : Plane) :
    shoelace [a, b, c, d] = cross (c - a) (d - b) / 2 := by
  rw [shoelace_eq_fan _ (by norm_num)]
  norm_num [Finset.sum_range_succ, List.getD, cross]
  ring

end MoserWorm
end GeomArea

section GeomEscape
noncomputable section


open Set Finset


namespace MoserWorm.UpperBound

def support (C : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun x => inner ℝ u x) '' C)

theorem support_attained {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (u : Plane) : ∃ x ∈ C, inner ℝ u x = support C u := by
  have hi : IsCompact ((fun x => inner ℝ u x) '' C) := hC.image (by fun_prop)
  exact hi.isClosed.csSup_mem (hne.image _) hi.bddAbove

theorem le_support {C : Set Plane} (hC : IsCompact C) {x : Plane} (hx : x ∈ C)
    (u : Plane) : inner ℝ u x ≤ support C u :=
  le_csSup ((hC.image (show Continuous (fun y : Plane => inner ℝ u y) by
    fun_prop)).bddAbove) (mem_image_of_mem _ hx)

theorem support_le_iff {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (u : Plane) (b : ℝ) :
    support C u ≤ b ↔ ∀ x ∈ C, inner ℝ u x ≤ b :=
  ⟨fun h x hx => (le_support hC hx u).trans h,
    fun h => csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)⟩

theorem support_translate {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (u t : Plane) :
    support ((fun x => x + t) '' C) u = support C u + inner ℝ u t := by
  have hi : IsCompact ((fun x => inner ℝ u x) '' C) := hC.image (by fun_prop)
  simpa only [support, image_image, inner_add_right, OrderIso.addRight_apply] using
    ((OrderIso.addRight (inner ℝ u t)).map_csSup' (hne.image _) hi.bddAbove).symm

theorem support_isometry (C : Set Plane) (M : Plane ≃ₗᵢ[ℝ] Plane) (u : Plane) :
    support (M.symm '' C) u = support C (M u) := by
  unfold support
  congr 1
  rw [image_image]
  congr 1
  funext x
  rw [← LinearIsometryEquiv.inner_map_map M u (M.symm x),
    LinearIsometryEquiv.apply_symm_apply]

theorem support_expansion_le {ι : Type*} [Fintype ι] {C : Set Plane}
    (hC : IsCompact C) (hne : C.Nonempty)
    (u : ι → Plane) (κ : ι → ℝ) (hκ : ∀ i, 0 ≤ κ i) :
    support C (∑ i, κ i • u i) ≤ ∑ i, κ i * support C (u i) := by
  apply (support_le_iff hC hne _ _).mpr
  intro x hx
  rw [sum_inner]
  apply sum_le_sum
  intro i _
  rw [real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (le_support hC hx (u i)) (hκ i)

theorem support_contact_expansion_le {ι : Type*} [Fintype ι] {C : Set Plane}
    (hC : IsCompact C) (hne : C.Nonempty)
    (u P : ι → Plane) (κ : ι → ℝ) (hκ : ∀ i, 0 ≤ κ i)
    (hcontact : ∀ i, support C (u i) = inner ℝ (u i) (P i))
    {w : Plane} (hexpand : w = ∑ i, κ i • u i) :
    support C w ≤ ∑ i, κ i * inner ℝ (u i) (P i) := by
  rw [hexpand]
  simpa only [hcontact] using support_expansion_le hC hne u κ hκ

theorem support_row {C : Set Plane} (hC : IsCompact C)
    {u p q : Plane} (hq : q ∈ C) (hp : support C u = inner ℝ u p) :
    0 ≤ inner ℝ u (p - q) := by
  rw [inner_sub_right]
  have h := le_support hC hq u
  rw [hp] at h
  linarith

theorem inner_plane (u v : Plane) :
    inner ℝ u v = u.re * v.re + u.im * v.im := by
  change (v * starRingEnd ℂ u).re = _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

def fourWalls (n₀ n₁ n₂ n₃ : Plane) (Dₐ Dᵦ : ℝ) : Set Plane :=
  {x | inner ℝ n₀ x ≤ 0 ∧ inner ℝ n₁ x ≤ 0 ∧
    inner ℝ n₂ x ≤ Dₐ ∧ inner ℝ n₃ x ≤ Dᵦ}

def cornerTranslation (u v : Plane) (s t : ℝ) : Plane :=
  ⟨(t * u.im - s * v.im) / (u.re * v.im - u.im * v.re),
    (s * v.re - t * u.re) / (u.re * v.im - u.im * v.re)⟩

theorem cornerTranslation_inner (u v : Plane) (s t : ℝ)
    (hdet : u.re * v.im - u.im * v.re ≠ 0) :
    inner ℝ u (cornerTranslation u v s t) = -s ∧
      inner ℝ v (cornerTranslation u v s t) = -t := by
  simp only [inner_plane, cornerTranslation]
  constructor <;>
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet] <;> ring

private theorem translated_support_le {C : Set Plane}
    (hC : IsCompact C) (hne : C.Nonempty) {u t : Plane} {b : ℝ}
    (h : ∀ x ∈ C, inner ℝ u (x + t) ≤ b) :
    support C u + inner ℝ u t ≤ b := by
  obtain ⟨x, hx, he⟩ := support_attained hC hne u
  simpa only [inner_add_right, he] using h x hx

theorem translation_criterion {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (n₀ n₁ n₂ n₃ : Plane) (a₀ a₁ b₀ b₁ Dₐ Dᵦ : ℝ)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (hdet : n₀.re * n₁.im - n₀.im * n₁.re ≠ 0)
    (ha : a₀ • n₀ + a₁ • n₁ + n₂ = 0)
    (hb : b₀ • n₀ + b₁ • n₁ + n₃ = 0) :
    (∃ t : Plane, (fun x => x + t) '' C ⊆ fourWalls n₀ n₁ n₂ n₃ Dₐ Dᵦ) ↔
      a₀ * support C n₀ + a₁ * support C n₁ + support C n₂ ≤ Dₐ ∧
      b₀ * support C n₀ + b₁ * support C n₁ + support C n₃ ≤ Dᵦ := by
  have hbal (t : Plane) :
      a₀ * inner ℝ n₀ t + a₁ * inner ℝ n₁ t + inner ℝ n₂ t = 0 ∧
      b₀ * inner ℝ n₀ t + b₁ * inner ℝ n₁ t + inner ℝ n₃ t = 0 := by
    constructor
    · simpa only [inner_add_left, real_inner_smul_left, inner_zero_left] using
        congrArg (fun z => inner ℝ z t) ha
    · simpa only [inner_add_left, real_inner_smul_left, inner_zero_left] using
        congrArg (fun z => inner ℝ z t) hb
  constructor
  · rintro ⟨t, ht⟩
    have h₀ := translated_support_le hC hne (fun x hx => (ht ⟨x, hx, rfl⟩).1)
    have h₁ := translated_support_le hC hne (fun x hx => (ht ⟨x, hx, rfl⟩).2.1)
    have h₂ := translated_support_le hC hne (fun x hx => (ht ⟨x, hx, rfl⟩).2.2.1)
    have h₃ := translated_support_le hC hne (fun x hx => (ht ⟨x, hx, rfl⟩).2.2.2)
    obtain ⟨ha', hb'⟩ := hbal t
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h₀ ha₀.le,
        mul_le_mul_of_nonneg_left h₁ ha₁.le]
    · nlinarith [mul_le_mul_of_nonneg_left h₀ hb₀.le,
        mul_le_mul_of_nonneg_left h₁ hb₁.le]
  · rintro ⟨hA, hB⟩
    let t := cornerTranslation n₀ n₁ (support C n₀) (support C n₁)
    obtain ⟨ht₀, ht₁⟩ := cornerTranslation_inner n₀ n₁
      (support C n₀) (support C n₁) hdet
    obtain ⟨ha', hb'⟩ := hbal t
    change inner ℝ n₀ t = _ at ht₀
    change inner ℝ n₁ t = _ at ht₁
    rw [ht₀, ht₁] at ha' hb'
    refine ⟨t, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h₀ := le_support hC hx n₀
    have h₁ := le_support hC hx n₁
    have h₂ := le_support hC hx n₂
    have h₃ := le_support hC hx n₃
    change inner ℝ n₀ (x + t) ≤ 0 ∧ inner ℝ n₁ (x + t) ≤ 0 ∧
      inner ℝ n₂ (x + t) ≤ Dₐ ∧ inner ℝ n₃ (x + t) ≤ Dᵦ
    simp only [inner_add_right, ht₀, ht₁]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem escape_of_uncovered {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (n₀ n₁ n₂ n₃ : Plane) (a₀ a₁ b₀ b₁ Dₐ Dᵦ : ℝ)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (hdet : n₀.re * n₁.im - n₀.im * n₁.re ≠ 0)
    (ha : a₀ • n₀ + a₁ • n₁ + n₂ = 0)
    (hb : b₀ • n₀ + b₁ • n₁ + n₃ = 0)
    (hmiss : ¬ ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' C ⊆ fourWalls n₀ n₁ n₂ n₃ Dₐ Dᵦ)
    (M : Plane ≃ₗᵢ[ℝ] Plane) (hM : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z, M.symm z = w * z) :
    Dₐ < a₀ * support C (M n₀) + a₁ * support C (M n₁) + support C (M n₂) ∨
      Dᵦ < b₀ * support C (M n₀) + b₁ * support C (M n₁) + support C (M n₃) := by
  by_contra! h
  have hs :
      a₀ * support (M.symm '' C) n₀ + a₁ * support (M.symm '' C) n₁ +
          support (M.symm '' C) n₂ ≤ Dₐ ∧
      b₀ * support (M.symm '' C) n₀ + b₁ * support (M.symm '' C) n₁ +
          support (M.symm '' C) n₃ ≤ Dᵦ := by
    simpa only [support_isometry] using h
  obtain ⟨t, ht⟩ := (translation_criterion (hC.image M.symm.continuous)
    (hne.image _) n₀ n₁ n₂ n₃ a₀ a₁ b₀ b₁ Dₐ Dᵦ
    ha₀ ha₁ hb₀ hb₁ hdet ha hb).mpr hs
  apply hmiss
  obtain ⟨w, hw, hMw⟩ := hM
  refine ⟨M.symm.toIsometryEquiv.trans (IsometryEquiv.addRight t), ⟨w, t, hw, fun z => ?_⟩, ?_⟩
  · change M.symm z + t = w * z + t
    rw [hMw]
  rintro _ ⟨x, hx, rfl⟩
  exact ht ⟨M.symm x, mem_image_of_mem _ hx, rfl⟩

theorem strict_weighted_rows {κ : Type*} [Fintype κ]
    (μ lhs rhs : κ → ℝ) (hμ : ∀ k, 0 ≤ μ k)
    (hrow : ∀ k, rhs k ≤ lhs k)
    (hstrict : ∀ k, 0 < rhs k → rhs k < lhs k)
    (hB : 0 < ∑ k, μ k * rhs k) :
    (∑ k, μ k * rhs k) < ∑ k, μ k * lhs k := by
  classical
  obtain ⟨k, _, hk⟩ := exists_lt_of_sum_lt
    (show (∑ _ : κ, (0 : ℝ)) < ∑ k, μ k * rhs k by simpa using hB)
  have hrk : 0 < rhs k := pos_of_mul_pos_right hk (hμ k)
  have hmk : 0 < μ k := pos_of_mul_pos_left hk hrk.le
  exact sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hrow k) (hμ k))
    ⟨k, mem_univ k, mul_lt_mul_of_pos_left (hstrict k hrk) hmk⟩

theorem weighted_rows_identity {κ ι : Type*} [Fintype κ] [Fintype ι]
    (μ : κ → ℝ) (c : κ → ι → Plane) (P : ι → Plane) :
    (∑ l, inner ℝ (∑ k, μ k • c k l) (P l)) =
      ∑ k, μ k * ∑ l, inner ℝ (c k l) (P l) := by
  simp only [sum_inner, real_inner_smul_left, mul_sum]
  exact sum_comm

theorem weighted_rows_gt_one {κ ι : Type*} [Fintype κ] [Fintype ι]
    (μ rhs : κ → ℝ) (c : κ → ι → Plane) (P : ι → Plane)
    (hμ : ∀ k, 0 ≤ μ k)
    (hrow : ∀ k, rhs k ≤ ∑ l, inner ℝ (c k l) (P l))
    (hstrict : ∀ k, 0 < rhs k → rhs k < ∑ l, inner ℝ (c k l) (P l))
    (hB : 1 ≤ ∑ k, μ k * rhs k) :
    1 < ∑ l, inner ℝ (∑ k, μ k • c k l) (P l) := by
  rw [weighted_rows_identity]
  exact hB.trans_lt (strict_weighted_rows μ _ rhs hμ hrow hstrict
    (lt_of_lt_of_le zero_lt_one hB))

end MoserWorm.UpperBound
end
end GeomEscape

section GeomLength
noncomputable section


namespace MoserWorm.UpperBound

open Finset

def prefixForce {ι : Type*} [Fintype ι] (f : ι → Plane) (rank : ι → ℕ)
    (j : ℕ) : Plane :=
  ∑ l with rank l ≤ j, f l

private theorem tail_telescope (v : ℕ → Plane) {r m : ℕ} (h : r ≤ m) :
    (∑ j ∈ range m, if r ≤ j then v (j + 1) - v j else 0) = v m - v r := by
  rw [← sum_filter]
  have he : (range m).filter (fun j => r ≤ j) = Ico r m := by
    ext j
    simp [and_comm]
  rw [he]
  exact sum_Ico_sub v h

theorem completed_prefix_telescope {ι : Type*} [Fintype ι]
    (f : ι → Plane) (rank : ι → ℕ) (v : ℕ → Plane) (m : ℕ)
    (hrank : ∀ l, rank l ≤ m) (hbalance : ∑ l, f l = 0) :
    (∑ l, inner ℝ (f l) (v (rank l))) =
      ∑ j ∈ range m, inner ℝ (-prefixForce f rank j) (v (j + 1) - v j) := by
  classical
  have hswap :
      (∑ j ∈ range m, inner ℝ (prefixForce f rank j) (v (j + 1) - v j)) =
        ∑ l, inner ℝ (f l) (v m - v (rank l)) := by
    simp only [prefixForce, sum_inner, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    calc
      (∑ j ∈ range m, inner ℝ (if rank l ≤ j then f l else 0)
          (v (j + 1) - v j)) =
          inner ℝ (f l) (∑ j ∈ range m,
            if rank l ≤ j then v (j + 1) - v j else 0) := by
        rw [inner_sum]
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = inner ℝ (f l) (v m - v (rank l)) := by rw [tail_telescope v (hrank l)]
  calc
    (∑ l, inner ℝ (f l) (v (rank l))) =
        -(∑ l, inner ℝ (f l) (v m - v (rank l))) := by
      simp only [inner_sub_right, sum_sub_distrib, ← sum_inner, hbalance,
        inner_zero_left, zero_sub, neg_neg]
    _ = ∑ j ∈ range m,
        inner ℝ (-prefixForce f rank j) (v (j + 1) - v j) := by
      rw [← hswap, ← sum_neg_distrib]
      simp only [inner_neg_left]

theorem completed_prefix_length_bound {ι : Type*} [Fintype ι]
    (f : ι → Plane) (rank : ι → ℕ) (v : ℕ → Plane) (m : ℕ)
    (hrank : ∀ l, rank l ≤ m) (hbalance : ∑ l, f l = 0)
    (hprefix : ∀ j < m, ‖prefixForce f rank j‖ ≤ 1) :
    (∑ l, inner ℝ (f l) (v (rank l))) ≤
      ∑ j ∈ range m, dist (v j) (v (j + 1)) := by
  rw [completed_prefix_telescope f rank v m hrank hbalance]
  apply sum_le_sum
  intro j hj
  calc
    inner ℝ (-prefixForce f rank j) (v (j + 1) - v j) ≤
        ‖-prefixForce f rank j‖ * ‖v (j + 1) - v j‖ := real_inner_le_norm _ _
    _ ≤ 1 * ‖v (j + 1) - v j‖ := by
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right (hprefix j (mem_range.mp hj)) (norm_nonneg _)
    _ = dist (v j) (v (j + 1)) := by rw [one_mul, dist_eq_norm, norm_sub_rev]

theorem norm_sum_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Plane) (S : Finset ι) (hbalance : ∑ l, f l = 0) :
    ‖∑ l ∈ Sᶜ, f l‖ = ‖∑ l ∈ S, f l‖ := by
  have h : (∑ l ∈ S, f l) + ∑ l ∈ Sᶜ, f l = 0 := by
    rw [sum_add_sum_compl, hbalance]
  have he : (∑ l ∈ Sᶜ, f l) = -(∑ l ∈ S, f l) := eq_neg_of_add_eq_zero_right h
  rw [he, norm_neg]

end MoserWorm.UpperBound
end
end GeomLength
