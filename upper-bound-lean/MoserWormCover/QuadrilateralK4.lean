module

public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic
public import MoserWormCover.PlanarGeometry


@[expose] public section

section SpecPart

namespace MoserWorm.UpperBound.Certificate

abbrev Q2 := ℚ × ℚ

@[inline] def qdot (u v : Q2) : ℚ := u.1 * v.1 + u.2 * v.2
@[inline] def qcross (u v : Q2) : ℚ := u.1 * v.2 - u.2 * v.1
@[inline] def qadd (u v : Q2) : Q2 := (u.1 + v.1, u.2 + v.2)
@[inline] def qsub (u v : Q2) : Q2 := (u.1 - v.1, u.2 - v.2)
@[inline] def qsmul (c : ℚ) (u : Q2) : Q2 := (c * u.1, c * u.2)
@[inline] def qnorm2 (u : Q2) : ℚ := u.1 * u.1 + u.2 * u.2

def unitFromHalftan (t : ℚ) : Q2 :=
  ((1 - t * t) / (1 + t * t), 2 * t / (1 + t * t))


def tLit : Fin 4 → ℚ := ![-19818/1307, -1, 3/7, 596/1123]
def hLit : Fin 4 → ℚ := ![0, 0, 493733/1000000, 493287/1000000]
def nLit (i : Fin 4) : Q2 := unitFromHalftan (tLit i)

def rayA : Fin 4 → ℚ := ![1577845492/2268060275, 1435171467/2268060275, 1, 0]
def rayB : Fin 4 → ℚ := ![357347685798549/632063428481875, 476528781050924/632063428481875, 0, 1]

def ray (r : Fin 2) : Fin 4 → ℚ := if r = 0 then rayA else rayB

def raySupp (r : Fin 2) : List (Fin 4) :=
  if r = 0 then [0, 1, 2] else [0, 1, 3]

def Dray (r : Fin 2) : ℚ := if r = 0 then hLit 2 else hLit 3


inductive PSpec
  | flush (s : Fin 4) (flip : Bool) (mir : Bool)
  | rot (t : ℚ) (mir : Bool)
  | vrot (t : ℚ) (mir : Bool)
deriving Repr, DecidableEq, Inhabited

def PSpec.isReal : PSpec → Bool
  | .vrot _ _ => false
  | _ => true

abbrev QMat := Q2 × Q2

@[inline] def mApply (M : QMat) (v : Q2) : Q2 :=
  (M.1.1 * v.1 + M.1.2 * v.2, M.2.1 * v.1 + M.2.2 * v.2)

@[inline] def mMirror (M : QMat) : QMat := ((-M.1.1, -M.1.2), M.2)

def specMap : PSpec → QMat
  | .flush s flip mir =>
      let n := nLit s
      let R : QMat := if flip then ((n.2, -n.1), (n.1, n.2))
                      else ((-n.2, n.1), (-n.1, -n.2))
      if mir then mMirror R else R
  | .rot t mir | .vrot t mir =>
      let c := (unitFromHalftan t).1
      let s := (unitFromHalftan t).2
      let R : QMat := ((c, -s), (s, c))
      if mir then mMirror R else R

def isOrtho (M : QMat) : Bool :=
  M.1.1 * M.1.1 + M.2.1 * M.2.1 == 1 &&
  M.1.2 * M.1.2 + M.2.2 * M.2.2 == 1 &&
  M.1.1 * M.1.2 + M.2.1 * M.2.2 == 0

def isDetOne (M : QMat) : Bool :=
  M.1.1 * M.2.2 - M.1.2 * M.2.1 == 1

def specDirs (p : PSpec) : Fin 4 → Q2 := fun i => mApply (specMap p) (nLit i)


def insertSorted (lt : Q2 → Q2 → Bool) (u : Q2) : List Q2 → List Q2
  | [] => [u]
  | v :: rest => if lt u v then u :: v :: rest else v :: insertSorted lt u rest

structure LabelTables where
  kR : ℕ
  kL : ℕ
  right : Array Q2
  left : Array Q2
deriving Repr

def LabelTables.nLab (T : LabelTables) : ℕ := 3 + T.kR + T.kL

def LabelTables.normalOf (T : LabelTables) (l : ℕ) : Q2 :=
  if l == 0 then (0, -1)
  else if l == 1 then (0, -1)
  else if l == 2 then (0, 1)
  else if l < 3 + T.kR then T.right.getD (l - 3) (0, 0)
  else T.left.getD (l - 3 - T.kR) (0, 0)

def LabelTables.labOf (T : LabelTables) (u : Q2) : Option ℕ :=
  if u == ((0 : ℚ), (-1 : ℚ)) then some 1
  else if u == ((0 : ℚ), (1 : ℚ)) then some 2
  else if u.1 > 0 then
    (T.right.findIdx? (· == u)).map (3 + ·)
  else
    (T.left.findIdx? (· == u)).map (3 + T.kR + ·)

def buildLabels (specs : List PSpec) : Option LabelTables := Id.run do
  let mut dirs : List Q2 := []
  for p in specs do
    if p.isReal then
      for i in [0, 1, 2, 3] do
        let u := specDirs p ⟨i % 4, by omega⟩
        if !dirs.contains u then dirs := u :: dirs
  for u in dirs do
    if u.1 == 0 && !(u == ((0 : ℚ), (-1 : ℚ)) || u == ((0 : ℚ), (1 : ℚ))) then
      return none
  let rightL := dirs.filter (fun u => u.1 > 0)
  let leftL := dirs.filter (fun u => u.1 < 0)
  let right := (rightL.foldl (fun acc u => insertSorted (fun a b => a.2 < b.2) u acc) []).toArray
  let left := (leftL.foldl (fun acc u => insertSorted (fun a b => a.2 > b.2) u acc) []).toArray
  return some { kR := right.size, kL := left.size, right, left }


def sector (u : Q2) : ℕ :=
  if u.2 == 0 then (if u.1 > 0 then 0 else 2)
  else if u.2 > 0 then 1 else 3

def angLt (u v : Q2) : Bool :=
  let su := sector u
  let sv := sector v
  if su ≠ sv then su < sv
  else qcross u v > 0

def namedByAngle (T : LabelTables) : Array Q2 := Id.run do
  let mut all : List Q2 := [((0 : ℚ), (-1 : ℚ)), ((0 : ℚ), (1 : ℚ))]
  for u in T.right do all := u :: all
  for u in T.left do all := u :: all
  return (all.foldl (fun acc u => insertSorted angLt u acc) []).toArray

def decompose (T : LabelTables) (named : Array Q2) (u : Q2) :
    Option (List (Q2 × ℚ)) :=
  if (T.labOf u).isSome then some [(u, 1)]
  else
    let n := named.size
    if _h : n = 0 then none else
    let i2 := (named.findIdx? (fun w => angLt u w)).getD 0
    let i1 := (i2 + n - 1) % n
    let w1 := named.getD i1 (0, 0)
    let w2 := named.getD i2 (0, 0)
    let det := qcross w1 w2
    if det == 0 then none
    else
      let α := qcross u w2 / det
      let β := qcross w1 u / det
      if α ≥ 0 && β ≥ 0 &&
         α * w1.1 + β * w2.1 == u.1 && α * w1.2 + β * w2.2 == u.2 then
        some [(w1, α), (w2, β)]
      else none


structure RowData where
  coeffs : List (ℕ × Q2)
  const : ℚ
deriving Repr

def rowS (T : LabelTables) (d P : ℕ) : RowData :=
  let nd := T.normalOf d
  { coeffs := [(d, nd), (P, (-nd.1, -nd.2))], const := 0 }

def rowN : RowData :=
  { coeffs := [(1, ((1 : ℚ), (0 : ℚ))), (0, ((-1 : ℚ), (0 : ℚ)))], const := 0 }

def rowEPieces (T : LabelTables) (named : Array Q2) (p : PSpec) (r : Fin 2)
    (i : Fin 4) : Option (List (ℕ × Q2)) :=
  let u := specDirs p i
  match p with
  | .vrot _ _ =>
      (decompose T named u).bind fun parts =>
        parts.mapM (fun wc =>
          (T.labOf wc.1).map (fun l => (l, qsmul (ray r i * wc.2) wc.1)))
  | _ => (T.labOf u).map (fun l => [(l, qsmul (ray r i) u)])

def rowE (T : LabelTables) (named : Array Q2) (p : PSpec) (r : Fin 2) :
    Option RowData :=
  ((raySupp r).mapM (rowEPieces T named p r)).bind fun pieces =>
    let coeffs := pieces.flatten
    let s := coeffs.foldl (fun acc lv => qadd acc lv.2) ((0 : ℚ), (0 : ℚ))
    if s = ((0 : ℚ), (0 : ℚ)) then some ⟨coeffs, -(Dray r)⟩ else none

def labelsOK (T : LabelTables) : Bool :=
  (List.range T.kR).all (fun i =>
    let u := T.right.getD i (0, 0)
    decide (0 < u.1) && decide (qnorm2 u = 1)) &&
  (List.range (T.kR - 1)).all (fun i =>
    decide ((T.right.getD i (0, 0)).2 < (T.right.getD (i + 1) (0, 0)).2)) &&
  T.right.size == T.kR &&
  (List.range T.kL).all (fun j =>
    let u := T.left.getD j (0, 0)
    decide (u.1 < 0) && decide (qnorm2 u = 1)) &&
  (List.range (T.kL - 1)).all (fun j =>
    decide ((T.left.getD (j + 1) (0, 0)).2 < (T.left.getD j (0, 0)).2)) &&
  T.left.size == T.kL


end MoserWorm.UpperBound.Certificate
end SpecPart

section ShapePart
noncomputable section


open Set MeasureTheory
open scoped ENNReal


namespace MoserWorm.UpperBound

open Certificate

attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.cons_val_two
  Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

def qPlane (u : Q2) : Plane := ⟨u.1, u.2⟩

def nK (i : Fin 4) : Plane := qPlane (nLit i)

def Kquad : Set Plane := {x | ∀ i : Fin 4, inner ℝ (nK i) x ≤ (hLit i : ℝ)}

def vK : Fin 4 → Q2 :=
  ![(0, 0),
    (14318257/20000000, 0),
    (2422886415997/7748147000000, 2975344366659/7748147000000),
    (-2065233428530950789/23826439052546200000, 498861875912861877/762446049681478400)]

def vtx (i : Fin 4) : Plane := qPlane (vK i)

def areaK : ℚ := areaExact

theorem qPlane_inner (u v : Q2) :
    inner ℝ (qPlane u) (qPlane v) = (qdot u v : ℝ) := by
  rw [inner_plane]
  simp [qPlane, qdot]

theorem qPlane_norm_sq (u : Q2) : ‖qPlane u‖ ^ 2 = (qnorm2 u : ℝ) := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, qPlane, qnorm2]

theorem qPlane_norm_le_one {u : Q2} (h : qnorm2 u ≤ 1) : ‖qPlane u‖ ≤ 1 := by
  have h' : ‖qPlane u‖ ^ 2 ≤ 1 := by
    rw [qPlane_norm_sq]
    exact_mod_cast h
  nlinarith [norm_nonneg (qPlane u)]

def matrixLinear (M : QMat) : Plane →ₗ[ℝ] Plane where
  toFun x := ⟨(M.1.1 : ℝ) * x.re + (M.1.2 : ℝ) * x.im,
    (M.2.1 : ℝ) * x.re + (M.2.2 : ℝ) * x.im⟩
  map_add' x y := by
    apply Complex.ext <;> simp <;> ring
  map_smul' r x := by
    apply Complex.ext <;> simp <;> ring

theorem matrixLinear_inner {M : QMat} (hM : isOrtho M = true) (x y : Plane) :
    inner ℝ (matrixLinear M x) (matrixLinear M y) = inner ℝ x y := by
  simp only [isOrtho, Bool.and_eq_true, beq_iff_eq] at hM
  have h₀ : (M.1.1 : ℝ) * M.1.1 + (M.2.1 : ℝ) * M.2.1 = 1 := by
    exact_mod_cast hM.1.1
  have h₁ : (M.1.2 : ℝ) * M.1.2 + (M.2.2 : ℝ) * M.2.2 = 1 := by
    exact_mod_cast hM.1.2
  have h₂ : (M.1.1 : ℝ) * M.1.2 + (M.2.1 : ℝ) * M.2.2 = 0 := by
    exact_mod_cast hM.2
  simp only [inner_plane, matrixLinear]
  change ((M.1.1 : ℝ) * x.re + M.1.2 * x.im) *
      (M.1.1 * y.re + M.1.2 * y.im) +
      (M.2.1 * x.re + M.2.2 * x.im) * (M.2.1 * y.re + M.2.2 * y.im) =
    x.re * y.re + x.im * y.im
  linear_combination (x.re * y.re) * h₀ + (x.im * y.im) * h₁ +
    (x.re * y.im + x.im * y.re) * h₂

theorem matrixLinear_rot {M : QMat} (hM : isOrtho M = true) (hD : isDetOne M = true) (x : Plane) :
    matrixLinear M x = (⟨(M.1.1 : ℝ), (M.2.1 : ℝ)⟩ : ℂ) * x ∧
      ‖(⟨(M.1.1 : ℝ), (M.2.1 : ℝ)⟩ : ℂ)‖ = 1 := by
  simp only [isOrtho, isDetOne, Bool.and_eq_true, beq_iff_eq] at hM hD
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hM
  have hsq : (M.1.1 - M.2.2) ^ 2 + (M.1.2 + M.2.1) ^ 2 = 0 := by
    linear_combination h₀ + h₁ - 2 * hD
  have hs1 : (M.1.1 - M.2.2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (M.1.1 - M.2.2), sq_nonneg (M.1.2 + M.2.1)]
  have hs2 : (M.1.2 + M.2.1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (M.1.1 - M.2.2), sq_nonneg (M.1.2 + M.2.1)]
  have hA : M.2.2 = M.1.1 := by
    have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hs1
    linarith
  have hB : M.1.2 = -M.2.1 := by
    have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hs2
    linarith
  have h₀' : (M.1.1 : ℝ) * M.1.1 + (M.2.1 : ℝ) * M.2.1 = 1 := by exact_mod_cast h₀
  constructor
  · apply Complex.ext <;> simp [matrixLinear, Complex.mul_re, Complex.mul_im, hA, hB] <;> ring
  · rw [Complex.norm_def, Complex.normSq_mk]
    rw [h₀', Real.sqrt_one]

def matrixIsometry (M : QMat) (hM : isOrtho M = true) : Plane ≃ₗᵢ[ℝ] Plane :=
  ((matrixLinear M).isometryOfInner (matrixLinear_inner hM)).toLinearIsometryEquiv rfl

theorem matrixIsometry_qPlane (M : QMat) (hM : isOrtho M = true) (u : Q2) :
    matrixIsometry M hM (qPlane u) = qPlane (mApply M u) := by
  change matrixLinear M (qPlane u) = qPlane (mApply M u)
  apply Complex.ext <;> simp [matrixLinear, qPlane, mApply]

theorem nK_unit (i : Fin 4) : ‖nK i‖ = 1 := by
  fin_cases i <;>
    norm_num [nK, qPlane, nLit, unitFromHalftan, tLit, Complex.norm_def,
      Complex.normSq_apply]

theorem ray_leading_pos (r : Fin 2) :
    0 < ray r 0 ∧ 0 < ray r 1 := by
  fin_cases r <;> norm_num [ray, rayA, rayB]

theorem ray_nonneg (r : Fin 2) (i : Fin 4) : 0 ≤ ray r i := by
  fin_cases r <;> fin_cases i <;> norm_num [ray, rayA, rayB]

theorem ray_relation (r : Fin 2) :
    (∑ i : Fin 4, (ray r i : ℝ) • nK i) = 0 := by
  fin_cases r <;> apply Complex.ext <;>
    norm_num [Fin.sum_univ_four, ray, rayA, rayB, nK, qPlane, nLit,
      unitFromHalftan, tLit]

theorem ray_dot_h (r : Fin 2) :
    (∑ i : Fin 4, ray r i * hLit i) = Dray r := by
  fin_cases r <;> norm_num [Fin.sum_univ_four, ray, rayA, rayB, hLit, Dray]

theorem normal_balanceA :
    (rayA 0 : ℝ) • nK 0 + (rayA 1 : ℝ) • nK 1 + nK 2 = 0 := by
  simpa [Fin.sum_univ_four, ray, rayA] using ray_relation 0

theorem normal_balanceB :
    (rayB 0 : ℝ) • nK 0 + (rayB 1 : ℝ) • nK 1 + nK 3 = 0 := by
  simpa [Fin.sum_univ_four, ray, rayB] using ray_relation 1

theorem normal_det_ne : (nK 0).re * (nK 1).im - (nK 0).im * (nK 1).re ≠ 0 := by
  norm_num [nK, qPlane, nLit, unitFromHalftan, tLit]

theorem Kquad_eq_fourWalls :
    Kquad = fourWalls (nK 0) (nK 1) (nK 2) (nK 3) (hLit 2) (hLit 3) := by
  ext x
  simp [Kquad, fourWalls, Fin.forall_fin_succ, hLit]

theorem convex_Kquad : Convex ℝ Kquad := by
  simp only [Kquad, ofPred_forall]
  exact convex_iInter fun i => convex_halfSpace_le
    ⟨fun x y => inner_add_right _ _ _, fun c x => real_inner_smul_right _ _ c⟩ _

theorem isClosed_Kquad : IsClosed Kquad := by
  simp only [Kquad, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

theorem vtx_mem_Kquad (j : Fin 4) : vtx j ∈ Kquad := by
  intro i
  fin_cases i <;> fin_cases j <;>
    norm_num [inner_plane, nK, qPlane, nLit, unitFromHalftan, tLit, hLit, vtx, vK]

theorem vtx_zero : vtx 0 = 0 := by
  apply Complex.ext <;> norm_num [vtx, qPlane, vK]

private theorem mem_triangle_of_cross {u v x : Plane}
    (hd : 0 < cross u v) (ha : 0 ≤ cross x v) (hb : 0 ≤ cross u x)
    (hab : cross x v + cross u x ≤ cross u v) :
    x ∈ convexHull ℝ ({0, u, v} : Set Plane) := by
  let a := cross x v / cross u v
  let b := cross u x / cross u v
  have ha' : 0 ≤ a := div_nonneg ha hd.le
  have hb' : 0 ≤ b := div_nonneg hb hd.le
  have hab' : a + b ≤ 1 := by
    dsimp [a, b]
    rw [← add_div]
    exact (div_le_one hd).mpr hab
  apply mem_convexHull_of_exists_fintype ![1 - a - b, a, b] ![0, u, v]
  · intro i
    fin_cases i
    · change 0 ≤ 1 - a - b
      linarith
    · exact ha'
    · exact hb'
  · simp [Fin.sum_univ_three]
    ring
  · intro i
    fin_cases i <;> simp
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_zero, zero_add]
    have hd' : cross u v ≠ 0 := hd.ne'
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] <;>
      dsimp [a, b] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    · exact (div_eq_iff hd').mpr (by simp only [cross_apply]; ring)
    · exact (div_eq_iff hd').mpr (by simp only [cross_apply]; ring)

theorem Kquad_mem_triangles {x : Plane} (hx : x ∈ Kquad) :
    x ∈ convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∨
      x ∈ convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  have h₃ := hx 3
  simp only [inner_plane] at h₀ h₁ h₂ h₃
  norm_num [nK, qPlane, nLit, unitFromHalftan, tLit, hLit] at h₀ h₁ h₂ h₃
  rcases le_total (cross (vtx 2) x) 0 with hdiag | hdiag
  · left
    apply mem_triangle_of_cross
    · norm_num [cross_apply, vtx, qPlane, vK]
    · rw [cross_swap]
      linarith
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith
  · right
    apply mem_triangle_of_cross
    · norm_num [cross_apply, vtx, qPlane, vK]
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith
    · exact hdiag
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith

theorem Kquad_eq_triangles :
    Kquad = convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∪
      convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) := by
  apply le_antisymm
  · exact fun _ hx => Kquad_mem_triangles hx
  · apply union_subset <;> apply convexHull_min _ convex_Kquad <;>
      rintro _ (rfl | rfl | rfl)
    · exact vtx_zero ▸ vtx_mem_Kquad 0
    · exact vtx_mem_Kquad 1
    · exact vtx_mem_Kquad 2
    · exact vtx_zero ▸ vtx_mem_Kquad 0
    · exact vtx_mem_Kquad 2
    · exact vtx_mem_Kquad 3

theorem Kquad_eq_hull : Kquad = convexHull ℝ (Set.range vtx) := by
  apply le_antisymm
  · intro x hx
    rcases Kquad_mem_triangles hx with h | h
    · apply convexHull_mono (s := ({0, vtx 1, vtx 2} : Set Plane)) _ h
      rintro _ (rfl | rfl | rfl)
      exacts [⟨0, vtx_zero⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · apply convexHull_mono (s := ({0, vtx 2, vtx 3} : Set Plane)) _ h
      rintro _ (rfl | rfl | rfl)
      exacts [⟨0, vtx_zero⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · apply convexHull_min _ convex_Kquad
    rintro _ ⟨i, rfl⟩
    exact vtx_mem_Kquad i

theorem isCompact_Kquad : IsCompact Kquad := by
  rw [Kquad_eq_hull]
  exact (finite_range vtx).isCompact_convexHull ℝ

private theorem triangles_inter_null :
    volume (convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∩
      convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane)) = 0 := by
  have hle : convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ⊆
      {x : Plane | cross (vtx 2) x ≤ 0} := by
    apply convexHull_min _ (convex_halfSpace_le (cross_isLinearMap_right (vtx 2)) 0)
    rintro _ (rfl | rfl | rfl) <;> norm_num [cross_apply, vtx, qPlane, vK]
  have hge : convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) ⊆
      {x : Plane | 0 ≤ cross (vtx 2) x} := by
    apply convexHull_min _ (convex_halfSpace_ge (cross_isLinearMap_right (vtx 2)) 0)
    rintro _ (rfl | rfl | rfl) <;> norm_num [cross_apply, vtx, qPlane, vK]
  have hsub : convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∩
      convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) ⊆
      {x : Plane | cross (vtx 2) x = 0} := by
    rintro x ⟨hx, hy⟩
    exact le_antisymm (hle hx) (hge hy)
  apply measure_mono_null hsub
  apply volume_setOf_cross_eq
  intro h
  have he := congrArg Complex.re h
  norm_num [vtx, qPlane, vK] at he

theorem volume_Kquad : volume Kquad = ENNReal.ofReal (areaK : ℝ) := by
  have hm : MeasurableSet (convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane)) :=
    (((finite_singleton (vtx 3)).insert (vtx 2)).insert 0).isCompact_convexHull ℝ
      |>.isClosed.measurableSet
  have hu := measure_union_add_inter (μ := volume)
    (convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane)) hm
  rw [triangles_inter_null, add_zero] at hu
  rw [Kquad_eq_triangles, hu, volume_triangle, volume_triangle,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  norm_num [cross_apply, vtx, qPlane, vK, areaK, areaExact]

theorem Kquad_chord_sq_gt :
    (1 : ℝ) < dist (vtx 1) (vtx 3) ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm]
  norm_num [Complex.normSq_apply, vtx, qPlane, vK]

theorem Kquad_long_chord :
    vtx 1 ∈ Kquad ∧ vtx 3 ∈ Kquad ∧ 1 < dist (vtx 1) (vtx 3) := by
  refine ⟨vtx_mem_Kquad 1, vtx_mem_Kquad 3, ?_⟩
  nlinarith [Kquad_chord_sq_gt, dist_nonneg (x := vtx 1) (y := vtx 3)]

theorem Kquad_translation_criterion {C : Set Plane} (hC : IsCompact C)
    (hne : C.Nonempty) :
    (∃ t : Plane, (fun x => x + t) '' C ⊆ Kquad) ↔
      (rayA 0 : ℝ) * support C (nK 0) + (rayA 1 : ℝ) * support C (nK 1) +
          support C (nK 2) ≤ (Dray 0 : ℝ) ∧
      (rayB 0 : ℝ) * support C (nK 0) + (rayB 1 : ℝ) * support C (nK 1) +
          support C (nK 3) ≤ (Dray 1 : ℝ) := by
  rw [Kquad_eq_fourWalls]
  exact translation_criterion hC hne _ _ _ _ _ _ _ _ _ _
    (by norm_num [rayA]) (by norm_num [rayA])
    (by norm_num [rayB]) (by norm_num [rayB])
    normal_det_ne normal_balanceA normal_balanceB

theorem Kquad_escape {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hmiss : ¬ ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' C ⊆ Kquad)
    (M : Plane ≃ₗᵢ[ℝ] Plane) (hM : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z, M.symm z = w * z) :
    (Dray 0 : ℝ) < (rayA 0 : ℝ) * support C (M (nK 0)) +
        (rayA 1 : ℝ) * support C (M (nK 1)) + support C (M (nK 2)) ∨
      (Dray 1 : ℝ) < (rayB 0 : ℝ) * support C (M (nK 0)) +
        (rayB 1 : ℝ) * support C (M (nK 1)) + support C (M (nK 3)) := by
  rw [Kquad_eq_fourWalls] at hmiss
  exact escape_of_uncovered hC hne _ _ _ _ _ _ _ _ _ _
    (by norm_num [rayA]) (by norm_num [rayA])
    (by norm_num [rayB]) (by norm_num [rayB])
    normal_det_ne normal_balanceA normal_balanceB hmiss M hM

theorem Kquad_escape_matrix {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hmiss : ¬ ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' C ⊆ Kquad)
    (M : QMat) (hM : isOrtho M = true) (hD : isDetOne M = true) :
    ∃ r : Fin 2, (Dray r : ℝ) <
      ∑ i : Fin 4, (ray r i : ℝ) * support C (qPlane (mApply M (nLit i))) := by
  have he (i : Fin 4) :
      matrixIsometry M hM (nK i) = qPlane (mApply M (nLit i)) :=
    matrixIsometry_qPlane M hM (nLit i)
  have hrot : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z, (matrixIsometry M hM).symm z = w * z := by
    set m : ℂ := ⟨(M.1.1 : ℝ), (M.2.1 : ℝ)⟩
    have hm (x : Plane) : matrixIsometry M hM x = m * x := by
      change matrixLinear M x = m * x
      exact (matrixLinear_rot hM hD x).1
    have hn : ‖m‖ = 1 := (matrixLinear_rot hM hD 0).2
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, norm_zero] at hn
      exact zero_ne_one hn
    refine ⟨m⁻¹, by rw [norm_inv, hn, inv_one], fun z => ?_⟩
    have h := hm ((matrixIsometry M hM).symm z)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    calc (matrixIsometry M hM).symm z = m⁻¹ * (m * (matrixIsometry M hM).symm z) := by
          rw [← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
      _ = m⁻¹ * z := by rw [← h]
  rcases Kquad_escape hC hne hmiss (matrixIsometry M hM) hrot with ha | hb
  · refine ⟨0, ?_⟩
    simp only [he] at ha
    simpa [Fin.sum_univ_four, ray, rayA, Dray] using ha
  · refine ⟨1, ?_⟩
    simp only [he] at hb
    simpa [Fin.sum_univ_four, ray, rayB, Dray] using hb

end MoserWorm.UpperBound

namespace MoserWorm.UpperBound

theorem areaExact_lt : (areaExact : ℝ) < 25640057 / 100000000 := by
  norm_num [areaExact]

end MoserWorm.UpperBound

end
end ShapePart
