module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Palomar Challenge: Moser's Convex Worm Cover Constant `C_13a < 0.25640057` (Rigid Motions)

Canonical formalization matching `teorth/optimizationproblems` `constants/13a.md` (strict rigid
motions: rotations and translations, NO reflections):
- `Plane := ℂ` with its usual Euclidean norm and 2D Lebesgue measure `volume`.
- `arcLength γ := eVariationOn γ (Set.Icc 0 1)` is the Euclidean arc length (total variation).
- `IsUnitArc γ` asserts `ContinuousOn γ (Set.Icc 0 1) ∧ arcLength γ = 1`.
- `IsRigidMotion g := ∃ u t : ℂ, ‖u‖ = 1 ∧ ∀ z, g z = u * z + t`.
- `CoversRigid K γ := ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' trace γ ⊆ K`.
- `optimalRigidArea := sInf {a | ∃ K : Set Plane, IsConvexRigidUniversalCover K ∧ volume K = a}`.
- `areaExact := 4733430100319458357685626852676289 / 18461075226566868189140000000000000` (`= 0.256400564009... < 0.25640057`).

Target statement (`TargetStatement`):
1. `optimalRigidArea ≤ ENNReal.ofReal (areaExact : ℝ)`
2. `(areaExact : ℝ) < 25640057 / 100000000`

Definitions adapted from Ethan Keller's Apache-2.0 `MoserWorm` formalization (`[K2026]`).
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace MoserWorm

/-- The Euclidean plane, with its usual norm and Lebesgue measure. -/
abbrev Plane := ℂ

/-- The closed unit interval `[0, 1] ⊂ ℝ` parametrizing planar unit arcs. -/
abbrev I01 : Set ℝ := Icc 0 1

/-- Euclidean arc length of `γ : ℝ → Plane` over `[0, 1]`, given by total variation `eVariationOn γ I01`. -/
def arcLength (γ : ℝ → Plane) : ℝ≥0∞ := eVariationOn γ I01

/-- Image (trace) `γ '' [0, 1]` of a parametrized planar curve `γ`. -/
def trace (γ : ℝ → Plane) : Set Plane := γ '' I01

/-- Predicate asserting that `γ` is continuous on `[0, 1]` with total Euclidean arc length `1`. -/
def IsUnitArc (γ : ℝ → Plane) : Prop :=
  ContinuousOn γ I01 ∧ arcLength γ = 1

/-- Orientation-preserving rigid motion of the plane: rotation + translation, no reflection. -/
def IsRigidMotion (g : Plane ≃ᵢ Plane) : Prop :=
  ∃ u t : ℂ, ‖u‖ = 1 ∧ ∀ z, g z = u * z + t

/-- Coverage by orientation-preserving rigid motions only (`C_13a` convention). -/
def CoversRigid (K : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' trace γ ⊆ K

/-- A subset `K ⊆ ℂ` is a rigid universal cover if it covers every unit-length planar arc by rigid motions. -/
def IsRigidUniversalCover (K : Set Plane) : Prop :=
  ∀ γ, IsUnitArc γ → CoversRigid K γ

/-- A convex rigid universal cover (Moser's convex worm cover problem, `C_13a`). -/
def IsConvexRigidUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsRigidUniversalCover K

/-- Extended area also handles unbounded convex covers. -/
def rigidCoverAreas : Set ℝ≥0∞ :=
  {a | ∃ K : Set Plane, IsConvexRigidUniversalCover K ∧ volume K = a}

/-- Moser's convex worm cover constant `C_{13a}` (rigid motions only). -/
def optimalRigidArea : ℝ≥0∞ := sInf rigidCoverAreas

/-- Exact rational area of the convex quadrilateral rigid cover `K_4^*`. -/
def areaExact : ℚ :=
  4733430100319458357685626852676289 / 18461075226566868189140000000000000

/-- Target statement: `optimalRigidArea ≤ areaExact` and `areaExact < 0.25640057`. -/
abbrev TargetStatement : Prop :=
  optimalRigidArea ≤ ENNReal.ofReal (areaExact : ℝ) ∧
  (areaExact : ℝ) < 25640057 / 100000000

end MoserWorm

end

/-- Principal Palomar challenge theorem for `C_13a < 0.25640057` (rigid motions). -/
theorem solution : MoserWorm.TargetStatement := by sorry
