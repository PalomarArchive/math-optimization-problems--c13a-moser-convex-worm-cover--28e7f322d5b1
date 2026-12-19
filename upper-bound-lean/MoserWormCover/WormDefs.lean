module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Isometry


@[expose] public section

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace MoserWorm

abbrev Plane := ℂ

abbrev I01 : Set ℝ := Icc 0 1

def arcLength (γ : ℝ → Plane) : ℝ≥0∞ := eVariationOn γ I01

def trace (γ : ℝ → Plane) : Set Plane := γ '' I01

def IsUnitArc (γ : ℝ → Plane) : Prop :=
  ContinuousOn γ I01 ∧ arcLength γ = 1

def IsRigidMotion (g : Plane ≃ᵢ Plane) : Prop :=
  ∃ u t : ℂ, ‖u‖ = 1 ∧ ∀ z, g z = u * z + t

def CoversRigid (K : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' trace γ ⊆ K

def IsRigidUniversalCover (K : Set Plane) : Prop :=
  ∀ γ, IsUnitArc γ → CoversRigid K γ

def IsConvexRigidUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsRigidUniversalCover K

def rigidCoverAreas : Set ℝ≥0∞ :=
  {a | ∃ K : Set Plane, IsConvexRigidUniversalCover K ∧ volume K = a}

def optimalRigidArea : ℝ≥0∞ := sInf rigidCoverAreas

def areaExact : ℚ :=
  4733430100319458357685626852676289 / 18461075226566868189140000000000000

abbrev TargetStatement : Prop :=
  optimalRigidArea ≤ ENNReal.ofReal (areaExact : ℝ) ∧
  (areaExact : ℝ) < 25640057 / 100000000

theorem optimalRigidArea_le {K : Set Plane} (hK : IsConvexRigidUniversalCover K) :
    optimalRigidArea ≤ volume K :=
  sInf_le ⟨K, hK, rfl⟩

end MoserWorm

end
