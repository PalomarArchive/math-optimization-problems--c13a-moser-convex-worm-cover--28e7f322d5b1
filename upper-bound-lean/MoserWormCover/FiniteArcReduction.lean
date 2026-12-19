module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic
public import MoserWormCover.PlanarGeometry


@[expose] public section

section RigidHelpers
noncomputable section


namespace MoserWorm

theorem isRigidMotion_refl : IsRigidMotion (IsometryEquiv.refl Plane) :=
  ⟨1, 0, by simp, fun z => by change z = 1 * z + 0; ring⟩

theorem isRigidMotion_addRight (c : Plane) : IsRigidMotion (IsometryEquiv.addRight c) :=
  ⟨1, c, by simp, fun z => by change z + c = 1 * z + c; ring⟩

theorem IsRigidMotion.trans {g h : Plane ≃ᵢ Plane} (hg : IsRigidMotion g)
    (hh : IsRigidMotion h) : IsRigidMotion (g.trans h) := by
  obtain ⟨u, t, hu, hgz⟩ := hg
  obtain ⟨v, s, hv, hhz⟩ := hh
  refine ⟨v * u, v * t + s, by rw [norm_mul, hu, hv, one_mul], fun z => ?_⟩
  change h (g z) = _
  rw [hhz, hgz]
  ring

theorem IsRigidMotion.symm {g : Plane ≃ᵢ Plane} (hg : IsRigidMotion g) :
    IsRigidMotion g.symm := by
  obtain ⟨u, t, hu, hgz⟩ := hg
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  refine ⟨u⁻¹, -(u⁻¹ * t), by rw [norm_inv, hu, inv_one], fun z => ?_⟩
  have h := hgz (g.symm z)
  rw [g.apply_symm_apply] at h
  have hw : u * g.symm z = z - t := by linear_combination -h
  have : g.symm z = u⁻¹ * (z - t) := by
    rw [← hw, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  rw [this]
  ring

theorem isRigidMotion_rotation (u : Circle) :
    IsRigidMotion (rotation u).toIsometryEquiv :=
  ⟨u, 0, Circle.norm_coe u, fun z => by
    rw [LinearIsometryEquiv.coe_toIsometryEquiv, rotation_apply, add_zero]⟩

def rigidMotionOf (u : Plane) (hu : ‖u‖ = 1) (x₀ t : Plane) : Plane ≃ᵢ Plane :=
  let c : Circle := ⟨u, by
    simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using hu⟩
  ((IsometryEquiv.addRight (-x₀)).trans (rotation c).toIsometryEquiv).trans
    (IsometryEquiv.addRight t)

theorem rigidMotionOf_apply (u : Plane) (hu : ‖u‖ = 1) (x₀ t x : Plane) :
    rigidMotionOf u hu x₀ t x = u * (x - x₀) + t := by
  change u * (x + -x₀) + t = _
  ring

theorem isRigidMotion_rigidMotionOf (u : Plane) (hu : ‖u‖ = 1) (x₀ t : Plane) :
    IsRigidMotion (rigidMotionOf u hu x₀ t) :=
  ⟨u, t - u * x₀, hu, fun z => by rw [rigidMotionOf_apply]; ring⟩

end MoserWorm

end
end RigidHelpers

section FinWitness
noncomputable section


open Set Metric


namespace MoserWorm.UpperBound

def CoversSet (K S : Set Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' S ⊆ K

theorem coversSet_trace_iff (K : Set Plane) (γ : ℝ → Plane) :
    CoversSet K (trace γ) ↔ CoversRigid K γ := Iff.rfl

theorem CoversSet.mono {K S T : Set Plane} (h : CoversSet K T) (hST : S ⊆ T) :
    CoversSet K S := by
  obtain ⟨g, hgr, hg⟩ := h
  exact ⟨g, hgr, (image_mono hST).trans hg⟩

theorem coversSet_convexHull_iff {K S : Set Plane} (hK : Convex ℝ K) :
    CoversSet K (convexHull ℝ S) ↔ CoversSet K S := by
  constructor
  · exact fun h => h.mono (subset_convexHull ℝ S)
  · rintro ⟨g, hgr, hg⟩
    refine ⟨g, hgr, ?_⟩
    have he := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull S
    change g '' convexHull ℝ S = convexHull ℝ (g '' S) at he
    rw [he]
    exact convexHull_min hg hK

private abbrev MotionParameter := (Plane →L[ℝ] Plane) × Plane

private def motionSpace (K : Set Plane) : Set MotionParameter :=
  (closedBall 0 1 ×ˢ K) ∩ {p | ∀ x : Plane, ‖p.1 x‖ = ‖x‖}

private theorem motionSpace_compact {K : Set Plane} (hK : IsCompact K) :
    IsCompact (motionSpace K) := by
  apply ((isCompact_closedBall (0 : Plane →L[ℝ] Plane) 1).prod hK).inter_right
  have hclosed : ∀ x : Plane,
      IsClosed {p : MotionParameter | ‖p.1 x‖ = ‖x‖} := fun x =>
    isClosed_eq (by fun_prop) continuous_const
  simpa only [ofPred_forall] using isClosed_iInter hclosed

private def parameterIsometry (p : MotionParameter)
    (hp : ∀ x : Plane, ‖p.1 x‖ = ‖x‖) (x₀ : Plane) : Plane ≃ᵢ Plane :=
  let L : Plane →ₗᵢ[ℝ] Plane := ⟨p.1.toLinearMap, hp⟩
  let e := LinearIsometryEquiv.ofSurjective L
    (LinearMap.surjective_of_injective L.injective)
  ((IsometryEquiv.addRight (-x₀)).trans e.toIsometryEquiv).trans
    (IsometryEquiv.addRight p.2)

private theorem parameterIsometry_apply (p : MotionParameter)
    (hp : ∀ x : Plane, ‖p.1 x‖ = ‖x‖) (x₀ x : Plane) :
    parameterIsometry p hp x₀ x = p.1 (x - x₀) + p.2 := by
  rfl

private def rigidSpace (K : Set Plane) : Set (Plane × Plane) :=
  Metric.sphere (0 : Plane) 1 ×ˢ K

private theorem rigidSpace_compact {K : Set Plane} (hK : IsCompact K) :
    IsCompact (rigidSpace K) :=
  (isCompact_sphere (0 : Plane) 1).prod hK

theorem coversSet_of_finite_subsets {K S : Set Plane} (hK : IsCompact K)
    (hfin : ∀ F : Finset Plane, (F : Set Plane) ⊆ S → CoversSet K F) :
    CoversSet K S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨IsometryEquiv.refl Plane, isRigidMotion_refl, by simp⟩
  let T : S → Set (Plane × Plane) := fun x => {p | p.1 * (x - x₀) + p.2 ∈ K}
  have hT : ∀ x, IsClosed (T x) := fun x => hK.isClosed.preimage (by fun_prop)
  have hfinite : ∀ u : Finset S, (rigidSpace K ∩ ⋂ x ∈ u, T x).Nonempty := by
    intro u
    let F : Finset Plane := insert x₀ (u.image Subtype.val)
    have hFS : (F : Set Plane) ⊆ S := by
      intro x hx
      simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩
      · exact hx₀
      · exact y.property
    obtain ⟨g, ⟨a, t, ha, hgz⟩, hg⟩ := hfin F hFS
    have happly (x : Plane) : a * (x - x₀) + g x₀ = g x := by
      rw [hgz x, hgz x₀]
      ring
    refine ⟨(a, g x₀), ⟨?_, ?_⟩, ?_⟩
    · simpa [Metric.mem_sphere, dist_zero_right] using ha
    · exact hg ⟨x₀, by simp [F], rfl⟩
    · simp only [mem_iInter]
      intro x hx
      change a * (x - x₀) + g x₀ ∈ K
      rw [happly]
      exact hg ⟨x, by simp [F, hx], rfl⟩
  obtain ⟨p, hp, hpT⟩ :=
    (rigidSpace_compact hK).inter_iInter_nonempty T hT hfinite
  have hu : ‖p.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.1
  refine ⟨rigidMotionOf p.1 hu x₀ p.2, isRigidMotion_rigidMotionOf _ _ _ _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [rigidMotionOf_apply]
  exact mem_iInter.mp hpT ⟨x, hx⟩

theorem exists_finite_uncovered {K S : Set Plane} (hK : IsCompact K)
    (hmiss : ¬ CoversSet K S) :
    ∃ F : Finset Plane, (F : Set Plane) ⊆ S ∧ ¬ CoversSet K F := by
  classical
  by_contra! h
  exact hmiss (coversSet_of_finite_subsets hK h)

theorem exists_finite_uncovered_hull {K : Set Plane} (hK : IsCompact K)
    {γ : ℝ → Plane} (hmiss : ¬ CoversRigid K γ) :
    ∃ F : Finset Plane, (F : Set Plane) ⊆ trace γ ∧
      ¬ CoversSet K (convexHull ℝ (F : Set Plane)) := by
  obtain ⟨F, hF, hmissF⟩ := exists_finite_uncovered hK hmiss
  exact ⟨F, hF, fun h => hmissF (h.mono (subset_convexHull ℝ _))⟩

def natExt {k : ℕ} (v : Fin (k + 1) → Plane) (i : ℕ) : Plane :=
  v ⟨min i k, by omega⟩

theorem natExt_of_le {k : ℕ} (v : Fin (k + 1) → Plane) {i : ℕ} (hi : i ≤ k) :
    natExt v i = v ⟨i, by omega⟩ := by simp [natExt, Nat.min_eq_left hi]

def pathLen (w : ℕ → Plane) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, dist (w i) (w (i + 1))

def permChain {k : ℕ} (v : Fin (k + 1) → Plane)
    (σ : Equiv.Perm (Fin (k + 1))) : ℕ → Plane := natExt (v ∘ σ)

theorem pathLen_congr {w w' : ℕ → Plane} {k : ℕ}
    (h : ∀ i ≤ k, w i = w' i) : pathLen w k = pathLen w' k := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [h i (by omega), h (i + 1) (by omega)]

theorem pathLen_natExt {k : ℕ} (v : Fin (k + 1) → Plane) :
    pathLen (natExt v) k =
      ∑ j : Fin k, dist (v j.castSucc) (v j.succ) := by
  rw [pathLen, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [natExt_of_le v (by omega), natExt_of_le v (by omega)]
  rfl

theorem chord_sum_le_one {γ : ℝ → Plane} (hlen : arcLength γ = 1) {k : ℕ}
    (τ : Fin (k + 1) → ℝ) (hτ : Monotone τ) (hin : ∀ i, τ i ∈ I01) :
    ∑ j : Fin k, dist (γ (τ j.castSucc)) (γ (τ j.succ)) ≤ 1 := by
  let u : ℕ → ℝ := fun i => τ ⟨min i k, by omega⟩
  have humono : Monotone u := fun a b hab => hτ (by
    change min a k ≤ min b k
    exact min_le_min_right k hab)
  have hsum := eVariationOn.sum_le (f := γ) (s := I01) (n := k) humono
    (fun i => hin ⟨min i k, by omega⟩)
  change _ ≤ arcLength γ at hsum
  rw [hlen] at hsum
  have hconv :
      (∑ i ∈ Finset.range k, edist (γ (u (i + 1))) (γ (u i))) =
      ENNReal.ofReal (∑ i ∈ Finset.range k, dist (γ (u (i + 1))) (γ (u i))) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => dist_nonneg)]
    exact Finset.sum_congr rfl fun i _ => edist_dist _ _
  rw [hconv] at hsum
  have hreal := ENNReal.ofReal_le_one.mp hsum
  calc
    (∑ j : Fin k, dist (γ (τ j.castSucc)) (γ (τ j.succ))) =
        ∑ i ∈ Finset.range k, dist (γ (u (i + 1))) (γ (u i)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, Nat.min_eq_left (by omega : (j : ℕ) + 1 ≤ k),
        Nat.min_eq_left (by omega : (j : ℕ) ≤ k)]
      exact dist_comm _ _
    _ ≤ 1 := hreal

theorem exists_parameter_enumeration {γ : ℝ → Plane} (V : Finset Plane)
    (hV : (V : Set Plane) ⊆ trace γ) (hne : V.Nonempty) :
    ∃ (k : ℕ) (τ : Fin (k + 1) → ℝ), Monotone τ ∧
      (∀ i, τ i ∈ I01) ∧ Function.Injective (γ ∘ τ) ∧
      Set.range (γ ∘ τ) = (V : Set Plane) := by
  classical
  have hsel : ∀ w : {x // x ∈ V}, ∃ t, t ∈ I01 ∧ γ t = (w : Plane) := by
    rintro ⟨w, hw⟩
    exact hV hw
  choose tsel htsel₁ htsel₂ using hsel
  have htinj : Function.Injective tsel := by
    intro w w' h
    apply Subtype.ext
    rw [← htsel₂ w, ← htsel₂ w', h]
  have hTcard : (V.attach.image tsel).card = V.card := by
    rw [Finset.card_image_of_injective _ htinj, Finset.card_attach]
  let k := V.card - 1
  have hpos := Finset.card_pos.mpr hne
  have hkcard : (V.attach.image tsel).card = k + 1 := by omega
  let ι := (V.attach.image tsel).orderIsoOfFin hkcard
  have hval : ∀ l : Fin (k + 1), ∃ w : {x // x ∈ V},
      tsel w = (ι l : ℝ) ∧ γ (ι l : ℝ) = (w : Plane) := by
    intro l
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (ι l).2
    exact ⟨w, hw, by rw [← hw]; exact htsel₂ w⟩
  have hinj : Function.Injective (γ ∘ fun l : Fin (k + 1) => (ι l : ℝ)) := by
    intro l l' h
    obtain ⟨w, hw, hvl⟩ := hval l
    obtain ⟨w', hw', hvl'⟩ := hval l'
    have hww : w = w' := Subtype.ext (by rw [← hvl, ← hvl']; exact h)
    subst hww
    exact ι.injective (Subtype.ext (by rw [← hw, ← hw']))
  refine ⟨k, fun l => (ι l : ℝ), ?_, ?_, hinj, ?_⟩
  · intro a b hab
    exact ι.monotone hab
  · intro l
    change (ι l : ℝ) ∈ I01
    obtain ⟨w, hw, _⟩ := hval l
    rw [← hw]
    exact htsel₁ w
  · apply Set.eq_of_subset_of_ncard_le
    · rintro x ⟨l, rfl⟩
      obtain ⟨w, _, hw⟩ := hval l
      change γ (ι l : ℝ) ∈ V
      rw [hw]
      exact w.property
    · rw [Set.ncard_coe_finset, Set.ncard_range_of_injective hinj]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    · exact V.finite_toSet

structure ShortestVertexPath (V : Set Plane) where
  edges : ℕ
  vertex : Fin (edges + 1) → Plane
  injective : Function.Injective vertex
  range_eq : Set.range vertex = V
  minimal : ∀ σ : Equiv.Perm (Fin (edges + 1)),
    pathLen (natExt vertex) edges ≤ pathLen (permChain vertex σ) edges

theorem exists_shortest_vertex_path {γ : ℝ → Plane} (hγ : IsUnitArc γ)
    (V : Finset Plane) (hV : (V : Set Plane) ⊆ trace γ) (hne : V.Nonempty) :
    ∃ P : ShortestVertexPath (V : Set Plane), pathLen (natExt P.vertex) P.edges ≤ 1 := by
  classical
  obtain ⟨k, τ, hτ, hin, hinj, hrange⟩ := exists_parameter_enumeration V hV hne
  let v := γ ∘ τ
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin (k + 1)) => pathLen (permChain v σ) k)
    Finset.univ_nonempty
  let P : ShortestVertexPath (V : Set Plane) :=
    { edges := k
      vertex := v ∘ σ
      injective := hinj.comp σ.injective
      range_eq := by
        rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]
        exact hrange
      minimal := fun ρ => by
        have h := hmin (σ * ρ) (Finset.mem_univ _)
        exact h }
  refine ⟨P, ?_⟩
  have hm := hmin (1 : Equiv.Perm (Fin (k + 1))) (Finset.mem_univ _)
  change pathLen (permChain v σ) k ≤ 1
  refine hm.trans ?_
  change pathLen (natExt v) k ≤ 1
  rw [pathLen_natExt]
  exact chord_sum_le_one hγ.2 τ hτ hin

theorem finite_hull_extreme_vertices (F : Finset Plane) :
    ∃ V : Finset Plane,
      (V : Set Plane) = extremePoints ℝ (convexHull ℝ (F : Set Plane)) ∧
      (V : Set Plane) ⊆ F ∧ convexHull ℝ (V : Set Plane) = convexHull ℝ (F : Set Plane) := by
  classical
  have hfinite := F.finite_toSet.subset
    (extremePoints_convexHull_subset (𝕜 := ℝ) (A := (F : Set Plane)))
  refine ⟨hfinite.toFinset, hfinite.coe_toFinset, ?_, ?_⟩
  · rw [hfinite.coe_toFinset]
    exact extremePoints_convexHull_subset
  · rw [hfinite.coe_toFinset]
    have he := closure_convexHull_extremePoints
      (F.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ (F : Set Plane))
    rwa [(hfinite.isCompact_convexHull ℝ).isClosed.closure_eq] at he

theorem finite_witness {K : Set Plane} (hK : IsCompact K)
    {γ : ℝ → Plane} (hγ : IsUnitArc γ) (hmiss : ¬ CoversRigid K γ) :
    ∃ V : Finset Plane, (V : Set Plane) ⊆ trace γ ∧
      (V : Set Plane) = extremePoints ℝ (convexHull ℝ (V : Set Plane)) ∧
      ¬ CoversSet K (convexHull ℝ (V : Set Plane)) ∧
      ∃ P : ShortestVertexPath (V : Set Plane), pathLen (natExt P.vertex) P.edges ≤ 1 := by
  obtain ⟨F, hF, hm⟩ := exists_finite_uncovered_hull hK hmiss
  obtain ⟨V, hVE, hVF, hHull⟩ := finite_hull_extreme_vertices F
  have hmV : ¬ CoversSet K (convexHull ℝ (V : Set Plane)) := by rwa [hHull]
  have hne : V.Nonempty := by
    by_contra hn
    have he : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hmV
    refine ⟨IsometryEquiv.refl Plane, isRigidMotion_refl, ?_⟩
    simp [he]
  refine ⟨V, hVF.trans hF, ?_, hmV,
    exists_shortest_vertex_path hγ V (hVF.trans hF) hne⟩
  rw [hHull]
  exact hVE

theorem exists_isometry_map_pair {a b A B : Plane} (hd : dist a b = dist A B) :
    ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g a = A ∧ g b = B := by
  by_cases hab : a = b
  · subst b
    have hAB : A = B := dist_eq_zero.mp (by simpa using hd.symm)
    subst B
    refine ⟨IsometryEquiv.addRight (A - a), isRigidMotion_addRight _, ?_, ?_⟩ <;>
      change a + (A - a) = A <;> abel
  · have hz : b - a ≠ 0 := sub_ne_zero.mpr (fun h => hab h.symm)
    have hn : ‖(B - A) / (b - a)‖ = 1 := by
      rw [norm_div]
      have he : ‖B - A‖ = ‖b - a‖ := by
        simpa only [dist_eq_norm, norm_sub_rev] using hd.symm
      rw [he, div_self (norm_ne_zero_iff.mpr hz)]
    let u : Circle := ⟨(B - A) / (b - a), by
      simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using hn⟩
    let g := ((IsometryEquiv.addRight (-a)).trans (rotation u).toIsometryEquiv).trans
      (IsometryEquiv.addRight A)
    refine ⟨g, ((isRigidMotion_addRight _).trans (isRigidMotion_rotation u)).trans
      (isRigidMotion_addRight _), ?_, ?_⟩
    · change ((B - A) / (b - a)) * (a + -a) + A = A
      simp
    · change ((B - A) / (b - a)) * (b + -a) + A = B
      rw [← sub_eq_add_neg, div_mul_cancel₀ _ hz]
      ring

def ContainsUnitSegment (K : Set Plane) : Prop :=
  ∃ A B : Plane, dist A B = 1 ∧ segment ℝ A B ⊆ K

theorem containsUnitSegment_of_dist_ge_one {K : Set Plane} (hK : Convex ℝ K)
    {A B : Plane} (hA : A ∈ K) (hB : B ∈ K) (hd : 1 ≤ dist A B) :
    ContainsUnitSegment K := by
  let d := ‖B - A‖
  have hd' : 1 ≤ d := by simpa only [d, dist_eq_norm, norm_sub_rev] using hd
  let C := A + d⁻¹ • (B - A)
  have hC : C ∈ segment ℝ A B := by
    rw [segment_eq_image_lineMap]
    refine ⟨d⁻¹, ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hd'⟩, ?_⟩
    simp [AffineMap.lineMap_apply, C]
    module
  have hAC : dist A C = 1 := by
    rw [dist_comm, dist_eq_norm]
    change ‖(A + d⁻¹ • (B - A)) - A‖ = 1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ d))]
    change d⁻¹ * d = 1
    exact inv_mul_cancel₀ (by linarith)
  exact ⟨A, C, hAC, hK.segment_subset hA ((hK.segment_subset hA hB) hC)⟩

theorem coversSet_pair_of_unit_segment {K : Set Plane} (hK : ContainsUnitSegment K)
    {a b : Plane} (hd : dist a b ≤ 1) : CoversSet K ({a, b} : Set Plane) := by
  obtain ⟨A, B, hAB, hseg⟩ := hK
  let d := ‖b - a‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd1 : d ≤ 1 := by simpa only [d, dist_eq_norm, norm_sub_rev] using hd
  have hunit : ‖B - A‖ = 1 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hAB
  let C := A + d • (B - A)
  have hC : C ∈ segment ℝ A B := by
    rw [segment_eq_image_lineMap]
    refine ⟨d, ⟨hd0, hd1⟩, ?_⟩
    simp [AffineMap.lineMap_apply, C]
    module
  have hAC : dist a b = dist A C := by
    rw [dist_comm A C, dist_eq_norm C A]
    change dist a b = ‖(A + d • (B - A)) - A‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0, hunit, mul_one]
    exact dist_eq_norm' _ _
  obtain ⟨g, hgr, hga, hgb⟩ := exists_isometry_map_pair hAC
  refine ⟨g, hgr, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with rfl | rfl
  · rw [hga]
    exact hseg (left_mem_segment ℝ A B)
  · rw [hgb]
    exact hseg hC

theorem trace_dist_le_one {γ : ℝ → Plane} (hγ : IsUnitArc γ)
    {a b : Plane} (ha : a ∈ trace γ) (hb : b ∈ trace γ) : dist a b ≤ 1 := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have h := eVariationOn.edist_le γ hs ht
  change edist (γ s) (γ t) ≤ arcLength γ at h
  rw [hγ.2, edist_dist] at h
  exact ENNReal.ofReal_le_one.mp h

theorem collinear_extreme_subset_pair {V Q : Set Plane}
    (hV : V ⊆ extremePoints ℝ Q) (hcol : Collinear ℝ V)
    {a b : Plane} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    V ⊆ ({a, b} : Set Plane) := by
  intro c hc
  by_contra hn
  have hca : c ≠ a := by intro h; exact hn (by simp [h])
  have hcb : c ≠ b := by intro h; exact hn (by simp [h])
  have ha' := mem_extremePoints_iff_forall_segment.mp (hV ha)
  have hb' := mem_extremePoints_iff_forall_segment.mp (hV hb)
  have hc' := mem_extremePoints_iff_forall_segment.mp (hV hc)
  have htr : Collinear ℝ ({a, b, c} : Set Plane) := hcol.subset (by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  rcases htr.wbtw_or_wbtw_or_wbtw with h | h | h
  · rcases hb'.2 a ha'.1 c hc'.1 (mem_segment_iff_wbtw.mpr h) with h | h
    · exact hab h
    · exact hcb h
  · rcases hc'.2 b hb'.1 a ha'.1 (mem_segment_iff_wbtw.mpr h) with h | h
    · exact hcb h.symm
    · exact hca h.symm
  · rcases ha'.2 c hc'.1 b hb'.1 (mem_segment_iff_wbtw.mpr h) with h | h
    · exact hca h
    · exact hab h.symm

theorem finite_witness_noncollinear {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsegment : ContainsUnitSegment K)
    {γ : ℝ → Plane} (hγ : IsUnitArc γ) (hmiss : ¬ CoversRigid K γ) :
    ∃ V : Finset Plane, (V : Set Plane) ⊆ trace γ ∧
      (V : Set Plane) = extremePoints ℝ (convexHull ℝ (V : Set Plane)) ∧
      ¬ Collinear ℝ (V : Set Plane) ∧
      ¬ CoversSet K (convexHull ℝ (V : Set Plane)) ∧
      ∃ P : ShortestVertexPath (V : Set Plane), pathLen (natExt P.vertex) P.edges ≤ 1 := by
  classical
  obtain ⟨V, htrace, hext, hmissV, P, hlen⟩ := finite_witness hK hγ hmiss
  refine ⟨V, htrace, hext, ?_, hmissV, P, hlen⟩
  intro hcol
  let a := P.vertex 0
  have ha : a ∈ (V : Set Plane) := P.range_eq.subset (mem_range_self 0)
  have hcover : CoversSet K (V : Set Plane) := by
    by_cases hb : ∃ b ∈ (V : Set Plane), b ≠ a
    · obtain ⟨b, hb, hba⟩ := hb
      have hsub := collinear_extreme_subset_pair hext.subset hcol ha hb hba.symm
      exact (coversSet_pair_of_unit_segment hsegment
        (trace_dist_le_one hγ (htrace ha) (htrace hb))).mono hsub
    · apply (coversSet_pair_of_unit_segment hsegment (a := a) (b := a)
        (by simp)).mono
      intro x hx
      have he : x = a := by by_contra hn; exact hb ⟨x, hx, hn⟩
      simp [he]
  exact hmissV ((coversSet_convexHull_iff hconv).mpr hcover)

def ShortestVertexPath.mapIsometry {V : Set Plane} (P : ShortestVertexPath V)
    (g : Plane ≃ᵢ Plane) : ShortestVertexPath (g '' V) where
  edges := P.edges
  vertex := g ∘ P.vertex
  injective := g.injective.comp P.injective
  range_eq := by rw [Set.range_comp, P.range_eq]
  minimal := by
    intro σ
    simpa only [pathLen, natExt, permChain, Function.comp_apply, g.dist_eq] using P.minimal σ

@[simp] theorem ShortestVertexPath.mapIsometry_length {V : Set Plane} (P : ShortestVertexPath V)
    (g : Plane ≃ᵢ Plane) :
    pathLen (natExt (P.mapIsometry g).vertex) (P.mapIsometry g).edges =
      pathLen (natExt P.vertex) P.edges := by
  simp only [mapIsometry, pathLen, natExt, Function.comp_apply, g.dist_eq]

theorem coversSet_isometry_image_iff (K S : Set Plane) (g : Plane ≃ᵢ Plane)
    (hg : IsRigidMotion g) :
    CoversSet K (g '' S) ↔ CoversSet K S := by
  constructor
  · rintro ⟨h, hhr, hh⟩
    refine ⟨g.trans h, hg.trans hhr, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hh ⟨g x, mem_image_of_mem g hx, rfl⟩
  · rintro ⟨h, hhr, hh⟩
    refine ⟨g.symm.trans h, hg.symm.trans hhr, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    apply hh
    exact ⟨x, hx, by simp⟩

theorem pathLen_natExt_rev {k : ℕ} (v : Fin (k + 1) → Plane) :
    pathLen (natExt (v ∘ Fin.rev)) k = pathLen (natExt v) k := by
  rw [pathLen_natExt, pathLen_natExt]
  have h : ∀ j : Fin k, dist ((v ∘ Fin.rev) j.castSucc) ((v ∘ Fin.rev) j.succ) =
      dist (v (Fin.rev j).castSucc) (v (Fin.rev j).succ) := by
    intro j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact dist_comm _ _
  rw [Finset.sum_congr rfl (fun j _ => h j)]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun j => rfl)

def ShortestVertexPath.reverse {V : Set Plane} (P : ShortestVertexPath V) :
    ShortestVertexPath V where
  edges := P.edges
  vertex := P.vertex ∘ Fin.rev
  injective := P.injective.comp Fin.rev_injective
  range_eq := by rw [Fin.rev_surjective.range_comp, P.range_eq]
  minimal := by
    intro σ
    rw [pathLen_natExt_rev]
    have hc : permChain (P.vertex ∘ Fin.rev) σ = permChain P.vertex (σ.trans Fin.revPerm) := by
      unfold permChain
      congr 1
    rw [hc]
    exact P.minimal _

@[simp] theorem ShortestVertexPath.reverse_length {V : Set Plane} (P : ShortestVertexPath V) :
    pathLen (natExt P.reverse.vertex) P.reverse.edges = pathLen (natExt P.vertex) P.edges :=
  pathLen_natExt_rev P.vertex

end MoserWorm.UpperBound
end
end FinWitness

section FinPathOrder
noncomputable section


open Set Metric


namespace MoserWorm.UpperBound

def InGenPos {ι : Type*} (v : ι → Plane) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ¬ Collinear ℝ ({v a, v b, v c} : Set Plane)

def blockRev (j j' : ℕ) : ℕ → ℕ := fun i =>
  if j + 1 ≤ i ∧ i ≤ j' then j + 1 + j' - i else i

lemma blockRev_of_mem {j j' i : ℕ} (h : j + 1 ≤ i ∧ i ≤ j') :
    blockRev j j' i = j + 1 + j' - i := ite_eq_left h

lemma blockRev_of_not_mem {j j' i : ℕ} (h : ¬(j + 1 ≤ i ∧ i ≤ j')) :
    blockRev j j' i = i := ite_eq_right h

lemma blockRev_le {j j' k : ℕ} (h : j' ≤ k) (i : ℕ) (hi : i ≤ k) :
    blockRev j j' i ≤ k := by
  unfold blockRev
  split <;> omega

lemma exchange_sum (u : ℕ → Plane) {j j' k : ℕ} (h1 : j + 1 ≤ j') (h2 : j' + 1 ≤ k) :
    pathLen (fun i => u (blockRev j j' i)) k
      + dist (u j) (u (j + 1)) + dist (u j') (u (j' + 1))
    = pathLen u k + dist (u j) (u j') + dist (u (j + 1)) (u (j' + 1)) := by
  have hsplit : ∀ w : ℕ → Plane, pathLen w k
      = (∑ i ∈ Finset.Ico 0 j, dist (w i) (w (i + 1)))
        + dist (w j) (w (j + 1))
        + (∑ i ∈ Finset.Ico (j + 1) j', dist (w i) (w (i + 1)))
        + dist (w j') (w (j' + 1))
        + (∑ i ∈ Finset.Ico (j' + 1) k, dist (w i) (w (i + 1))) := by
    intro w
    rw [pathLen, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ j) (by omega : j ≤ k),
      ← Finset.sum_Ico_consecutive _ (by omega : j ≤ j' + 1) (by omega : j' + 1 ≤ k),
      ← Finset.sum_Ico_consecutive _ (by omega : j ≤ j + 1) (by omega : j + 1 ≤ j' + 1),
      ← Finset.sum_Ico_consecutive _ (by omega : j + 1 ≤ j') (by omega : j' ≤ j' + 1)]
    rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton,
      Finset.sum_singleton, Finset.sum_singleton]
    ring
  set w' : ℕ → Plane := fun i => u (blockRev j j' i) with hw'
  rw [hsplit w', hsplit u]
  have c1 : (∑ i ∈ Finset.Ico 0 j, dist (w' i) (w' (i + 1)))
      = ∑ i ∈ Finset.Ico 0 j, dist (u i) (u (i + 1)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    rw [hw']
    simp only
    rw [blockRev_of_not_mem (by omega), blockRev_of_not_mem (by omega)]
  have c5 : (∑ i ∈ Finset.Ico (j' + 1) k, dist (w' i) (w' (i + 1)))
      = ∑ i ∈ Finset.Ico (j' + 1) k, dist (u i) (u (i + 1)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_Ico] at hi
    rw [hw']
    simp only
    rw [blockRev_of_not_mem (by omega), blockRev_of_not_mem (by omega)]
  have c2a : w' j = u j := by
    rw [hw']
    simp only
    rw [blockRev_of_not_mem (by omega)]
  have c2b : w' (j + 1) = u j' := by
    rw [hw']
    simp only
    rw [blockRev_of_mem (by omega)]
    congr 1
    omega
  have c4a : w' j' = u (j + 1) := by
    rw [hw']
    simp only
    rw [blockRev_of_mem (by omega)]
    congr 1
    omega
  have c4b : w' (j' + 1) = u (j' + 1) := by
    rw [hw']
    simp only
    rw [blockRev_of_not_mem (by omega)]
  have c3 : (∑ i ∈ Finset.Ico (j + 1) j', dist (w' i) (w' (i + 1)))
      = ∑ i ∈ Finset.Ico (j + 1) j', dist (u i) (u (i + 1)) := by
    set n : ℕ := j' - (j + 1) with hn
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hL : ∀ m < j' - (j + 1),
        dist (w' (j + 1 + m)) (w' (j + 1 + m + 1))
        = dist (u (j' - 1 - m)) (u (j' - m)) := by
      intro m hm
      rw [hw']
      simp only
      rw [blockRev_of_mem (by omega), blockRev_of_mem (by omega)]
      rw [show j + 1 + j' - (j + 1 + m) = j' - m by omega,
        show j + 1 + j' - (j + 1 + m + 1) = j' - 1 - m by omega]
      exact dist_comm _ _
    have hR : ∀ m < j' - (j + 1),
        dist (u (j + 1 + m)) (u (j + 1 + m + 1))
        = (fun m => dist (u (j + 1 + m)) (u (j + 2 + m))) m := by
      intro m _
      simp only
      rw [show j + 1 + m + 1 = j + 2 + m by omega]
    calc (∑ m ∈ Finset.range (j' - (j + 1)),
            dist (w' (j + 1 + m)) (w' (j + 1 + m + 1)))
        = ∑ m ∈ Finset.range (j' - (j + 1)),
            (fun m => dist (u (j + 1 + m)) (u (j + 2 + m))) (j' - (j+1) - 1 - m) := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [Finset.mem_range] at hm
          rw [hL m hm]
          simp only
          rw [show j + 1 + (j' - (j+1) - 1 - m) = j' - 1 - m by omega,
            show j + 2 + (j' - (j+1) - 1 - m) = j' - m by omega]
      _ = ∑ m ∈ Finset.range (j' - (j + 1)),
            dist (u (j + 1 + m)) (u (j + 2 + m)) :=
          Finset.sum_range_reflect
            (fun m => dist (u (j + 1 + m)) (u (j + 2 + m))) (j' - (j + 1))
      _ = ∑ m ∈ Finset.range (j' - (j + 1)),
            dist (u (j + 1 + m)) (u (j + 1 + m + 1)) := by
          refine Finset.sum_congr rfl (fun m hm => ?_)
          rw [show j + 2 + m = j + 1 + m + 1 by omega]
  rw [c1, c2a, c2b, c3, c4a, c4b, c5]
  ring

lemma collinear_merge {a b c x : Plane} (hxb : x ≠ b)
    (h1 : Collinear ℝ ({a, x, b} : Set Plane))
    (h2 : Collinear ℝ ({c, x, b} : Set Plane)) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  have h3 : Collinear ℝ (insert c ({a, x, b} : Set Plane)) :=
    (h1.collinear_insert_iff_of_ne (p₁ := c) (p₂ := x) (p₃ := b)
      (by simp) (by simp) hxb).mpr h2
  refine h3.subset ?_
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
  tauto

section

variable {k : ℕ} (v : Fin (k + 1) → Plane)

theorem permChain_eq (σ : Equiv.Perm (Fin (k + 1))) {m : ℕ} (hm : m ≤ k) :
    permChain v σ m = v (σ ⟨m, by omega⟩) := by
  exact natExt_of_le (v ∘ σ) hm

lemma permChain_injOn (hinj : Function.Injective v) (σ : Equiv.Perm (Fin (k + 1)))
    {m m' : ℕ} (hm : m ≤ k) (hm' : m' ≤ k)
    (h : permChain v σ m = permChain v σ m') : m = m' := by
  rw [permChain_eq v σ hm, permChain_eq v σ hm'] at h
  have := σ.injective (hinj h)
  simpa [Fin.ext_iff] using this

lemma permChain_gen (hgen : InGenPos v) (σ : Equiv.Perm (Fin (k + 1))) {m m' m'' : ℕ}
    (hm : m ≤ k) (hm' : m' ≤ k) (hm'' : m'' ≤ k)
    (h1 : m ≠ m') (h2 : m ≠ m'') (h3 : m' ≠ m'') :
    ¬ Collinear ℝ ({permChain v σ m, permChain v σ m',
      permChain v σ m''} : Set Plane) := by
  rw [permChain_eq v σ hm, permChain_eq v σ hm', permChain_eq v σ hm'']
  refine hgen _ _ _ ?_ ?_ ?_ <;>
    (intro h; apply_fun σ.symm at h;
      simp only [Equiv.symm_apply_apply, Fin.mk.injEq] at h; omega)

lemma eq_shared_node_of_mem_consecutive_segments
    (hgen : InGenPos v) (σ : Equiv.Perm (Fin (k + 1))) {i : ℕ} (hik : i + 2 ≤ k) {x : Plane}
    (hx1 : x ∈ segment ℝ (permChain v σ i) (permChain v σ (i + 1)))
    (hx2 : x ∈ segment ℝ (permChain v σ (i + 1)) (permChain v σ (i + 2))) :
    x = permChain v σ (i + 1) := by
  by_contra hne
  set u := permChain v σ with hu
  have h1 : Collinear ℝ ({u i, x, u (i + 1)} : Set Plane) :=
    (mem_segment_iff_wbtw.mp hx1).collinear
  have h2 : Collinear ℝ ({u (i + 1), x, u (i + 2)} : Set Plane) :=
    (mem_segment_iff_wbtw.mp hx2).collinear
  have h2' : Collinear ℝ ({u (i + 2), x, u (i + 1)} : Set Plane) :=
    h2.subset (by intro y hy; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢; tauto)
  have hcol : Collinear ℝ ({u i, u (i + 1), u (i + 2)} : Set Plane) :=
    collinear_merge hne h1 h2'
  exact permChain_gen v hgen σ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hcol

def blockRevPerm (j j' : ℕ) (hj' : j' ≤ k) : Equiv.Perm (Fin (k + 1)) :=
  Function.Involutive.toPerm
    (fun i => ⟨blockRev j j' i.val, by
      have := i.isLt
      unfold blockRev
      split <;> omega⟩)
    (by
      intro i
      rw [Fin.ext_iff]
      change blockRev j j' (blockRev j j' i.val) = i.val
      unfold blockRev
      split_ifs <;> omega)

lemma min_edges_disjoint (hgen : InGenPos v) {σ : Equiv.Perm (Fin (k + 1))}
    (hmin : ∀ τ, pathLen (permChain v σ) k ≤ pathLen (permChain v τ) k)
    {j j' : ℕ} (hjj' : j + 2 ≤ j') (hj'k : j' + 1 ≤ k) {x : Plane}
    (hx1 : x ∈ segment ℝ (permChain v σ j) (permChain v σ (j + 1))) :
    x ∉ segment ℝ (permChain v σ j') (permChain v σ (j' + 1)) := by
  intro hx2
  set u := permChain v σ with hu
  have node_case : ∀ m a b : ℕ, m ≤ k → a ≤ k → b ≤ k → m ≠ a → m ≠ b → a ≠ b →
      x ∈ segment ℝ (u a) (u b) → x ≠ u m := by
    intro m a b hm ha hb hma hmb hab hseg hxm
    subst hxm
    exact permChain_gen v hgen σ ha hm hb hma.symm hab hmb
      (mem_segment_iff_wbtw.mp hseg).collinear
  have hxj : x ≠ u j := node_case j j' (j' + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hx2
  set ρ := blockRevPerm (k := k) j j' (by omega) with hρ
  have hagree : ∀ i ≤ k, permChain v (σ * ρ) i = u (blockRev j j' i) := by
    intro i hi
    have hbr : blockRev j j' i ≤ k := blockRev_le (by omega) i hi
    rw [permChain_eq v (σ * ρ) hi, hu, permChain_eq v σ hbr]
    change v (σ (ρ ⟨i, by omega⟩)) = v (σ ⟨blockRev j j' i, by omega⟩)
    congr 2
  have hexch := exchange_sum u (j := j) (j' := j') (by omega) hj'k
  have hτ := hmin (σ * ρ)
  have hcomp : pathLen (permChain v (σ * ρ)) k
      = pathLen (fun i => u (blockRev j j' i)) k :=
    pathLen_congr (fun i hi => hagree i hi)
  rw [hcomp] at hτ
  have d1 : dist (u j) x + dist x (u (j + 1)) = dist (u j) (u (j + 1)) :=
    dist_add_dist_of_mem_segment hx1
  have d2 : dist (u j') x + dist x (u (j' + 1)) = dist (u j') (u (j' + 1)) :=
    dist_add_dist_of_mem_segment hx2
  have tA : dist (u j) (u j') ≤ dist (u j) x + dist x (u j') := dist_triangle _ _ _
  have tB : dist (u (j + 1)) (u (j' + 1)) ≤ dist (u (j + 1)) x + dist x (u (j' + 1)) :=
    dist_triangle _ _ _
  have hAeq : dist (u j) (u j') = dist (u j) x + dist x (u j') := by
    have hc1 : dist (u (j + 1)) x = dist x (u (j + 1)) := dist_comm _ _
    have hc2 : dist (u j') x = dist x (u j') := dist_comm _ _
    linarith [hexch, hτ, d1, d2, tA, tB]
  have hwA : Wbtw ℝ (u j) x (u j') := dist_add_dist_eq_iff.mp hAeq.symm
  have hcolA : Collinear ℝ ({u j, x, u j'} : Set Plane) := hwA.collinear
  have hcol1 : Collinear ℝ ({u j, x, u (j + 1)} : Set Plane) :=
    (mem_segment_iff_wbtw.mp hx1).collinear
  have hcol1' : Collinear ℝ ({u (j + 1), x, u j} : Set Plane) :=
    hcol1.subset (by intro y hy; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢; tauto)
  have hcolA' : Collinear ℝ ({u j', x, u j} : Set Plane) :=
    hcolA.subset (by intro y hy; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy ⊢; tauto)
  have hfinal : Collinear ℝ ({u (j + 1), u j, u j'} : Set Plane) :=
    collinear_merge hxj hcol1' hcolA'
  exact permChain_gen v hgen σ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hfinal


end

def turn (a b c : Plane) : ℝ := cross (b - a) (c - a)

theorem turn_rotate (a b c : Plane) : turn a b c = turn b c a := by
  simp only [turn, cross_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem turn_swap (a b c : Plane) : turn b a c = -turn a b c := by
  simp only [turn, cross_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem collinear_of_turn_eq_zero {a b c : Plane} (h : turn a b c = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  by_cases hab : a = b
  · subst b
    simpa using collinear_pair ℝ a c
  rw [collinear_iff_of_mem (show a ∈ ({a, b, c} : Set Plane) by simp)]
  refine ⟨b - a, ?_⟩
  intro x hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · have he : (b.re - a.re) * (x.im - a.im) -
        (b.im - a.im) * (x.re - a.re) = 0 := h
    by_cases hRe : b.re - a.re = 0
    · have hIm : b.im - a.im ≠ 0 := by
        intro hi
        exact hab (Complex.ext (by linarith) (by linarith))
      refine ⟨(x.im - a.im) / (b.im - a.im), ?_⟩
      change x = ((x.im - a.im) / (b.im - a.im)) • (b - a) + a
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul, hRe,
          mul_zero, zero_add]
        have hh : (b.im - a.im) * (x.re - a.re) = 0 := by rw [hRe] at he; nlinarith [he]
        have := (mul_eq_zero.mp hh).resolve_left hIm
        linarith
      · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
        rw [div_mul_cancel₀ _ hIm]
        ring
    · refine ⟨(x.re - a.re) / (b.re - a.re), ?_⟩
      change x = ((x.re - a.re) / (b.re - a.re)) • (b - a) + a
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
        rw [div_mul_cancel₀ _ hRe]
        ring
      · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
        field_simp
        nlinarith [he]

theorem mem_segment_of_extreme_collinear {Q : Set Plane} {a b x : Plane}
    (ha : a ∈ extremePoints ℝ Q) (hb : b ∈ extremePoints ℝ Q)
    (hab : a ≠ b) (hx : x ∈ Q) (hcol : Collinear ℝ ({a, x, b} : Set Plane)) :
    x ∈ segment ℝ a b := by
  have ha' := mem_extremePoints_iff_forall_segment.mp ha
  have hb' := mem_extremePoints_iff_forall_segment.mp hb
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact mem_segment_iff_wbtw.mpr h
  · rcases hb'.2 x hx a ha'.1 (mem_segment_iff_wbtw.mpr h) with he | he
    · subst x; exact right_mem_segment ℝ a b
    · exact False.elim (hab he)
  · rcases ha'.2 b hb'.1 x hx (mem_segment_iff_wbtw.mpr h) with he | he
    · exact False.elim (hab he.symm)
    · subst x; exact left_mem_segment ℝ a b

theorem segments_intersect_of_opposite_turns {Q : Set Plane} (hQ : Convex ℝ Q)
    {a b c d : Plane} (ha : a ∈ extremePoints ℝ Q) (hb : b ∈ extremePoints ℝ Q)
    (hc : c ∈ Q) (hd : d ∈ Q) (hneg : turn a b c < 0) (hpos : 0 < turn a b d) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty := by
  let u := turn a b c
  let v := turn a b d
  have hden : 0 < v - u := by dsimp [u, v]; linarith
  let t := -u / (v - u)
  have ht0 : 0 ≤ t := div_nonneg (by dsimp [u]; linarith) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by dsimp [u, v]; linarith)
  let x := (1 - t) • c + t • d
  have hxcd : x ∈ segment ℝ c d :=
    ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, rfl⟩
  have htx : turn a b x = (1 - t) * u + t * v := by
    simp only [turn, cross_apply, x, u, v, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hzero : turn a b x = 0 := by
    rw [htx]
    dsimp [t]
    field_simp
    ring
  have hab : a ≠ b := by
    intro he
    subst b
    simp [turn, cross_apply] at hneg
  have hcol : Collinear ℝ ({a, x, b} : Set Plane) := by
    have h := collinear_of_turn_eq_zero hzero
    exact h.subset (by intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto)
  exact ⟨x, mem_segment_of_extreme_collinear ha hb hab
    ((hQ.segment_subset hc hd) hxcd) hcol, hxcd⟩

theorem inGenPos_of_extreme {ι : Type*} {v : ι → Plane} {Q : Set Plane}
    (hinj : Function.Injective v) (hV : ∀ i, v i ∈ extremePoints ℝ Q) :
    InGenPos v := by
  intro a b c hab hac hbc hcol
  have ha := mem_extremePoints_iff_forall_segment.mp (hV a)
  have hb := mem_extremePoints_iff_forall_segment.mp (hV b)
  have hc := mem_extremePoints_iff_forall_segment.mp (hV c)
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · rcases hb.2 _ ha.1 _ hc.1 (mem_segment_iff_wbtw.mpr h) with h | h
    · exact hab (hinj h)
    · exact hbc (hinj h.symm)
  · rcases hc.2 _ hb.1 _ ha.1 (mem_segment_iff_wbtw.mpr h) with h | h
    · exact hbc (hinj h)
    · exact hac (hinj h)
  · rcases ha.2 _ hc.1 _ hb.1 (mem_segment_iff_wbtw.mpr h) with h | h
    · exact hac (hinj h.symm)
    · exact hab (hinj h.symm)

theorem ShortestVertexPath.nonAdjacent_edges_disjoint {V : Set Plane}
    (P : ShortestVertexPath V) (hV : V ⊆ extremePoints ℝ (convexHull ℝ V))
    {j j' : ℕ} (hjj' : j + 2 ≤ j') (hj'k : j' + 1 ≤ P.edges) :
    Disjoint (segment ℝ (natExt P.vertex j) (natExt P.vertex (j + 1)))
      (segment ℝ (natExt P.vertex j') (natExt P.vertex (j' + 1))) := by
  have hgen : InGenPos P.vertex := inGenPos_of_extreme P.injective fun i =>
    hV (P.range_eq.subset (mem_range_self i))
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact min_edges_disjoint P.vertex hgen
    (σ := 1) (by simpa only [permChain, Function.comp_def, Equiv.Perm.one_apply] using P.minimal)
    hjj' hj'k hx hy

def completedPrefix {Label : Type*} (visit : Label → ℕ) (r : ℕ) : Set Label :=
  {l | visit l ≤ r}

theorem completedPrefix_tied {Label : Type*} {visit : Label → ℕ}
    {a b : Label} (h : visit a = visit b) (r : ℕ) :
    a ∈ completedPrefix visit r ↔ b ∈ completedPrefix visit r := by
  simp only [completedPrefix, mem_ofPred_eq, h]

def IsBoundaryInterval {n : ℕ} (S : Set (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d →
    ¬ (a ∈ S ∧ b ∉ S ∧ c ∈ S ∧ d ∉ S) ∧
    ¬ (a ∉ S ∧ b ∈ S ∧ c ∉ S ∧ d ∈ S)

theorem IsBoundaryInterval.compl {n : ℕ} {S : Set (Fin n)}
    (h : IsBoundaryInterval S) : IsBoundaryInterval Sᶜ := by
  intro a b c d hab hbc hcd
  simpa only [mem_compl_iff, not_not, and_comm] using h a b c d hab hbc hcd

theorem IsBoundaryInterval.preimage_monotone {n m : ℕ} {S : Set (Fin n)}
    (hS : IsBoundaryInterval S) (f : Fin m → Fin n) (hf : Monotone f) :
    IsBoundaryInterval (f ⁻¹' S) := by
  intro a b c d hab hbc hcd
  have hab' := hf hab.le
  have hbc' := hf hbc.le
  have hcd' := hf hcd.le
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    simp only [mem_preimage] at ha hb hc hd
    have fab : f a < f b := lt_of_le_of_ne hab' (by
      intro he; exact hb (he ▸ ha))
    have fbc : f b < f c := lt_of_le_of_ne hbc' (by
      intro he; exact hb (he.symm ▸ hc))
    have fcd : f c < f d := lt_of_le_of_ne hcd' (by
      intro he; exact hd (he ▸ hc))
    exact (hS _ _ _ _ fab fbc fcd).1 ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩
    simp only [mem_preimage] at ha hb hc hd
    have fab : f a < f b := lt_of_le_of_ne hab' (by
      intro he; exact ha (he.symm ▸ hb))
    have fbc : f b < f c := lt_of_le_of_ne hbc' (by
      intro he; exact hc (he ▸ hb))
    have fcd : f c < f d := lt_of_le_of_ne hcd' (by
      intro he; exact hc (he.symm ▸ hd))
    exact (hS _ _ _ _ fab fbc fcd).2 ⟨ha, hb, hc, hd⟩

def betweenIndices (a b x : ℕ) : Prop :=
  (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def alternatingChords (a b c d : ℕ) : Prop :=
  ((betweenIndices a b c ∧ ¬betweenIndices a b d) ∨
    (¬betweenIndices a b c ∧ betweenIndices a b d)) ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

theorem alternatingChords_symm {a b c d : ℕ} :
    alternatingChords a b c d ↔ alternatingChords c d a b := by
  unfold alternatingChords betweenIndices
  omega

private theorem exists_adjacent_change (f : ℕ → Bool) {a b : ℕ}
    (hab : a ≤ b) (hchange : f a ≠ f b) :
    ∃ j, a ≤ j ∧ j < b ∧ f j ≠ f (j + 1) := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact False.elim (hchange rfl)
  | succ b ih =>
      by_cases he : a = b + 1
      · subst a; exact False.elim (hchange rfl)
      by_cases hf : f a = f b
      · exact ⟨b, by omega, by omega, fun h => hchange (hf.trans h)⟩
      · obtain ⟨j, hj, hjb, hjf⟩ := ih (by omega) hf
        exact ⟨j, hj, by omega, hjf⟩

def indexPath {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (i : ℕ) : ℕ :=
  (σ ⟨min i k, by omega⟩).val

private theorem indexPath_eq {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {i : ℕ} (hi : i ≤ k) :
    indexPath σ i = (σ ⟨i, by omega⟩).val := by
  simp only [indexPath, Nat.min_eq_left hi]

private theorem indexPath_inj {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) (h : indexPath σ i = indexPath σ j) :
    i = j := by
  rw [indexPath_eq σ hi, indexPath_eq σ hj] at h
  exact Fin.mk.inj (σ.injective (Fin.ext h))

private theorem indexPath_symm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (a : Fin (k + 1)) : indexPath σ (σ.symm a).val = a.val := by
  rw [indexPath_eq σ (by omega)]
  simp

theorem permutation_prefix_boundaryInterval {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1)))
    (hnocross : ∀ j j' : ℕ, j + 2 ≤ j' → j' + 1 ≤ k →
      ¬alternatingChords (indexPath σ j) (indexPath σ (j + 1))
        (indexPath σ j') (indexPath σ (j' + 1))) (r : ℕ) :
    IsBoundaryInterval (completedPrefix (fun i => (σ.symm i).val) r) := by
  classical
  have core (a b c d : Fin (k + 1))
      (hx : alternatingChords a.val c.val b.val d.val)
      (ha : (σ.symm a).val ≤ r) (hc : (σ.symm c).val ≤ r)
      (hb : r < (σ.symm b).val) (hd : r < (σ.symm d).val) : False := by
    let side : ℕ → Bool := fun i => decide
      (betweenIndices b.val d.val (indexPath σ i))
    have hside : side (σ.symm a).val ≠ side (σ.symm c).val := by
      have hh := alternatingChords_symm.mp hx
      simp only [side, indexPath_symm]
      rcases hh.1 with hh | hh <;> simp [hh.1, hh.2]
    have hchange : side (min (σ.symm a).val (σ.symm c).val) ≠
        side (max (σ.symm a).val (σ.symm c).val) := by
      rcases le_total (σ.symm a).val (σ.symm c).val with h | h
      · simpa [min_eq_left h, max_eq_right h] using hside
      · simpa [min_eq_right h, max_eq_left h] using hside.symm
    obtain ⟨j, hja, hjc, hj⟩ := exists_adjacent_change side min_le_max hchange
    have hjr : j + 1 ≤ r := by omega
    have hjk : j + 1 ≤ k := by omega
    have hends (e : ℕ) (he : e ≤ r) (hek : e ≤ k)
        (x : Fin (k + 1)) (hx : r < (σ.symm x).val) :
        indexPath σ e ≠ x.val := by
      intro hh
      have hhi : indexPath σ e = indexPath σ (σ.symm x).val := by
        rw [indexPath_symm]; exact hh
      have := indexPath_inj σ hek (by omega) hhi
      omega
    have hcross : alternatingChords (indexPath σ j) (indexPath σ (j + 1))
        b.val d.val := by
      apply alternatingChords_symm.mpr
      refine ⟨?_, (hends j (by omega) (by omega) b hb).symm,
        (hends (j + 1) hjr hjk b hb).symm,
        (hends j (by omega) (by omega) d hd).symm,
        (hends (j + 1) hjr hjk d hd).symm⟩
      dsimp [side] at hj
      by_cases h₁ : betweenIndices b.val d.val (indexPath σ j) <;>
        by_cases h₂ : betweenIndices b.val d.val (indexPath σ (j + 1)) <;>
        simp_all
    let side' : ℕ → Bool := fun i => decide
      (betweenIndices (indexPath σ j) (indexPath σ (j + 1)) (indexPath σ i))
    have hside' : side' (σ.symm b).val ≠ side' (σ.symm d).val := by
      simp only [side', indexPath_symm]
      rcases hcross.1 with hh | hh <;> simp [hh.1, hh.2]
    have hchange' : side' (min (σ.symm b).val (σ.symm d).val) ≠
        side' (max (σ.symm b).val (σ.symm d).val) := by
      rcases le_total (σ.symm b).val (σ.symm d).val with h | h
      · simpa [min_eq_left h, max_eq_right h] using hside'
      · simpa [min_eq_right h, max_eq_left h] using hside'.symm
    obtain ⟨j', hj'b, hj'd, hj'⟩ :=
      exists_adjacent_change side' min_le_max hchange'
    have hj'k : j' + 1 ≤ k := by omega
    have hjjr : j + 2 ≤ j' := by omega
    apply hnocross j j' hjjr hj'k
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [side'] at hj'
      by_cases h₁ : betweenIndices (indexPath σ j) (indexPath σ (j + 1)) (indexPath σ j') <;>
        by_cases h₂ : betweenIndices (indexPath σ j) (indexPath σ (j + 1))
          (indexPath σ (j' + 1)) <;> simp_all
    all_goals
      intro he
      have := indexPath_inj σ (by omega) (by omega) he
      omega
  intro a b c d hab hbc hcd
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    apply core a b c d
    · unfold alternatingChords betweenIndices
      change a.val < b.val at hab
      change b.val < c.val at hbc
      change c.val < d.val at hcd
      omega
    · exact ha
    · exact hc
    · exact Nat.lt_of_not_ge hb
    · exact Nat.lt_of_not_ge hd
  · rintro ⟨ha, hb, hc, hd⟩
    apply core b a d c
    · unfold alternatingChords betweenIndices
      change a.val < b.val at hab
      change b.val < c.val at hbc
      change c.val < d.val at hcd
      omega
    · exact hb
    · exact hd
    · exact Nat.lt_of_not_ge ha
    · exact Nat.lt_of_not_ge hc

def closedBoundaryIndex (k : ℕ) (i : Fin (k + 2)) : Fin (k + 1) :=
  ⟨if i.val = k + 1 then 0 else i.val, by split_ifs <;> omega⟩

theorem closedBoundaryIndex_of_lt {k : ℕ} (i : Fin (k + 2)) (hi : i.val < k + 1) :
    (closedBoundaryIndex k i).val = i.val := by
  simp only [closedBoundaryIndex, ite_eq_right (by omega : i.val ≠ k + 1)]

theorem IsBoundaryInterval.preimage_closedBoundary {k : ℕ} {S : Set (Fin (k + 1))}
    (hS : IsBoundaryInterval S) :
    IsBoundaryInterval (closedBoundaryIndex k ⁻¹' S) := by
  intro a b c d hab hbc hcd
  have ha : a.val < k + 1 := by omega
  have hb : b.val < k + 1 := by omega
  have hc : c.val < k + 1 := by omega
  have hab' : closedBoundaryIndex k a < closedBoundaryIndex k b := by
    change (closedBoundaryIndex k a).val < (closedBoundaryIndex k b).val
    rw [closedBoundaryIndex_of_lt a ha, closedBoundaryIndex_of_lt b hb]
    exact hab
  have hbc' : closedBoundaryIndex k b < closedBoundaryIndex k c := by
    change (closedBoundaryIndex k b).val < (closedBoundaryIndex k c).val
    rw [closedBoundaryIndex_of_lt b hb, closedBoundaryIndex_of_lt c hc]
    exact hbc
  by_cases hd : d.val < k + 1
  · have hcd' : closedBoundaryIndex k c < closedBoundaryIndex k d := by
      change (closedBoundaryIndex k c).val < (closedBoundaryIndex k d).val
      rw [closedBoundaryIndex_of_lt c hc, closedBoundaryIndex_of_lt d hd]
      exact hcd
    exact hS _ _ _ _ hab' hbc' hcd'
  · have hd' : closedBoundaryIndex k d = 0 := by
      apply Fin.ext
      simp [closedBoundaryIndex, show d.val = k + 1 by omega]
    by_cases ha0 : a.val = 0
    · have he : closedBoundaryIndex k a = closedBoundaryIndex k d := by
        rw [hd']
        apply Fin.ext
        simpa only [closedBoundaryIndex_of_lt a ha, Fin.val_zero] using ha0
      constructor
      · rintro ⟨haS, _, _, hdS⟩
        apply hdS
        change closedBoundaryIndex k d ∈ S
        rw [← he]
        exact haS
      · rintro ⟨haS, _, _, hdS⟩
        apply haS
        change closedBoundaryIndex k a ∈ S
        rw [he]
        exact hdS
    · have hda' : closedBoundaryIndex k d < closedBoundaryIndex k a := by
        rw [hd']
        change 0 < (closedBoundaryIndex k a).val
        rw [closedBoundaryIndex_of_lt a ha]
        omega
      have h := hS (closedBoundaryIndex k d) (closedBoundaryIndex k a)
        (closedBoundaryIndex k b) (closedBoundaryIndex k c) hda' hab' hbc'
      constructor
      · rintro ⟨haS, hbS, hcS, hdS⟩
        exact h.2 ⟨hdS, haS, hbS, hcS⟩
      · rintro ⟨haS, hbS, hcS, hdS⟩
        exact h.1 ⟨hdS, haS, hbS, hcS⟩

theorem ShortestVertexPath.prefix_boundaryInterval {V : Set Plane}
    (P : ShortestVertexPath V) (hV : V ⊆ extremePoints ℝ (convexHull ℝ V))
    (boundary : Fin (P.edges + 1) → Plane) (σ : Equiv.Perm (Fin (P.edges + 1)))
    (hvertex : ∀ i, P.vertex i = boundary (σ i))
    (hboundary : ∀ a b c d : Fin (P.edges + 1),
      alternatingChords a.val b.val c.val d.val →
      (segment ℝ (boundary a) (boundary b) ∩
        segment ℝ (boundary c) (boundary d)).Nonempty) (r : ℕ) :
    IsBoundaryInterval (completedPrefix (fun i => (σ.symm i).val) r) := by
  apply permutation_prefix_boundaryInterval σ
  intro j j' hjj' hj'k hcross
  have hjk : j + 1 ≤ P.edges := by omega
  have hmap {i : ℕ} (hi : i ≤ P.edges) :
      natExt P.vertex i = boundary (σ ⟨i, by omega⟩) := by
    rw [natExt_of_le P.vertex hi, hvertex]
  have hcross' : alternatingChords
      (σ ⟨j, by omega⟩).val (σ ⟨j + 1, by omega⟩).val
      (σ ⟨j', by omega⟩).val (σ ⟨j' + 1, by omega⟩).val := by
    simpa only [indexPath_eq σ (by omega : j ≤ P.edges), indexPath_eq σ hjk,
      indexPath_eq σ (by omega : j' ≤ P.edges), indexPath_eq σ hj'k] using hcross
  obtain ⟨x, hx, hy⟩ := hboundary _ _ _ _ hcross'
  have hd := P.nonAdjacent_edges_disjoint hV hjj' hj'k
  apply Set.disjoint_left.mp hd
  · simpa only [hmap (by omega : j ≤ P.edges), hmap hjk] using hx
  · simpa only [hmap (by omega : j' ≤ P.edges), hmap hj'k] using hy

theorem ShortestVertexPath.contact_prefix_boundaryInterval {V : Set Plane}
    (P : ShortestVertexPath V) (hV : V ⊆ extremePoints ℝ (convexHull ℝ V))
    (boundary : Fin (P.edges + 1) → Plane) (σ : Equiv.Perm (Fin (P.edges + 1)))
    (hvertex : ∀ i, P.vertex i = boundary (σ i))
    (hboundary : ∀ a b c d : Fin (P.edges + 1),
      alternatingChords a.val b.val c.val d.val →
      (segment ℝ (boundary a) (boundary b) ∩
        segment ℝ (boundary c) (boundary d)).Nonempty)
    {N : ℕ} (contact : Fin N → Fin (P.edges + 2)) (hcontact : Monotone contact) (r : ℕ) :
    IsBoundaryInterval (completedPrefix
      (fun l => (σ.symm (closedBoundaryIndex P.edges (contact l))).val) r) := by
  exact IsBoundaryInterval.preimage_monotone
    (P.prefix_boundaryInterval hV boundary σ hvertex hboundary r).preimage_closedBoundary
    contact hcontact

abbrev ContactIndex (kR kL : ℕ) := Fin (kR + kL + 3)

def floorMinus (kR kL : ℕ) : ContactIndex kR kL := ⟨0, by omega⟩
def floorPlus (kR kL : ℕ) : ContactIndex kR kL := ⟨1, by omega⟩
def topIndex (kR kL : ℕ) : ContactIndex kR kL := ⟨kR + 2, by omega⟩
def rightIndex {kR : ℕ} (kL : ℕ) (i : Fin kR) : ContactIndex kR kL :=
  ⟨i.val + 2, by omega⟩
def leftIndex (kR : ℕ) {kL : ℕ} (j : Fin kL) : ContactIndex kR kL :=
  ⟨kR + 3 + j.val, by omega⟩

theorem contact_rank_bounds {kR kL : ℕ} (t : ContactIndex kR kL → ℕ)
    (hprefix : ∀ r, IsBoundaryInterval (completedPrefix t r))
    (hminus : t (floorMinus kR kL) < t (topIndex kR kL))
    (hplus : t (topIndex kR kL) < t (floorPlus kR kL)) :
    (∀ i : Fin kR, t (topIndex kR kL) ≤ t (rightIndex kL i)) ∧
      (∀ j : Fin kL, t (leftIndex kR j) ≤ t (topIndex kR kL)) := by
  constructor
  · intro i
    by_contra hi
    have hi' : t (rightIndex kL i) < t (topIndex kR kL) := by omega
    let r := max (t (rightIndex kL i)) (t (floorMinus kR kL))
    have hr : r < t (topIndex kR kL) := max_lt hi' hminus
    have h := (hprefix r (floorMinus kR kL) (floorPlus kR kL)
      (rightIndex kL i) (topIndex kR kL)
      (by change (0 : ℕ) < 1; omega)
      (by change 1 < i.val + 2; omega)
      (by change i.val + 2 < kR + 2; omega)).1
    apply h
    simp only [completedPrefix, mem_ofPred_eq]
    exact ⟨le_max_right _ _, by omega, le_max_left _ _, by omega⟩
  · intro j
    by_contra hj
    have h := (hprefix (t (topIndex kR kL))
      (floorMinus kR kL) (floorPlus kR kL) (topIndex kR kL) (leftIndex kR j)
      (by change (0 : ℕ) < 1; omega)
      (by change 1 < kR + 2; omega)
      (by change kR + 2 < kR + 3 + j.val; omega)).1
    apply h
    simp only [completedPrefix, mem_ofPred_eq]
    exact ⟨hminus.le, by omega, le_rfl, by omega⟩

private theorem exists_initial_segment {k : ℕ} (P : Fin k → Prop)
    (hdown : ∀ i j : Fin k, i ≤ j → P j → P i) :
    ∃ p : ℕ, p ≤ k ∧ ∀ i : Fin k, i.val < p ↔ P i := by
  classical
  have hex : ∃ p : ℕ, ∀ i : Fin k, p ≤ i.val → ¬P i :=
    ⟨k, fun i hi => by omega⟩
  let p := Nat.find hex
  have hcut : ∀ i : Fin k, p ≤ i.val → ¬P i := Nat.find_spec hex
  have hpk : p ≤ k := Nat.find_min' hex (fun i hi => by omega)
  refine ⟨p, hpk, ?_⟩
  intro i
  constructor
  · intro hi
    by_contra hn
    have hcuti : ∀ j : Fin k, i.val ≤ j.val → ¬P j :=
      fun j hij hj => hn (hdown i j hij hj)
    have : p ≤ i.val := Nat.find_min' hex hcuti
    omega
  · intro hi
    by_contra hn
    exact hcut i (by omega) hi

theorem exists_contact_split {kR kL : ℕ} (t : ContactIndex kR kL → ℕ)
    (hprefix : ∀ r, IsBoundaryInterval (completedPrefix t r))
    (hminus : t (floorMinus kR kL) < t (topIndex kR kL))
    (hplus : t (topIndex kR kL) < t (floorPlus kR kL)) :
    ∃ p q : ℕ, p ≤ kR ∧ q ≤ kL ∧
      (∀ i : Fin kR, i.val < p ↔ t (floorPlus kR kL) ≤ t (rightIndex kL i)) ∧
      (∀ j : Fin kL, j.val < q ↔ t (floorMinus kR kL) < t (leftIndex kR j)) := by
  have hdR : ∀ i j : Fin kR, i ≤ j →
      t (floorPlus kR kL) ≤ t (rightIndex kL j) →
      t (floorPlus kR kL) ≤ t (rightIndex kL i) := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact hj
    by_contra hi
    let r := t (floorPlus kR kL) - 1
    have ht : t (topIndex kR kL) ≤ r := by dsimp [r]; omega
    have hri : t (rightIndex kL i) ≤ r := by dsimp [r]; omega
    have hrp : r < t (floorPlus kR kL) := by dsimp [r]; omega
    have h := (hprefix r (floorPlus kR kL) (rightIndex kL i)
      (rightIndex kL j) (topIndex kR kL)
      (by change 1 < i.val + 2; omega)
      (by change i.val + 2 < j.val + 2; exact Nat.add_lt_add_right hij _)
      (by change j.val + 2 < kR + 2; omega)).2
    apply h
    simp only [completedPrefix, mem_ofPred_eq]
    exact ⟨by omega, hri, by omega, ht⟩
  have hdL : ∀ i j : Fin kL, i ≤ j →
      t (floorMinus kR kL) < t (leftIndex kR j) →
      t (floorMinus kR kL) < t (leftIndex kR i) := by
    intro i j hij hj
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact hj
    by_contra hi
    have h := (hprefix (t (floorMinus kR kL))
      (floorMinus kR kL) (floorPlus kR kL) (leftIndex kR i) (leftIndex kR j)
      (by change (0 : ℕ) < 1; omega)
      (by change 1 < kR + 3 + i.val; omega)
      (by change kR + 3 + i.val < kR + 3 + j.val; exact Nat.add_lt_add_left hij _)).1
    apply h
    simp only [completedPrefix, mem_ofPred_eq]
    exact ⟨le_rfl, by omega, by omega, by omega⟩
  obtain ⟨p, hp, hsp⟩ := exists_initial_segment _ hdR
  obtain ⟨q, hq, hsq⟩ := exists_initial_segment _ hdL
  exact ⟨p, q, hp, hq, hsp, hsq⟩

theorem IsBoundaryInterval.ordConnected_of_zero_not_mem {n : ℕ} {S : Set (Fin (n + 1))}
    (hS : IsBoundaryInterval S) (hzero : (0 : Fin (n + 1)) ∉ S) :
    Set.OrdConnected S := by
  constructor
  intro a ha c hc b hb
  by_contra hn
  have hza : (0 : Fin (n + 1)) < a := by
    have : a ≠ 0 := fun he => hzero (he ▸ ha)
    exact lt_of_le_of_ne (Fin.zero_le a) this.symm
  have hab : a < b := lt_of_le_of_ne hb.1 (by intro he; exact hn (he ▸ ha))
  have hbc : b < c := lt_of_le_of_ne hb.2 (by intro he; exact hn (he.symm ▸ hc))
  exact (hS 0 a b c hza hab hbc).2 ⟨hzero, ha, hn, hc⟩

private theorem exists_interval_endpoints {n : ℕ} {S : Set (Fin n)}
    (hne : S.Nonempty) (hS : Set.OrdConnected S) :
    ∃ a b : Fin n, a ∈ S ∧ b ∈ S ∧ S = Set.Icc a b := by
  classical
  let F := S.toFinite.toFinset
  have hF : ∀ x, x ∈ F ↔ x ∈ S := fun x => Set.Finite.mem_toFinset _
  have hFn : F.Nonempty := by obtain ⟨x, hx⟩ := hne; exact ⟨x, (hF x).mpr hx⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image F id hFn
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image F id hFn
  refine ⟨a, b, (hF a).mp ha, (hF b).mp hb, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact ⟨hmin x ((hF x).mpr hx), hmax x ((hF x).mpr hx)⟩
  · exact hS.out ((hF a).mp ha) ((hF b).mp hb)

theorem contactIndex_cases {kR kL : ℕ} (x : ContactIndex kR kL) :
    x = floorMinus kR kL ∨ x = floorPlus kR kL ∨
      (∃ i : Fin kR, x = rightIndex kL i) ∨ x = topIndex kR kL ∨
      (∃ j : Fin kL, x = leftIndex kR j) := by
  by_cases h0 : x.val = 0
  · exact Or.inl (Fin.ext h0)
  by_cases h1 : x.val = 1
  · exact Or.inr (Or.inl (Fin.ext h1))
  by_cases hR : x.val < kR + 2
  · exact Or.inr (Or.inr (Or.inl ⟨⟨x.val - 2, by omega⟩, Fin.ext (by
      simp only [rightIndex]; omega)⟩))
  by_cases hT : x.val = kR + 2
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hT))))
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨x.val - (kR + 3), by omega⟩,
    Fin.ext (by simp only [leftIndex]; omega)⟩)))

def FourFamily (kR kL pLo pHi qLo qHi : ℕ) (S : Set (ContactIndex kR kL)) : Prop :=
  (∃ a b : ℕ, qLo ≤ a ∧ a ≤ b ∧ b ≤ kL ∧
    S = {x | kR + 3 + a ≤ x.val ∧ x.val < kR + 3 + b}) ∨
  (∃ j : ℕ, j ≤ qHi ∧ S = {x | x.val = 0 ∨ kR + 3 + j ≤ x.val}) ∨
  (∃ s : ℕ, pLo ≤ s ∧ s ≤ kR ∧ S = {x | x.val = 1 ∨ 2 ≤ x.val ∧ x.val < 2 + s}) ∨
  (∃ a b : ℕ, a ≤ b ∧ b ≤ pHi ∧
    S = {x | 2 + a ≤ x.val ∧ x.val < 2 + b})

theorem completedPrefix_four_families {kR kL : ℕ} (t : ContactIndex kR kL → ℕ)
    (hprefix : ∀ r, IsBoundaryInterval (completedPrefix t r))
    (hminus : t (floorMinus kR kL) < t (topIndex kR kL))
    (hplus : t (topIndex kR kL) < t (floorPlus kR kL))
    {p q pLo pHi qLo qHi : ℕ} (hp : p ≤ kR) (_hq : q ≤ kL)
    (hpLo : pLo ≤ p) (hpHi : p ≤ pHi) (hqLo : qLo ≤ q) (hqHi : q ≤ qHi)
    (hsplitR : ∀ i : Fin kR, i.val < p ↔ t (floorPlus kR kL) ≤ t (rightIndex kL i))
    (hsplitL : ∀ j : Fin kL, j.val < q ↔ t (floorMinus kR kL) < t (leftIndex kR j))
    (r : ℕ) (hne : (completedPrefix t r).Nonempty)
    (hproper : (completedPrefix t r)ᶜ.Nonempty) :
    FourFamily kR kL pLo pHi qLo qHi (completedPrefix t r) ∨
      FourFamily kR kL pLo pHi qLo qHi (completedPrefix t r)ᶜ := by
  classical
  obtain ⟨hR, hL⟩ := contact_rank_bounds t hprefix hminus hplus
  let S := completedPrefix t r
  have hm (x : ContactIndex kR kL) : x ∈ S ↔ t x ≤ r := Iff.rfl
  have hcm (x : ContactIndex kR kL) : x ∈ Sᶜ ↔ r < t x := by
    simp only [S, completedPrefix, mem_compl_iff, mem_ofPred_eq, not_le]
  by_cases hstage1 : r < t (floorMinus kR kL)
  · have hzero : (0 : ContactIndex kR kL) ∉ S := by
      change ¬t (floorMinus kR kL) ≤ r
      omega
    obtain ⟨a, b, ha, hb, hEq⟩ :=
      exists_interval_endpoints hne ((hprefix r).ordConnected_of_zero_not_mem hzero)
    have hleft (x : ContactIndex kR kL) (hx : x ∈ S) :
        kR + 3 + qLo ≤ x.val := by
      have ht := (hm x).mp hx
      rcases contactIndex_cases x with he | he | ⟨i, he⟩ | he | ⟨j, he⟩
      · subst x; omega
      · subst x; omega
      · subst x; have := hR i; omega
      · subst x; omega
      · subst x
        have hj : q ≤ j.val := by
          by_contra hn
          have := (hsplitL j).mp (by omega)
          omega
        simp only [leftIndex]
        omega
    have ha' := hleft a ha
    have hb' := hleft b hb
    have hab : a.val ≤ b.val := by
      have : a ∈ Set.Icc a b := hEq ▸ ha
      exact this.2
    refine Or.inl (Or.inl ⟨a.val - (kR + 3), b.val - (kR + 3) + 1,
      by omega, by omega, by omega, ?_⟩)
    rw [hEq]
    ext x
    simp only [mem_Icc, Fin.le_def, mem_ofPred_eq]
    omega
  · have hrminus : t (floorMinus kR kL) ≤ r := by omega
    have hzero : (0 : ContactIndex kR kL) ∉ Sᶜ := by
      change ¬¬t (floorMinus kR kL) ≤ r
      exact not_not.mpr hrminus
    obtain ⟨a, b, ha, hb, hEq⟩ := exists_interval_endpoints hproper
      ((hprefix r).compl.ordConnected_of_zero_not_mem hzero)
    have hab : a.val ≤ b.val := by
      have : a ∈ Set.Icc a b := hEq ▸ ha
      exact this.2
    have haPos : 0 < a.val := by
      by_contra hn
      have he : a = (0 : ContactIndex kR kL) := by
        apply Fin.ext
        change a.val = 0
        omega
      exact hzero (he ▸ ha)
    by_cases hstage2 : r < t (topIndex kR kL)
    · have h1 : floorPlus kR kL ∈ Sᶜ := (hcm _).mpr (by omega)
      have ht : topIndex kR kL ∈ Sᶜ := (hcm _).mpr hstage2
      have ha1 : a.val = 1 := by
        have hh : floorPlus kR kL ∈ Set.Icc a b := hEq ▸ h1
        have : a.val ≤ 1 := hh.1
        omega
      have hbTop : kR + 2 ≤ b.val := by
        have hh : topIndex kR kL ∈ Set.Icc a b := hEq ▸ ht
        exact hh.2
      have hbq : b.val - (kR + 2) ≤ q := by
        by_contra hn
        let j : Fin kL := ⟨b.val - (kR + 3), by omega⟩
        have he : leftIndex kR j = b := Fin.ext (by simp [leftIndex, j]; omega)
        have hj : ¬j.val < q := by dsimp [j]; omega
        have htj : t (leftIndex kR j) ≤ t (floorMinus kR kL) := by
          have := (hsplitL j).not.mp hj
          omega
        have htb := (hcm b).mp hb
        rw [he] at htj
        omega
      refine Or.inl (Or.inr (Or.inl ⟨b.val - (kR + 2), by omega, ?_⟩))
      have hs : completedPrefix t r = (Set.Icc a b)ᶜ := by
        rw [← hEq]
        simp
      rw [hs]
      ext x
      simp only [mem_compl_iff, mem_Icc, Fin.le_def, mem_ofPred_eq]
      omega
    · have hrtop : t (topIndex kR kL) ≤ r := by omega
      by_cases hstage3 : r < t (floorPlus kR kL)
      · have h1 : floorPlus kR kL ∈ Sᶜ := (hcm _).mpr hstage3
        have ha1 : a.val = 1 := by
          have hh : floorPlus kR kL ∈ Set.Icc a b := hEq ▸ h1
          have : a.val ≤ 1 := hh.1
          omega
        have hbTop : b.val < kR + 2 := by
          have ht := (hcm b).mp hb
          rcases contactIndex_cases b with he | he | ⟨i, he⟩ | he | ⟨j, he⟩
          · subst b; omega
          · subst b; change 1 < kR + 2; omega
          · subst b; change i.val + 2 < kR + 2; omega
          · subst b; omega
          · subst b; have := hL j; omega
        have hpb : p ≤ b.val - 1 := by
          by_contra hn
          let i : Fin kR := ⟨b.val - 1, by omega⟩
          have hit := (hsplitR i).mp (by dsimp [i]; omega)
          have him : rightIndex kL i ∈ Sᶜ := (hcm _).mpr (by omega)
          have hh : rightIndex kL i ∈ Set.Icc a b := hEq ▸ him
          have := hh.2
          simp only [Fin.le_def, rightIndex, i] at this
          omega
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨b.val - 1, by omega, by omega, ?_⟩)))
        rw [hEq]
        ext x
        simp only [mem_Icc, Fin.le_def, mem_ofPred_eq]
        omega
      · have hrplus : t (floorPlus kR kL) ≤ r := by omega
        have hright (x : ContactIndex kR kL) (hx : x ∈ Sᶜ) :
            2 ≤ x.val ∧ x.val < 2 + p := by
          have ht := (hcm x).mp hx
          rcases contactIndex_cases x with he | he | ⟨i, he⟩ | he | ⟨j, he⟩
          · subst x; omega
          · subst x; omega
          · subst x
            have hi := (hsplitR i).mpr (by omega)
            simp only [rightIndex]
            omega
          · subst x; omega
          · subst x; have := hL j; omega
        have ha' := hright a ha
        have hb' := hright b hb
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a.val - 2, b.val - 1,
          by omega, by omega, ?_⟩)))
        rw [hEq]
        ext x
        simp only [mem_Icc, Fin.le_def, mem_ofPred_eq]
        omega

theorem turn_pos_of_radial_order {Q : Set Plane} (hQ : Convex ℝ Q)
    {a b c d : Plane} (ha : a ∈ Q) (hb : b ∈ Q)
    (hc : c ∈ extremePoints ℝ Q) (hd : d ∈ Q)
    (hbc : 0 < turn a b c) (hcd : 0 < turn a c d) (hbd : 0 < turn a b d) :
    0 < turn b c d := by
  by_contra h
  have hle : turn b c d ≤ 0 := le_of_not_gt h
  let D := turn a b d
  let β := turn a c d / D
  let γ := turn a b c / D
  have hD : 0 < D := hbd
  have hβ : 0 ≤ β := (div_pos hcd hD).le
  have hγ : 0 ≤ γ := (div_pos hbc hD).le
  have hid : turn b c d = turn a c d + turn a b c - D := by
    simp only [D, turn, cross_apply, Complex.sub_re, Complex.sub_im]; ring
  have hs : β + γ ≤ 1 := by
    dsimp [β, γ]
    rw [← add_div, div_le_one hD]
    linarith
  have hrep : (1 - β - γ) • a + β • b + γ • d = c := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul, β, γ]
    all_goals
      field_simp [ne_of_gt hD]
      simp only [D, turn, cross_apply, Complex.sub_re, Complex.sub_im]
      ring
  have hca : c ≠ a := by
    intro he
    have hz : turn a b c = 0 := by rw [he]; simp [turn, cross_apply]
    linarith
  have hcb : c ≠ b := by
    intro he
    have hz : turn a b c = 0 := by rw [he]; simp [turn, cross_apply, mul_comm]
    linarith
  have hcd' : c ≠ d := by
    intro he
    have hz : turn a c d = 0 := by rw [he]; simp [turn, cross_apply, mul_comm]
    linarith
  have hremove := (hQ.mem_extremePoints_iff_convex_sdiff.mp hc).2
  let w : Fin 3 → ℝ := ![1 - β - γ, β, γ]
  let z : Fin 3 → Plane := ![a, b, d]
  have hm : (∑ i : Fin 3, w i • z i) ∈ Q \ {c} := by
    apply hremove.sum_mem
    · intro i _; fin_cases i <;> simp [w] <;> linarith
    · simp [w, Fin.sum_univ_succ]
    · intro i _; fin_cases i <;> simp [z, ha, hb, hd, Ne.symm hca, Ne.symm hcb, Ne.symm hcd']
  have he : (∑ i : Fin 3, w i • z i) = c := by
    simpa [w, z, Fin.sum_univ_succ, add_assoc] using hrep
  rw [he] at hm
  exact hm.2 rfl

private structure KeyIndex (n : ℕ) where
  index : Fin n
  deriving Fintype

theorem exists_sorted_permutation {n : ℕ} {α : Type*} [LinearOrder α]
    (key : Fin n → α) (hinj : Function.Injective key) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (key ∘ e) := by
  let : LinearOrder (KeyIndex n) :=
    LinearOrder.lift' (fun i => key i.index) (fun ⟨i⟩ ⟨j⟩ h => congrArg KeyIndex.mk (hinj h))
  let q : KeyIndex n ≃ Fin n := ⟨KeyIndex.index, KeyIndex.mk, by intro x; rfl, by intro x; rfl⟩
  let e := Fintype.orderIsoFinOfCardEq (KeyIndex n)
    (by simpa using Fintype.card_congr q)
  let σ : Equiv.Perm (Fin n) := e.toEquiv.trans q
  refine ⟨σ, ?_⟩
  intro i j h
  change key (e i).index < key (e j).index
  have hh : e i < e j := e.lt_iff_lt.mpr h
  exact hh

theorem alternating_segments_intersect {n : ℕ} (v : Fin n → Plane)
    (hex : ∀ i, v i ∈ extremePoints ℝ (convexHull ℝ (Set.range v)))
    (hturn : ∀ a b c, a < b → b < c → 0 < turn (v a) (v b) (v c))
    {a b c d : Fin n} (halt : alternatingChords a.val b.val c.val d.val) :
    (segment ℝ (v a) (v b) ∩ segment ℝ (v c) (v d)).Nonempty := by
  have cyc (i j k : Fin n) (h : i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j) :
      0 < turn (v i) (v j) (v k) := by
    rcases h with h | h | h
    · exact hturn _ _ _ h.1 h.2
    · rw [turn_rotate]; exact hturn _ _ _ h.1 h.2
    · rw [turn_rotate, turn_rotate]; exact hturn _ _ _ h.1 h.2
  have orient (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (0 < turn (v i) (v j) (v k) ↔
        (i.val < j.val ∧ j.val < k.val ∨ j.val < k.val ∧ k.val < i.val ∨
          k.val < i.val ∧ i.val < j.val)) := by
    constructor
    · intro ht
      by_contra h
      have h' : j < i ∧ i < k ∨ i < k ∧ k < j ∨ k < j ∧ j < i := by
        simp only [Ne, Fin.ext_iff] at hij hik hjk
        change (j.val < i.val ∧ i.val < k.val ∨ i.val < k.val ∧ k.val < j.val ∨
          k.val < j.val ∧ j.val < i.val)
        omega
      have hh := cyc j i k h'
      rw [turn_swap] at hh
      linarith
    · exact cyc i j k
  have hn : a ≠ b ∧ c ≠ d := by
    unfold alternatingChords betweenIndices at halt
    constructor <;> intro h <;> subst_vars <;> omega
  have ho : (0 < turn (v a) (v b) (v c) ∧ turn (v a) (v b) (v d) < 0) ∨
      (turn (v a) (v b) (v c) < 0 ∧ 0 < turn (v a) (v b) (v d)) := by
    have hac : a ≠ c := fun h => halt.2.1 (congrArg Fin.val h)
    have had : a ≠ d := fun h => halt.2.2.1 (congrArg Fin.val h)
    have hbc : b ≠ c := fun h => halt.2.2.2.1 (congrArg Fin.val h)
    have hbd : b ≠ d := fun h => halt.2.2.2.2 (congrArg Fin.val h)
    have h₁ := orient a b c hn.1 hac hbc
    have h₂ := orient a b d hn.1 had hbd
    have h₃ := orient b a c hn.1.symm hbc hac
    have h₄ := orient b a d hn.1.symm hbd had
    rw [turn_swap] at h₃ h₄
    have hal := halt
    unfold alternatingChords betweenIndices at hal
    by_cases h : 0 < turn (v a) (v b) (v c)
    · left; refine ⟨h, ?_⟩
      have : 0 < -turn (v a) (v b) (v d) := h₄.mpr (by
        have := h₁.mp h; omega)
      linarith
    · right
      have hh : 0 < -turn (v a) (v b) (v c) := h₃.mpr (by
        have := mt h₁.mpr h; omega)
      refine ⟨by linarith, h₂.mpr ?_⟩
      have := h₃.mp hh
      omega
  rcases ho with h | h
  · have hh := segments_intersect_of_opposite_turns (convex_convexHull ℝ _) (hex a) (hex b)
      (hex d).1 (hex c).1 h.2 h.1
    simpa only [segment_symm ℝ (v d) (v c)] using hh
  · exact segments_intersect_of_opposite_turns (convex_convexHull ℝ _) (hex a) (hex b)
      (hex c).1 (hex d).1 h.1 h.2

end MoserWorm.UpperBound
end
end FinPathOrder

section FinNormalForm
noncomputable section


open Set


namespace MoserWorm.UpperBound

def supportProjection (θ : ℝ) (z : Plane) : ℝ :=
  Real.cos θ * z.re + Real.sin θ * z.im

def IsUpperContact {n : ℕ} (v : Fin n → Plane) (θ : ℝ) (i : Fin n) : Prop :=
  ∀ j, supportProjection θ (v j) ≤ supportProjection θ (v i)

def IsLowerContact {n : ℕ} (v : Fin n → Plane) (θ : ℝ) (i : Fin n) : Prop :=
  ∀ j, supportProjection θ (v i) ≤ supportProjection θ (v j)

theorem supportProjection_add_pi (θ : ℝ) (z : Plane) :
    supportProjection (θ + Real.pi) z = -supportProjection θ z := by
  simp [supportProjection, Real.cos_add_pi, Real.sin_add_pi]
  ring

theorem IsUpperContact.add_pi {n : ℕ} {v : Fin n → Plane} {θ : ℝ} {i : Fin n}
    (h : IsUpperContact v θ i) : IsLowerContact v (θ + Real.pi) i := by
  intro j
  simpa only [supportProjection_add_pi, neg_le_neg_iff] using h j

theorem IsLowerContact.add_pi {n : ℕ} {v : Fin n → Plane} {θ : ℝ} {i : Fin n}
    (h : IsLowerContact v θ i) : IsUpperContact v (θ + Real.pi) i := by
  intro j
  simpa only [supportProjection_add_pi, neg_le_neg_iff] using h j

private def upperFirst {n : ℕ} (v : Fin n → Plane) (rank : Fin n → ℕ) :
    Set ℝ :=
  {θ | ∃ i j, IsUpperContact v θ i ∧ IsLowerContact v θ j ∧ rank i < rank j}

private theorem upperFirst_closed {n : ℕ} (v : Fin n → Plane) (rank : Fin n → ℕ) :
    IsClosed (upperFirst v rank) := by
  have hu (i : Fin n) : IsClosed {θ | IsUpperContact v θ i} := by
    simp only [IsUpperContact, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by unfold supportProjection; fun_prop)
      (by unfold supportProjection; fun_prop)
  have hl (j : Fin n) : IsClosed {θ | IsLowerContact v θ j} := by
    simp only [IsLowerContact, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by unfold supportProjection; fun_prop)
      (by unfold supportProjection; fun_prop)
  have he : upperFirst v rank =
      ⋃ i : Fin n, ⋃ j : Fin n,
        ({θ | IsUpperContact v θ i} ∩ {θ | IsLowerContact v θ j}) ∩
          {θ : ℝ | rank i < rank j} := by
    ext θ
    simp only [upperFirst, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    aesop
  rw [he]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  exact ((hu i).inter (hl j)).inter (isClosed_const)

theorem exists_bracketing_supports_of_positive_width {n : ℕ}
    (v : Fin n → Plane) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hwidth : ∀ θ : ℝ, ∃ i j, supportProjection θ (v i) < supportProjection θ (v j)) :
    ∃ θ : ℝ, ∃ a b c : Fin n,
      IsLowerContact v θ a ∧ IsLowerContact v θ b ∧ IsUpperContact v θ c ∧
      rank a < rank c ∧ rank c < rank b ∧
      supportProjection θ (v a) < supportProjection θ (v c) := by
  classical
  obtain ⟨i₀, j₀, _⟩ := hwidth 0
  let : Nonempty (Fin n) := ⟨i₀⟩
  have hneq {θ : ℝ} {i j : Fin n} (hi : IsUpperContact v θ i)
      (hj : IsLowerContact v θ j) : rank i ≠ rank j := by
    intro he
    have hij := hrank he
    obtain ⟨a, b, hab⟩ := hwidth θ
    have := hi b
    have := hj a
    subst j
    linarith
  let A := upperFirst v rank
  let B : Set ℝ := {θ | ∃ i j,
    IsUpperContact v θ i ∧ IsLowerContact v θ j ∧ rank j < rank i}
  have hA : IsClosed A := upperFirst_closed v rank
  have hB : IsClosed B := by
    have he : B = (fun θ : ℝ => θ + Real.pi) ⁻¹' A := by
      ext θ
      simp only [B, A, upperFirst, mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨i, j, hi, hj, hji⟩
        exact ⟨j, i, hj.add_pi, hi.add_pi, hji⟩
      · rintro ⟨i, j, hi, hj, hij⟩
        refine ⟨j, i, ?_, ?_, hij⟩
        · intro k
          simpa only [supportProjection_add_pi, neg_le_neg_iff] using hj k
        · intro k
          simpa only [supportProjection_add_pi, neg_le_neg_iff] using hi k
    rw [he]
    exact hA.preimage (by fun_prop)
  have hcover : ∀ θ : ℝ, θ ∈ A ∨ θ ∈ B := by
    intro θ
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => supportProjection θ (v i)) Finset.univ_nonempty
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
      (fun j => supportProjection θ (v j)) Finset.univ_nonempty
    have htop : IsUpperContact v θ i := fun k => hi k (Finset.mem_univ k)
    have hbot : IsLowerContact v θ j := fun k => hj k (Finset.mem_univ k)
    rcases lt_or_gt_of_ne (hneq htop hbot) with hij | hji
    · exact Or.inl ⟨i, j, htop, hbot, hij⟩
    · exact Or.inr ⟨i, j, htop, hbot, hji⟩
  have hAB : A.Nonempty ∧ B.Nonempty := by
    rcases hcover 0 with ⟨i, j, hi, hj, hij⟩ | ⟨i, j, hi, hj, hji⟩
    · exact ⟨⟨0, i, j, hi, hj, hij⟩,
        ⟨0 + Real.pi, j, i, hj.add_pi, hi.add_pi, hij⟩⟩
    · exact ⟨⟨0 + Real.pi, j, i, hj.add_pi, hi.add_pi, hji⟩,
        ⟨0, i, j, hi, hj, hji⟩⟩
  have hmeet : (A ∩ B).Nonempty := by
    by_contra hn
    have hd : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
    have hsplit := (isPreconnected_iff_subset_of_fully_disjoint_closed
      (s := (Set.univ : Set ℝ)) isClosed_univ).mp isPreconnected_univ A B hA hB
      (fun θ _ => hcover θ) hd
    rcases hsplit with hall | hall
    · obtain ⟨θ, hθ⟩ := hAB.2
      exact Set.disjoint_left.mp hd (hall (mem_univ θ)) hθ
    · obtain ⟨θ, hθ⟩ := hAB.1
      exact Set.disjoint_left.mp hd hθ (hall (mem_univ θ))
  obtain ⟨θ, ⟨i, j, hi, hj, hij⟩, ⟨k, l, hk, hl, hlk⟩⟩ := hmeet
  have hstrict {ψ : ℝ} {a c : Fin n} (ha : IsLowerContact v ψ a)
      (hc : IsUpperContact v ψ c) :
      supportProjection ψ (v a) < supportProjection ψ (v c) := by
    obtain ⟨s, t, hst⟩ := hwidth ψ
    exact lt_of_le_of_lt (ha s) (lt_of_lt_of_le hst (hc t))
  rcases lt_or_gt_of_ne (hneq hi hl) with hil | hli
  · exact ⟨θ + Real.pi, i, k, l, hi.add_pi, hk.add_pi, hl.add_pi,
      hil, hlk, hstrict hi.add_pi hl.add_pi⟩
  · exact ⟨θ, l, j, i, hl, hj, hi, hli, hij, hstrict hl hi⟩

theorem collinear_of_constant_projection {S : Set Plane} (θ : ℝ) (c : ℝ)
    (h : ∀ z ∈ S, supportProjection θ z = c) : Collinear ℝ S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact collinear_empty ℝ Plane
  rw [collinear_iff_of_mem hz₀]
  refine ⟨⟨-Real.sin θ, Real.cos θ⟩, ?_⟩
  intro z hz
  let dx := z.re - z₀.re
  let dy := z.im - z₀.im
  have hp : Real.cos θ * dx + Real.sin θ * dy = 0 := by
    have h₁ := h z hz
    have h₂ := h z₀ hz₀
    dsimp [supportProjection] at h₁ h₂
    dsimp [dx, dy]
    linarith
  let r := Real.cos θ * dy - Real.sin θ * dx
  have hu := Real.cos_sq_add_sin_sq θ
  have hrx : r * (-Real.sin θ) = dx := by
    dsimp [r]
    linear_combination -(Real.cos θ) * hp + dx * hu
  have hry : r * Real.cos θ = dy := by
    dsimp [r]
    linear_combination -(Real.sin θ) * hp + dy * hu
  refine ⟨r, ?_⟩
  change z = r • (⟨-Real.sin θ, Real.cos θ⟩ : Plane) + z₀
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    rw [hrx]
    dsimp [dx]
    ring
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    rw [hry]
    dsimp [dy]
    ring

theorem positive_width_of_not_collinear {n : ℕ} (v : Fin n → Plane)
    (hnc : ¬ Collinear ℝ (Set.range v)) (θ : ℝ) :
    ∃ i j, supportProjection θ (v i) < supportProjection θ (v j) := by
  classical
  by_contra! h
  apply hnc
  rcases (Set.range v).eq_empty_or_nonempty with he | ⟨z, i₀, rfl⟩
  · rw [he]
    exact collinear_empty ℝ Plane
  · apply collinear_of_constant_projection θ (supportProjection θ (v i₀))
    rintro z ⟨i, rfl⟩
    exact le_antisymm (h i₀ i) (h i i₀)

theorem exists_bracketing_supports {n : ℕ} (v : Fin n → Plane)
    (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hnc : ¬ Collinear ℝ (Set.range v)) :
    ∃ θ : ℝ, ∃ a b c : Fin n,
      IsLowerContact v θ a ∧ IsLowerContact v θ b ∧ IsUpperContact v θ c ∧
      rank a < rank c ∧ rank c < rank b ∧
      supportProjection θ (v a) < supportProjection θ (v c) :=
  exists_bracketing_supports_of_positive_width v rank hrank
    (positive_width_of_not_collinear v hnc)

def supportRotation (θ : ℝ) : Plane ≃ᵢ Plane :=
  (rotation (Circle.exp (Real.pi / 2 - θ))).toIsometryEquiv

theorem supportRotation_im (θ : ℝ) (z : Plane) :
    (supportRotation θ z).im = supportProjection θ z := by
  change ((Circle.exp (Real.pi / 2 - θ) : ℂ) * z).im = _
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [supportProjection, Complex.mul_im, Real.cos_sub, Real.sin_sub]
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.ofReal_re]
  ring

def verticalReflection : Plane ≃ᵢ Plane :=
  (Complex.conjLIE.trans (LinearIsometryEquiv.neg ℝ)).toIsometryEquiv

theorem verticalReflection_re (z : Plane) : (verticalReflection z).re = -z.re := by
  change (-((starRingEnd ℂ) z)).re = -z.re
  simp

theorem verticalReflection_im (z : Plane) : (verticalReflection z).im = z.im := by
  change (-((starRingEnd ℂ) z)).im = z.im
  simp

theorem normal_form_exists {n : ℕ} (v : Fin n → Plane)
    (hv : Function.Injective v) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hnc : ¬ Collinear ℝ (Set.range v)) :
    ∃ g : Plane ≃ᵢ Plane, ∃ a b c : Fin n,
      rank a < rank c ∧ rank c < rank b ∧
      (g (v a)).im = 0 ∧ (g (v b)).im = 0 ∧
      (g (v a)).re < (g (v b)).re ∧
      0 < (g (v c)).im ∧
      (∀ i, 0 ≤ (g (v i)).im ∧ (g (v i)).im ≤ (g (v c)).im) := by
  obtain ⟨θ, a, b, c, ha, hb, hc, hac, hcb, hheight⟩ :=
    exists_bracketing_supports v rank hrank hnc
  let g₀ := (supportRotation θ).trans
    (IsometryEquiv.addRight (-(supportRotation θ (v a))))
  have him (i : Fin n) :
      (g₀ (v i)).im = supportProjection θ (v i) - supportProjection θ (v a) := by
    change (supportRotation θ (v i) + -(supportRotation θ (v a))).im = _
    simp only [Complex.add_im, Complex.neg_im, supportRotation_im, sub_eq_add_neg]
  have hia : (g₀ (v a)).im = 0 := by rw [him]; ring
  have hib : (g₀ (v b)).im = 0 := by
    rw [him]
    have he : supportProjection θ (v b) = supportProjection θ (v a) :=
      le_antisymm (hb a) (ha b)
    rw [he, sub_self]
  have hic : 0 < (g₀ (v c)).im := by rw [him]; linarith
  have hbounds (i : Fin n) :
      0 ≤ (g₀ (v i)).im ∧ (g₀ (v i)).im ≤ (g₀ (v c)).im := by
    rw [him, him]
    constructor
    · exact sub_nonneg.mpr (ha i)
    · exact sub_le_sub_right (hc i) _
  have hne : (g₀ (v a)).re ≠ (g₀ (v b)).re := by
    intro he
    have hp : g₀ (v a) = g₀ (v b) := Complex.ext he (hia.trans hib.symm)
    have hab := hv (g₀.injective hp)
    subst b
    omega
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨g₀, a, b, c, hac, hcb, hia, hib, hab, hic, hbounds⟩
  · refine ⟨g₀.trans verticalReflection, a, b, c, hac, hcb, ?_, ?_, ?_, ?_, ?_⟩
    · change (verticalReflection (g₀ (v a))).im = 0
      rw [verticalReflection_im, hia]
    · change (verticalReflection (g₀ (v b))).im = 0
      rw [verticalReflection_im, hib]
    · change (verticalReflection (g₀ (v a))).re <
        (verticalReflection (g₀ (v b))).re
      rw [verticalReflection_re, verticalReflection_re]
      linarith
    · change 0 < (verticalReflection (g₀ (v c))).im
      rw [verticalReflection_im]
      exact hic
    · intro i
      change 0 ≤ (verticalReflection (g₀ (v i))).im ∧
        (verticalReflection (g₀ (v i))).im ≤ (verticalReflection (g₀ (v c))).im
      simp only [verticalReflection_im]
      exact hbounds i

theorem normal_form_exists_rigid {n : ℕ} (v : Fin n → Plane)
    (hv : Function.Injective v) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hnc : ¬ Collinear ℝ (Set.range v)) :
    ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ ∃ a b c : Fin n,
      ((rank a < rank c ∧ rank c < rank b) ∨ (rank b < rank c ∧ rank c < rank a)) ∧
      (g (v a)).im = 0 ∧ (g (v b)).im = 0 ∧
      (g (v a)).re < (g (v b)).re ∧
      0 < (g (v c)).im ∧
      (∀ i, 0 ≤ (g (v i)).im ∧ (g (v i)).im ≤ (g (v c)).im) := by
  obtain ⟨θ, a, b, c, ha, hb, hc, hac, hcb, hheight⟩ :=
    exists_bracketing_supports v rank hrank hnc
  let g₀ := (supportRotation θ).trans
    (IsometryEquiv.addRight (-(supportRotation θ (v a))))
  have hg₀ : IsRigidMotion g₀ :=
    (isRigidMotion_rotation (Circle.exp (Real.pi / 2 - θ))).trans (isRigidMotion_addRight _)
  have him (i : Fin n) :
      (g₀ (v i)).im = supportProjection θ (v i) - supportProjection θ (v a) := by
    change (supportRotation θ (v i) + -(supportRotation θ (v a))).im = _
    simp only [Complex.add_im, Complex.neg_im, supportRotation_im, sub_eq_add_neg]
  have hia : (g₀ (v a)).im = 0 := by rw [him]; ring
  have hib : (g₀ (v b)).im = 0 := by
    rw [him]
    have he : supportProjection θ (v b) = supportProjection θ (v a) :=
      le_antisymm (hb a) (ha b)
    rw [he, sub_self]
  have hic : 0 < (g₀ (v c)).im := by rw [him]; linarith
  have hbounds (i : Fin n) :
      0 ≤ (g₀ (v i)).im ∧ (g₀ (v i)).im ≤ (g₀ (v c)).im := by
    rw [him, him]
    constructor
    · exact sub_nonneg.mpr (ha i)
    · exact sub_le_sub_right (hc i) _
  have hne : (g₀ (v a)).re ≠ (g₀ (v b)).re := by
    intro he
    have hp : g₀ (v a) = g₀ (v b) := Complex.ext he (hia.trans hib.symm)
    have hab := hv (g₀.injective hp)
    subst b
    omega
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact ⟨g₀, hg₀, a, b, c, Or.inl ⟨hac, hcb⟩, hia, hib, hab, hic, hbounds⟩
  · exact ⟨g₀, hg₀, b, a, c, Or.inr ⟨hac, hcb⟩, hib, hia, hba, hic, hbounds⟩

theorem collinear_affine_image {S : Set Plane} (hS : Collinear ℝ S)
    (f : Plane →ᵃ[ℝ] Plane) : Collinear ℝ (f '' S) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hS ⊢
  obtain ⟨p, v, hp⟩ := hS
  refine ⟨f p, f.linear v, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr⟩ := hp x hx
  refine ⟨r, ?_⟩
  rw [hr, f.map_vadd, map_smul]

theorem normal_form_exists_extreme {n : ℕ} (v : Fin n → Plane)
    (hv : Function.Injective v) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hnc : ¬ Collinear ℝ (Set.range v))
    (hex : ∀ i, v i ∈ extremePoints ℝ (convexHull ℝ (Set.range v))) :
    ∃ g : Plane ≃ᵢ Plane, ∃ a b c : Fin n,
      rank a < rank c ∧ rank c < rank b ∧
      (g (v a)).im = 0 ∧ (g (v b)).im = 0 ∧
      (g (v a)).re < (g (v b)).re ∧
      0 < (g (v c)).im ∧
      (∀ i, 0 ≤ (g (v i)).im ∧ (g (v i)).im ≤ (g (v c)).im) ∧
      (∀ i, (g (v i)).im = 0 ↔ i = a ∨ i = b) := by
  obtain ⟨g, a, b, c, hac, hcb, ha, hb, hab, hc, hbounds⟩ :=
    normal_form_exists v hv rank hrank hnc
  let S : Set Plane := {z | z ∈ Set.range v ∧ (g z).im = 0}
  have hcolg : Collinear ℝ (g '' S) := by
    apply collinear_of_constant_projection (Real.pi / 2) 0
    rintro _ ⟨z, hz, rfl⟩
    simpa only [supportProjection, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_mul, one_mul, zero_add] using hz.2
  have hcol : Collinear ℝ S := by
    have h := collinear_affine_image hcolg
      g.symm.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    change Collinear ℝ (g.symm '' (g '' S)) at h
    simpa only [Set.image_image, Function.comp_def, g.symm_apply_apply, Set.image_id'] using h
  have hS : S ⊆ extremePoints ℝ (convexHull ℝ (Set.range v)) := by
    rintro z ⟨⟨i, rfl⟩, _⟩
    exact hex i
  have hva : v a ∈ S := ⟨mem_range_self a, ha⟩
  have hvb : v b ∈ S := ⟨mem_range_self b, hb⟩
  have hvab : v a ≠ v b := by
    intro he
    have := hv he
    subst b
    omega
  have hsub := collinear_extreme_subset_pair hS hcol hva hvb hvab
  refine ⟨g, a, b, c, hac, hcb, ha, hb, hab, hc, hbounds, ?_⟩
  intro i
  constructor
  · intro hi
    rcases hsub ⟨mem_range_self i, hi⟩ with hi | hi
    · exact Or.inl (hv hi)
    · exact Or.inr (hv hi)
  · rintro (rfl | rfl) <;> assumption

theorem normal_form_exists_extreme_rigid {n : ℕ} (v : Fin n → Plane)
    (hv : Function.Injective v) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hnc : ¬ Collinear ℝ (Set.range v))
    (hex : ∀ i, v i ∈ extremePoints ℝ (convexHull ℝ (Set.range v))) :
    ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ ∃ a b c : Fin n,
      ((rank a < rank c ∧ rank c < rank b) ∨ (rank b < rank c ∧ rank c < rank a)) ∧
      (g (v a)).im = 0 ∧ (g (v b)).im = 0 ∧
      (g (v a)).re < (g (v b)).re ∧
      0 < (g (v c)).im ∧
      (∀ i, 0 ≤ (g (v i)).im ∧ (g (v i)).im ≤ (g (v c)).im) ∧
      (∀ i, (g (v i)).im = 0 ↔ i = a ∨ i = b) := by
  obtain ⟨g, hg, a, b, c, hbr, ha, hb, hab, hc, hbounds⟩ :=
    normal_form_exists_rigid v hv rank hrank hnc
  let S : Set Plane := {z | z ∈ Set.range v ∧ (g z).im = 0}
  have hcolg : Collinear ℝ (g '' S) := by
    apply collinear_of_constant_projection (Real.pi / 2) 0
    rintro _ ⟨z, hz, rfl⟩
    simpa only [supportProjection, Real.cos_pi_div_two, Real.sin_pi_div_two,
      zero_mul, one_mul, zero_add] using hz.2
  have hcol : Collinear ℝ S := by
    have h := collinear_affine_image hcolg
      g.symm.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    change Collinear ℝ (g.symm '' (g '' S)) at h
    simpa only [Set.image_image, Function.comp_def, g.symm_apply_apply, Set.image_id'] using h
  have hS : S ⊆ extremePoints ℝ (convexHull ℝ (Set.range v)) := by
    rintro z ⟨⟨i, rfl⟩, _⟩
    exact hex i
  have hva : v a ∈ S := ⟨mem_range_self a, ha⟩
  have hvb : v b ∈ S := ⟨mem_range_self b, hb⟩
  have hvab : v a ≠ v b := by
    intro he
    have := hv he
    subst b
    rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hsub := collinear_extreme_subset_pair hS hcol hva hvb hvab
  refine ⟨g, hg, a, b, c, hbr, ha, hb, hab, hc, hbounds, ?_⟩
  intro i
  constructor
  · intro hi
    rcases hsub ⟨mem_range_self i, hi⟩ with hi | hi
    · exact Or.inl (hv hi)
    · exact Or.inr (hv hi)
  · rintro (rfl | rfl) <;> assumption

structure FloorPolygon (n : ℕ) where
  vertex : Fin n → Plane
  injective : Function.Injective vertex
  extreme : ∀ i, vertex i ∈ extremePoints ℝ (convexHull ℝ (Set.range vertex))
  base : Fin n
  tip : Fin n
  base_zero : vertex base = 0
  tip_im : (vertex tip).im = 0
  tip_re : 0 < (vertex tip).re
  nonneg : ∀ i, 0 ≤ (vertex i).im
  floor_only : ∀ i, (vertex i).im = 0 → i = base ∨ i = tip

namespace FloorPolygon

variable {n : ℕ} (F : FloorPolygon n)

theorem base_ne_tip : F.base ≠ F.tip := by
  intro h
  have : F.vertex F.tip = 0 := h ▸ F.base_zero
  have := F.tip_re
  simp_all

theorem im_pos {i : Fin n} (ha : i ≠ F.base) (hb : i ≠ F.tip) :
    0 < (F.vertex i).im := lt_of_le_of_ne (F.nonneg i) (by
  intro h
  exact (F.floor_only i h.symm).elim ha hb)

def key (i : Fin n) : WithBot (WithBot ℝ) :=
  if i = F.base then ⊥ else if i = F.tip then ↑(⊥ : WithBot ℝ)
  else ↑(↑(-(F.vertex i).re / (F.vertex i).im) : WithBot ℝ)

@[simp] theorem key_base : F.key F.base = ⊥ := by simp [key]
@[simp] theorem key_tip : F.key F.tip = ↑(⊥ : WithBot ℝ) := by
  simp [key, F.base_ne_tip.symm]

theorem key_other {i : Fin n} (ha : i ≠ F.base) (hb : i ≠ F.tip) :
    F.key i = ↑(↑(-(F.vertex i).re / (F.vertex i).im) : WithBot ℝ) := by
  simp [key, ha, hb]

theorem key_base_lt {i : Fin n} (ha : i ≠ F.base) : F.key F.base < F.key i := by
  simp only [key, ite_eq_right ha]
  split_ifs <;> exact WithBot.bot_lt_coe _

theorem key_lt_iff_turn_pos {i j : Fin n} (hia : i ≠ F.base) (hja : j ≠ F.base) :
    F.key i < F.key j ↔ 0 < turn 0 (F.vertex i) (F.vertex j) := by
  by_cases hi : i = F.tip
  · subst i
    by_cases hj : j = F.tip
    · subst j; simp [turn, cross_apply, mul_comm]
    · rw [F.key_tip, F.key_other hja hj]
      simp only [WithBot.coe_lt_coe, WithBot.bot_lt_coe, true_iff]
      simpa [turn, cross_apply, F.tip_im] using mul_pos F.tip_re (F.im_pos hja hj)
  · by_cases hj : j = F.tip
    · subst j
      rw [F.key_other hia hi, F.key_tip]
      simp only [WithBot.coe_lt_coe, WithBot.not_lt_bot, false_iff, not_lt]
      have hh := mul_pos (F.im_pos hia hi) F.tip_re
      simp only [turn, cross_apply, sub_zero, F.tip_im, mul_zero, zero_sub]
      linarith
    · rw [F.key_other hia hi, F.key_other hja hj]
      simp only [WithBot.coe_lt_coe]
      rw [div_lt_div_iff₀ (F.im_pos hia hi) (F.im_pos hja hj)]
      simp only [turn, cross_apply, sub_zero]
      constructor <;> intro h <;> nlinarith

theorem key_injective : Function.Injective F.key := by
  intro i j he
  by_contra hij
  by_cases hi : i = F.base
  · subst i; exact (ne_of_lt (F.key_base_lt (Ne.symm hij))) he
  by_cases hj : j = F.base
  · subst j; exact (ne_of_lt (F.key_base_lt hi)) he.symm
  have ht : turn 0 (F.vertex i) (F.vertex j) = 0 := by
    have h₁ := mt (F.key_lt_iff_turn_pos hi hj).mpr (not_lt_of_ge he.ge)
    have h₂ := mt (F.key_lt_iff_turn_pos hj hi).mpr (not_lt_of_ge he.le)
    have hs : turn 0 (F.vertex j) (F.vertex i) = -turn 0 (F.vertex i) (F.vertex j) := by
      simp only [turn, cross_apply, sub_zero]; ring
    rw [hs] at h₂
    linarith
  have hcol := collinear_of_turn_eq_zero ht
  rw [← F.base_zero] at hcol
  exact inGenPos_of_extreme F.injective F.extreme F.base i j (Ne.symm hi) (Ne.symm hj) hij hcol

theorem exists_boundary : ∃ e : Equiv.Perm (Fin n),
    StrictMono (F.key ∘ e) ∧
    (∀ i j k, i < j → j < k → 0 < turn (F.vertex (e i)) (F.vertex (e j)) (F.vertex (e k))) := by
  obtain ⟨e, he⟩ := exists_sorted_permutation F.key F.key_injective
  refine ⟨e, he, ?_⟩
  intro i j k hij hjk
  have hj : e j ≠ F.base := by
    intro h
    have hh := he hij
    simp only [Function.comp_apply, h, F.key_base, not_lt_bot] at hh
  have hk : e k ≠ F.base := by
    intro h
    have hh := he hjk
    simp only [Function.comp_apply, h, F.key_base, not_lt_bot] at hh
  have htjk := (F.key_lt_iff_turn_pos hj hk).mp (he hjk)
  by_cases hi : e i = F.base
  · simpa only [hi, F.base_zero] using htjk
  · have htij := (F.key_lt_iff_turn_pos hi hj).mp (he hij)
    have htik := (F.key_lt_iff_turn_pos hi hk).mp (he (hij.trans hjk))
    have hzero : (0 : Plane) ∈ convexHull ℝ (Set.range F.vertex) := by
      rw [← F.base_zero]; exact (F.extreme F.base).1
    exact turn_pos_of_radial_order (convex_convexHull ℝ _) hzero (F.extreme (e i)).1
      (F.extreme (e j)) (F.extreme (e k)).1 htij htjk htik

end FloorPolygon

theorem extreme_isometry_image {Q : Set Plane} {x : Plane}
    (hx : x ∈ extremePoints ℝ Q) (g : Plane ≃ᵢ Plane) :
    g x ∈ extremePoints ℝ (g '' Q) := by
  have hh := mem_extremePoints_iff_forall_segment.mp hx
  apply mem_extremePoints_iff_forall_segment.mpr
  refine ⟨mem_image_of_mem g hh.1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hs
  have himage := image_segment ℝ g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap y z
  change g '' segment ℝ y z = segment ℝ (g y) (g z) at himage
  rw [← himage] at hs
  obtain ⟨w, hw, he⟩ := hs
  have hwx := g.injective he
  rw [hwx] at hw
  rcases hh.2 y hy z hz hw with h | h
  · exact Or.inl (congrArg g h)
  · exact Or.inr (congrArg g h)

theorem floorPolygon_exists {n : ℕ} (v : Fin n → Plane)
    (hv : Function.Injective v) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hnc : ¬ Collinear ℝ (Set.range v))
    (hex : ∀ i, v i ∈ extremePoints ℝ (convexHull ℝ (Set.range v))) :
    ∃ (g : Plane ≃ᵢ Plane) (F : FloorPolygon n) (top : Fin n),
      (∀ i, F.vertex i = g (v i)) ∧ rank F.base < rank top ∧ rank top < rank F.tip ∧
      0 < (F.vertex top).im ∧ (∀ i, (F.vertex i).im ≤ (F.vertex top).im) := by
  obtain ⟨g, a, b, c, hac, hcb, ha, hb, hab, hc, hbound, hfloor⟩ :=
    normal_form_exists_extreme v hv rank hrank hnc hex
  let g' := g.trans (IsometryEquiv.addRight (-(g (v a))))
  let w : Fin n → Plane := fun i => g' (v i)
  have hw (i : Fin n) : w i = g (v i) - g (v a) := rfl
  have him (i : Fin n) : (w i).im = (g (v i)).im := by
    rw [hw, Complex.sub_im, ha, sub_zero]
  have hzero : w a = 0 := by rw [hw, sub_self]
  have hHull : convexHull ℝ (Set.range w) = g' '' convexHull ℝ (Set.range v) := by
    have hh := g'.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull (Set.range v)
    change g' '' convexHull ℝ (Set.range v) = convexHull ℝ (g' '' Set.range v) at hh
    rw [hh]
    congr 1
    exact Set.range_comp g' v
  have hwex (i : Fin n) : w i ∈ extremePoints ℝ (convexHull ℝ (Set.range w)) := by
    rw [hHull]
    exact extreme_isometry_image (hex i) g'
  let F : FloorPolygon n := {
    vertex := w
    injective := g'.injective.comp hv
    extreme := hwex
    base := a
    tip := b
    base_zero := hzero
    tip_im := (him b).trans hb
    tip_re := by rw [hw, Complex.sub_re]; linarith
    nonneg := fun i => (him i).symm ▸ (hbound i).1
    floor_only := fun i hi => (hfloor i).mp ((him i).symm ▸ hi) }
  exact ⟨g', F, c, fun _ => rfl, hac, hcb, by change 0 < (w c).im; simpa only [him] using hc,
    fun i => by change (w i).im ≤ (w c).im; simpa only [him] using (hbound i).2⟩

theorem floorPolygon_exists_rigid {n : ℕ} (v : Fin n → Plane)
    (hv : Function.Injective v) (rank : Fin n → ℕ) (hrank : Function.Injective rank)
    (hnc : ¬ Collinear ℝ (Set.range v))
    (hex : ∀ i, v i ∈ extremePoints ℝ (convexHull ℝ (Set.range v))) :
    ∃ (g : Plane ≃ᵢ Plane) (F : FloorPolygon n) (top : Fin n), IsRigidMotion g ∧
      (∀ i, F.vertex i = g (v i)) ∧
      ((rank F.base < rank top ∧ rank top < rank F.tip) ∨
        (rank F.tip < rank top ∧ rank top < rank F.base)) ∧
      0 < (F.vertex top).im ∧ (∀ i, (F.vertex i).im ≤ (F.vertex top).im) := by
  obtain ⟨g, hg, a, b, c, hbr, ha, hb, hab, hc, hbound, hfloor⟩ :=
    normal_form_exists_extreme_rigid v hv rank hrank hnc hex
  let g' := g.trans (IsometryEquiv.addRight (-(g (v a))))
  have hg' : IsRigidMotion g' := hg.trans (isRigidMotion_addRight _)
  let w : Fin n → Plane := fun i => g' (v i)
  have hw (i : Fin n) : w i = g (v i) - g (v a) := rfl
  have him (i : Fin n) : (w i).im = (g (v i)).im := by
    rw [hw, Complex.sub_im, ha, sub_zero]
  have hzero : w a = 0 := by rw [hw, sub_self]
  have hHull : convexHull ℝ (Set.range w) = g' '' convexHull ℝ (Set.range v) := by
    have hh := g'.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull (Set.range v)
    change g' '' convexHull ℝ (Set.range v) = convexHull ℝ (g' '' Set.range v) at hh
    rw [hh]
    congr 1
    exact Set.range_comp g' v
  have hwex (i : Fin n) : w i ∈ extremePoints ℝ (convexHull ℝ (Set.range w)) := by
    rw [hHull]
    exact extreme_isometry_image (hex i) g'
  let F : FloorPolygon n := {
    vertex := w
    injective := g'.injective.comp hv
    extreme := hwex
    base := a
    tip := b
    base_zero := hzero
    tip_im := (him b).trans hb
    tip_re := by rw [hw, Complex.sub_re]; linarith
    nonneg := fun i => (him i).symm ▸ (hbound i).1
    floor_only := fun i hi => (hfloor i).mp ((him i).symm ▸ hi) }
  exact ⟨g', F, c, hg', fun _ => rfl, hbr, by change 0 < (w c).im; simpa only [him] using hc,
    fun i => by change (w i).im ≤ (w c).im; simpa only [him] using (hbound i).2⟩

def FloorPolygon.revIdx {n : ℕ} (F : FloorPolygon n) : FloorPolygon n where
  vertex := F.vertex ∘ Fin.rev
  injective := F.injective.comp Fin.rev_injective
  extreme := by
    intro i
    rw [Fin.rev_surjective.range_comp]
    exact F.extreme (Fin.rev i)
  base := Fin.rev F.base
  tip := Fin.rev F.tip
  base_zero := by simp only [Function.comp_apply, Fin.rev_rev, F.base_zero]
  tip_im := by simp only [Function.comp_apply, Fin.rev_rev, F.tip_im]
  tip_re := by simp only [Function.comp_apply, Fin.rev_rev]; exact F.tip_re
  nonneg := fun i => F.nonneg (Fin.rev i)
  floor_only := by
    intro i hi
    rcases F.floor_only (Fin.rev i) hi with h | h
    · left
      rw [← h, Fin.rev_rev]
    · right
      rw [← h, Fin.rev_rev]

namespace FloorPolygon

variable {n : ℕ} (F : FloorPolygon n)

def Supports (u : Plane) (i : Fin n) : Prop :=
  ∀ j, u.re * (F.vertex j).re + u.im * (F.vertex j).im ≤
    u.re * (F.vertex i).re + u.im * (F.vertex i).im

theorem supports_iff_inner (u : Plane) (i : Fin n) : F.Supports u i ↔
    ∀ j, inner ℝ u (F.vertex j) ≤ inner ℝ u (F.vertex i) := by
  have hinner (x : Plane) : inner ℝ u x = u.re * x.re + u.im * x.im := by
    change (x * starRingEnd ℂ u).re = _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [Supports, hinner]

theorem exists_support (u : Plane) : ∃ i, F.Supports u i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => u.re * (F.vertex i).re + u.im * (F.vertex i).im)
    ⟨F.base, Finset.mem_univ _⟩
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

theorem support_nonneg {u : Plane} {i : Fin n} (h : F.Supports u i) :
    0 ≤ u.re * (F.vertex i).re + u.im * (F.vertex i).im := by
  simpa only [F.base_zero, Complex.zero_re, Complex.zero_im, mul_zero, zero_add] using h F.base

theorem right_support_ne_base {u : Plane} {i : Fin n}
    (hu : 0 < u.re) (h : F.Supports u i) : i ≠ F.base := by
  intro he
  have hh := h F.tip
  rw [he, F.base_zero, F.tip_im] at hh
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at hh
  nlinarith [F.tip_re]

theorem left_support_ne_tip {u : Plane} {i : Fin n}
    (hu : u.re < 0) (h : F.Supports u i) : i ≠ F.tip := by
  intro he
  have hh := F.support_nonneg h
  rw [he, F.tip_im, mul_zero, add_zero] at hh
  nlinarith [F.tip_re]

theorem key_le_of_turn_nonneg {i j : Fin n} (hi : i ≠ F.base) (hj : j ≠ F.base)
    (ht : 0 ≤ turn 0 (F.vertex i) (F.vertex j)) : F.key i ≤ F.key j := by
  apply le_of_not_gt
  intro h
  have hh := (F.key_lt_iff_turn_pos hj hi).mp h
  have hs : turn 0 (F.vertex j) (F.vertex i) = -turn 0 (F.vertex i) (F.vertex j) := by
    simp only [turn, cross_apply, sub_zero]; ring
  rw [hs] at hh
  linarith

theorem turn_nonneg_right {u : Plane} {i j : Fin n} (hu : 0 < u.re)
    (hs : F.Supports u i) (hy : (F.vertex i).im ≤ (F.vertex j).im) :
    0 ≤ turn 0 (F.vertex i) (F.vertex j) := by
  have h₁ := mul_nonneg (F.nonneg i) (sub_nonneg.mpr (hs j))
  have h₂ := mul_nonneg (sub_nonneg.mpr hy) (F.support_nonneg hs)
  have hid : u.re * turn 0 (F.vertex i) (F.vertex j) =
      (F.vertex i).im * ((u.re * (F.vertex i).re + u.im * (F.vertex i).im) -
        (u.re * (F.vertex j).re + u.im * (F.vertex j).im)) +
      ((F.vertex j).im - (F.vertex i).im) *
        (u.re * (F.vertex i).re + u.im * (F.vertex i).im) := by
    simp only [turn, cross_apply, sub_zero]; ring
  have hh : 0 ≤ u.re * turn 0 (F.vertex i) (F.vertex j) := by rw [hid]; linarith
  nlinarith

theorem turn_nonneg_left {u : Plane} {i j : Fin n} (hu : u.re < 0)
    (hs : F.Supports u j) (hy : (F.vertex j).im ≤ (F.vertex i).im) :
    0 ≤ turn 0 (F.vertex i) (F.vertex j) := by
  have h₁ := mul_nonneg (F.nonneg j) (sub_nonneg.mpr (hs i))
  have h₂ := mul_nonneg (sub_nonneg.mpr hy) (F.support_nonneg hs)
  have hid : (-u.re) * turn 0 (F.vertex i) (F.vertex j) =
      (F.vertex j).im * ((u.re * (F.vertex j).re + u.im * (F.vertex j).im) -
        (u.re * (F.vertex i).re + u.im * (F.vertex i).im)) +
      ((F.vertex i).im - (F.vertex j).im) *
        (u.re * (F.vertex j).re + u.im * (F.vertex j).im) := by
    simp only [turn, cross_apply, sub_zero]; ring
  have hh : 0 ≤ (-u.re) * turn 0 (F.vertex i) (F.vertex j) := by rw [hid]; linarith
  nlinarith

theorem right_support_height {u v : Plane} {i j : Fin n}
    (hu : 0 < u.re) (hv : 0 < v.re) (huv : 0 < cross u v)
    (hi : F.Supports u i) (hj : F.Supports v j) :
    (F.vertex i).im ≤ (F.vertex j).im := by
  have h₁ := mul_nonneg hu.le (sub_nonneg.mpr (hj i))
  have h₂ := mul_nonneg hv.le (sub_nonneg.mpr (hi j))
  have hid : cross u v * ((F.vertex j).im - (F.vertex i).im) =
      u.re * ((v.re * (F.vertex j).re + v.im * (F.vertex j).im) -
        (v.re * (F.vertex i).re + v.im * (F.vertex i).im)) +
      v.re * ((u.re * (F.vertex i).re + u.im * (F.vertex i).im) -
        (u.re * (F.vertex j).re + u.im * (F.vertex j).im)) := by
    simp only [cross_apply]; ring
  have hh : 0 ≤ cross u v * ((F.vertex j).im - (F.vertex i).im) := by rw [hid]; linarith
  nlinarith

theorem left_support_height {u v : Plane} {i j : Fin n}
    (hu : u.re < 0) (hv : v.re < 0) (huv : 0 < cross u v)
    (hi : F.Supports u i) (hj : F.Supports v j) :
    (F.vertex j).im ≤ (F.vertex i).im := by
  have h₁ := mul_nonneg (neg_nonneg.mpr hu.le) (sub_nonneg.mpr (hj i))
  have h₂ := mul_nonneg (neg_nonneg.mpr hv.le) (sub_nonneg.mpr (hi j))
  have hid : cross u v * ((F.vertex i).im - (F.vertex j).im) =
      (-u.re) * ((v.re * (F.vertex j).re + v.im * (F.vertex j).im) -
        (v.re * (F.vertex i).re + v.im * (F.vertex i).im)) +
      (-v.re) * ((u.re * (F.vertex i).re + u.im * (F.vertex i).im) -
        (u.re * (F.vertex j).re + u.im * (F.vertex j).im)) := by
    simp only [cross_apply]; ring
  have hh : 0 ≤ cross u v * ((F.vertex i).im - (F.vertex j).im) := by rw [hid]; linarith
  nlinarith

def endKey (i : Fin n) : WithTop (WithBot (WithBot ℝ)) :=
  if i = F.base then ⊤ else ↑(F.key i)

@[simp] theorem endKey_base : F.endKey F.base = ⊤ := by simp [endKey]

theorem endKey_le {i j : Fin n} (hi : i ≠ F.base) (hj : j ≠ F.base)
    (h : F.key i ≤ F.key j) : F.endKey i ≤ F.endKey j := by
  simpa only [endKey, ite_eq_right hi, ite_eq_right hj, WithTop.coe_le_coe] using h

theorem endKey_tip_le (j : Fin n) : F.endKey F.tip ≤ F.endKey j := by
  by_cases ha : j = F.base
  · rw [ha, F.endKey_base]; exact le_top
  apply F.endKey_le F.base_ne_tip.symm ha
  by_cases hb : j = F.tip
  · rw [hb]
  · rw [F.key_tip, F.key_other ha hb]
    exact WithBot.coe_le_coe.mpr bot_le

theorem endKey_right {u v : Plane} {i j : Fin n}
    (hu : 0 < u.re) (hv : 0 < v.re) (huv : 0 < cross u v)
    (hi : F.Supports u i) (hj : F.Supports v j) : F.endKey i ≤ F.endKey j := by
  have hia := F.right_support_ne_base hu hi
  have hja := F.right_support_ne_base hv hj
  exact F.endKey_le hia hja (F.key_le_of_turn_nonneg hia hja
    (F.turn_nonneg_right hu hi (F.right_support_height hu hv huv hi hj)))

theorem endKey_left {u v : Plane} {i j : Fin n}
    (hu : u.re < 0) (hv : v.re < 0) (huv : 0 < cross u v)
    (hi : F.Supports u i) (hj : F.Supports v j) : F.endKey i ≤ F.endKey j := by
  have hy := F.left_support_height hu hv huv hi hj
  by_cases hja : j = F.base
  · rw [hja, F.endKey_base]; exact le_top
  have hia : i ≠ F.base := by
    intro he
    rw [he, F.base_zero, Complex.zero_im] at hy
    have heq := le_antisymm hy (F.nonneg j)
    exact (F.floor_only j heq).elim hja (F.left_support_ne_tip hv hj)
  exact F.endKey_le hia hja (F.key_le_of_turn_nonneg hia hja (F.turn_nonneg_left hv hj hy))

theorem endKey_right_top {u : Plane} {i top : Fin n} (hu : 0 < u.re)
    (hi : F.Supports u i) (ht : 0 < (F.vertex top).im)
    (hmax : ∀ j, (F.vertex j).im ≤ (F.vertex top).im) : F.endKey i ≤ F.endKey top := by
  have hia := F.right_support_ne_base hu hi
  have hta : top ≠ F.base := by intro h; rw [h, F.base_zero] at ht; exact lt_irrefl 0 ht
  exact F.endKey_le hia hta (F.key_le_of_turn_nonneg hia hta (F.turn_nonneg_right hu hi (hmax i)))

theorem endKey_top_left {u : Plane} {j top : Fin n} (hu : u.re < 0)
    (hj : F.Supports u j) (ht : 0 < (F.vertex top).im)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im) : F.endKey top ≤ F.endKey j := by
  by_cases hja : j = F.base
  · rw [hja, F.endKey_base]; exact le_top
  have hta : top ≠ F.base := by intro h; rw [h, F.base_zero] at ht; exact lt_irrefl 0 ht
  exact F.endKey_le hta hja (F.key_le_of_turn_nonneg hta hja (F.turn_nonneg_left hu hj (hmax j)))

end FloorPolygon

namespace FloorPolygon

theorem contact_endKey_order {n kR kL : ℕ} (F : FloorPolygon n)
    (top : Fin n) (ht : 0 < (F.vertex top).im)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im)
    (contact : ContactIndex kR kL → Fin n)
    (_hbase : contact (floorMinus kR kL) = F.base)
    (htip : contact (floorPlus kR kL) = F.tip)
    (htop : contact (topIndex kR kL) = top)
    (uR : Fin kR → Plane) (uL : Fin kL → Plane)
    (hRsign : ∀ i, 0 < (uR i).re) (hLsign : ∀ i, (uL i).re < 0)
    (hRangle : ∀ i j, i < j → 0 < cross (uR i) (uR j))
    (hLangle : ∀ i j, i < j → 0 < cross (uL i) (uL j))
    (hR : ∀ i, F.Supports (uR i) (contact (rightIndex kL i)))
    (hL : ∀ i, F.Supports (uL i) (contact (leftIndex kR i))) :
    ∀ a b, a ≤ b → a ≠ floorMinus kR kL →
      F.endKey (contact a) ≤ F.endKey (contact b) := by
  intro a b hab ha
  have hRt (i : Fin kR) : F.endKey (contact (rightIndex kL i)) ≤ F.endKey top :=
    F.endKey_right_top (hRsign i) (hR i) ht hmax
  have htL (i : Fin kL) : F.endKey top ≤ F.endKey (contact (leftIndex kR i)) :=
    F.endKey_top_left (hLsign i) (hL i) ht hmax
  rcases contactIndex_cases a with he | he | ⟨i, he⟩ | he | ⟨i, he⟩
  · exact False.elim (ha he)
  · rw [he, htip]; exact F.endKey_tip_le _
  · subst a
    rcases contactIndex_cases b with he | he | ⟨j, he⟩ | he | ⟨j, he⟩
    · subst b; change i.val + 2 ≤ 0 at hab; omega
    · subst b; change i.val + 2 ≤ 1 at hab; omega
    · subst b
      change i.val + 2 ≤ j.val + 2 at hab
      have hij : i ≤ j := by change i.val ≤ j.val; omega
      rcases hij.eq_or_lt with h | h
      · rw [h]
      · exact F.endKey_right (hRsign i) (hRsign j) (hRangle i j h) (hR i) (hR j)
    · rw [he, htop]; exact hRt i
    · rw [he]; exact (hRt i).trans (htL j)
  · subst a
    rcases contactIndex_cases b with he | he | ⟨j, he⟩ | he | ⟨j, he⟩
    · subst b; change kR + 2 ≤ 0 at hab; omega
    · subst b; change kR + 2 ≤ 1 at hab; omega
    · subst b; change kR + 2 ≤ j.val + 2 at hab; omega
    · rw [he]
    · rw [he, htop]; exact htL j
  · subst a
    rcases contactIndex_cases b with he | he | ⟨j, he⟩ | he | ⟨j, he⟩
    · subst b; change kR + 3 + i.val ≤ 0 at hab; omega
    · subst b; change kR + 3 + i.val ≤ 1 at hab; omega
    · subst b; change kR + 3 + i.val ≤ j.val + 2 at hab; omega
    · subst b; change kR + 3 + i.val ≤ kR + 2 at hab; omega
    · subst b
      change kR + 3 + i.val ≤ kR + 3 + j.val at hab
      have hij : i ≤ j := by change i.val ≤ j.val; omega
      rcases hij.eq_or_lt with h | h
      · rw [h]
      · exact F.endKey_left (hLsign i) (hLsign j) (hLangle i j h) (hL i) (hL j)

variable {k : ℕ} (F : FloorPolygon (k + 1))

theorem sorted_base (e : Equiv.Perm (Fin (k + 1))) (he : StrictMono (F.key ∘ e)) :
    e 0 = F.base := by
  have h : (F.key ∘ e) (e.symm F.base) ≤ (F.key ∘ e) 0 := by
    simp only [Function.comp_apply, e.apply_symm_apply, F.key_base]
    exact bot_le
  have hh := he.le_iff_le.mp h
  have hzero : e.symm F.base = 0 := Fin.ext (Nat.le_zero.mp hh)
  simpa only [e.apply_symm_apply] using congrArg e hzero.symm

def endPosition (e : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) : Fin (k + 2) :=
  if i = F.base then ⟨k + 1, by omega⟩ else (e.symm i).castSucc

theorem endPosition_mono (e : Equiv.Perm (Fin (k + 1))) (he : StrictMono (F.key ∘ e))
    {i j : Fin (k + 1)} (h : F.endKey i ≤ F.endKey j) : F.endPosition e i ≤ F.endPosition e j := by
  by_cases hj : j = F.base
  · simp only [endPosition, ite_eq_left hj]
    split_ifs <;> change _ ≤ k + 1 <;> omega
  have hi : i ≠ F.base := by
    intro hi
    simp only [endKey, ite_eq_left hi, ite_eq_right hj] at h
    exact WithTop.not_top_le_coe _ h
  simp only [endPosition, ite_eq_right hi, ite_eq_right hj, Fin.castSucc_le_castSucc_iff]
  apply he.le_iff_le.mp
  simpa only [endKey, ite_eq_right hi, ite_eq_right hj, WithTop.coe_le_coe,
    Function.comp_apply, e.apply_symm_apply] using h

theorem endPosition_vertex (e : Equiv.Perm (Fin (k + 1))) (he : StrictMono (F.key ∘ e))
    (i : Fin (k + 1)) : e (closedBoundaryIndex k (F.endPosition e i)) = i := by
  by_cases hi : i = F.base
  · simp only [endPosition, ite_eq_left hi, closedBoundaryIndex, Fin.val_mk, ↓reduceIte]
    exact (F.sorted_base e he).trans hi.symm
  · simp only [endPosition, ite_eq_right hi]
    have hh : closedBoundaryIndex k (e.symm i).castSucc = e.symm i := by
      apply Fin.ext
      exact closedBoundaryIndex_of_lt _ (e.symm i).isLt
    rw [hh, e.apply_symm_apply]

theorem support_completed_prefix {V : Set Plane} (P : ShortestVertexPath V)
    (F : FloorPolygon (P.edges + 1)) (hvertex : ∀ i, P.vertex i = F.vertex i)
    {kR kL : ℕ} (top : Fin (P.edges + 1)) (ht : 0 < (F.vertex top).im)
    (hmax : ∀ i, (F.vertex i).im ≤ (F.vertex top).im)
    (contact : ContactIndex kR kL → Fin (P.edges + 1))
    (hbase : contact (floorMinus kR kL) = F.base)
    (htip : contact (floorPlus kR kL) = F.tip)
    (htop : contact (topIndex kR kL) = top)
    (uR : Fin kR → Plane) (uL : Fin kL → Plane)
    (hRsign : ∀ i, 0 < (uR i).re) (hLsign : ∀ i, (uL i).re < 0)
    (hRangle : ∀ i j, i < j → 0 < cross (uR i) (uR j))
    (hLangle : ∀ i j, i < j → 0 < cross (uL i) (uL j))
    (hR : ∀ i, F.Supports (uR i) (contact (rightIndex kL i)))
    (hL : ∀ i, F.Supports (uL i) (contact (leftIndex kR i))) (r : ℕ) :
    IsBoundaryInterval (completedPrefix (fun l => (contact l).val) r) := by
  obtain ⟨e, he, hturn⟩ := F.exists_boundary
  let boundary := F.vertex ∘ e
  have hrange : Set.range boundary = Set.range F.vertex := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hboundary (a b c d : Fin (P.edges + 1))
      (h : alternatingChords a.val b.val c.val d.val) :
      (segment ℝ (boundary a) (boundary b) ∩ segment ℝ (boundary c) (boundary d)).Nonempty :=
    alternating_segments_intersect boundary
      (fun i => by rw [hrange]; exact F.extreme (e i)) hturn h
  have hPF : Set.range F.vertex = V := by
    exact (congrArg Set.range (funext fun i => (hvertex i).symm)).trans P.range_eq
  have hV : V ⊆ extremePoints ℝ (convexHull ℝ V) := by
    rw [← hPF]
    rintro _ ⟨i, rfl⟩
    exact F.extreme i
  let lift : ContactIndex kR kL → Fin (P.edges + 2) := fun l =>
    if l = floorMinus kR kL then 0 else F.endPosition e (contact l)
  have hlift : Monotone lift := by
    intro a b hab
    by_cases ha : a = floorMinus kR kL
    · simp only [lift, ite_eq_left ha]; exact Fin.zero_le _
    have hb : b ≠ floorMinus kR kL := by
      intro hb
      have hb0 : b.val = 0 := congrArg Fin.val hb
      change a.val ≤ b.val at hab
      have ha0 : a.val = 0 := by omega
      exact ha (Fin.ext ha0)
    simp only [lift, ite_eq_right ha, ite_eq_right hb]
    exact F.endPosition_mono e he (F.contact_endKey_order top ht hmax contact hbase htip htop
      uR uL hRsign hLsign hRangle hLangle hR hL a b hab ha)
  have hliftVertex (l : ContactIndex kR kL) :
      e (closedBoundaryIndex P.edges (lift l)) = contact l := by
    by_cases hl : l = floorMinus kR kL
    · simp only [lift, ite_eq_left hl]
      have hz : closedBoundaryIndex P.edges 0 = 0 := by
        apply Fin.ext; simp [closedBoundaryIndex]
      rw [hz, F.sorted_base e he, hl, hbase]
    · simp only [lift, ite_eq_right hl]
      exact F.endPosition_vertex e he _
  have hpath := P.contact_prefix_boundaryInterval hV boundary e.symm
    (fun i => by simpa only [boundary, Function.comp_apply, e.apply_symm_apply] using hvertex i)
    hboundary lift hlift r
  simpa only [Equiv.symm_symm, hliftVertex] using hpath

end FloorPolygon

structure NormalizedWitness (K : Set Plane) where
  vertices : Set Plane
  finite : vertices.Finite
  path : ShortestVertexPath vertices
  polygon : FloorPolygon (path.edges + 1)
  vertex_eq : ∀ i, path.vertex i = polygon.vertex i
  top : Fin (path.edges + 1)
  base_before_top : polygon.base.val < top.val
  top_before_tip : top.val < polygon.tip.val
  top_pos : 0 < (polygon.vertex top).im
  top_max : ∀ i, (polygon.vertex i).im ≤ (polygon.vertex top).im
  uncovered : ¬ CoversSet K (convexHull ℝ vertices)
  length_le : pathLen (natExt path.vertex) path.edges ≤ 1

theorem normalized_witness_exists {K : Set Plane} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsegment : ContainsUnitSegment K)
    {γ : ℝ → Plane} (hγ : IsUnitArc γ) (hmiss : ¬ CoversRigid K γ) :
    Nonempty (NormalizedWitness K) := by
  obtain ⟨V, _, hext, hnc, hmissV, P, hlen⟩ :=
    finite_witness_noncollinear hK hconv hsegment hγ hmiss
  have hncP : ¬ Collinear ℝ (Set.range P.vertex) := by
    simpa only [P.range_eq] using hnc
  have hexP (i : Fin (P.edges + 1)) :
      P.vertex i ∈ extremePoints ℝ (convexHull ℝ (Set.range P.vertex)) := by
    have hh := hext.subset (P.range_eq.subset (mem_range_self i))
    simpa only [P.range_eq] using hh
  obtain ⟨g, F, top, hg, hF, hbr, htp, htm⟩ :=
    floorPolygon_exists_rigid P.vertex P.injective (fun i => i.val) Fin.val_injective hncP hexP
  have hHull : convexHull ℝ (g '' (V : Set Plane)) = g '' convexHull ℝ (V : Set Plane) := by
    exact (g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _).symm
  have hunc : ¬ CoversSet K (convexHull ℝ (g '' (V : Set Plane))) := by
    intro hc
    rw [hHull] at hc
    exact hmissV ((coversSet_isometry_image_iff K _ g hg).mp hc)
  have hb := F.base.isLt
  have ht := F.tip.isLt
  have hto := top.isLt
  rcases hbr with ⟨hbt, htt⟩ | ⟨htt, hbt⟩
  · exact ⟨{
      vertices := g '' (V : Set Plane)
      finite := V.finite_toSet.image g
      path := P.mapIsometry g
      polygon := F
      vertex_eq := fun i => (hF i).symm
      top := top
      base_before_top := hbt
      top_before_tip := htt
      top_pos := htp
      top_max := htm
      uncovered := hunc
      length_le := by simpa only [P.mapIsometry_length g] using hlen }⟩
  · refine ⟨{
      vertices := g '' (V : Set Plane)
      finite := V.finite_toSet.image g
      path := P.reverse.mapIsometry g
      polygon := F.revIdx
      vertex_eq := fun i => ?_
      top := Fin.rev top
      base_before_top := ?_
      top_before_tip := ?_
      top_pos := ?_
      top_max := ?_
      uncovered := hunc
      length_le := ?_ }⟩
    · change g (P.vertex (Fin.rev i)) = F.vertex (Fin.rev i)
      exact (hF _).symm
    · change (Fin.rev F.base).val < (Fin.rev top).val
      simp only [Fin.val_rev]
      omega
    · change (Fin.rev top).val < (Fin.rev F.tip).val
      simp only [Fin.val_rev]
      omega
    · change 0 < (F.vertex (Fin.rev (Fin.rev top))).im
      rw [Fin.rev_rev]
      exact htp
    · intro i
      change (F.vertex (Fin.rev i)).im ≤ (F.vertex (Fin.rev (Fin.rev top))).im
      rw [Fin.rev_rev]
      exact htm _
    · rw [P.reverse.mapIsometry_length g, P.reverse_length]
      exact hlen

theorem NormalizedWitness.contact_point {K : Set Plane} (W : NormalizedWitness K)
    (i : Fin (W.path.edges + 1)) :
    natExt W.path.vertex i.val = W.polygon.vertex i := by
  rw [natExt_of_le W.path.vertex (by omega)]
  exact W.vertex_eq i

theorem NormalizedWitness.support_completed_prefix {K : Set Plane} (W : NormalizedWitness K)
    {kR kL : ℕ} (contact : ContactIndex kR kL → Fin (W.path.edges + 1))
    (hbase : contact (floorMinus kR kL) = W.polygon.base)
    (htip : contact (floorPlus kR kL) = W.polygon.tip)
    (htop : contact (topIndex kR kL) = W.top)
    (uR : Fin kR → Plane) (uL : Fin kL → Plane)
    (hRsign : ∀ i, 0 < (uR i).re) (hLsign : ∀ i, (uL i).re < 0)
    (hRangle : ∀ i j, i < j → 0 < cross (uR i) (uR j))
    (hLangle : ∀ i j, i < j → 0 < cross (uL i) (uL j))
    (hR : ∀ i, W.polygon.Supports (uR i) (contact (rightIndex kL i)))
    (hL : ∀ i, W.polygon.Supports (uL i) (contact (leftIndex kR i))) (r : ℕ) :
    IsBoundaryInterval (completedPrefix (fun l => (contact l).val) r) :=
  W.polygon.support_completed_prefix W.path W.vertex_eq W.top W.top_pos W.top_max
    contact hbase htip htop uR uL hRsign hLsign hRangle hLangle hR hL r

end MoserWorm.UpperBound
end
end FinNormalForm
