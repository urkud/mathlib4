/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.HomeomorphHalfPlane
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Manifold structure on the unit disc

In this file we define the complex manifold structure on the unit disc
and prove that the following maps are holomorphic:

* the Möbius transformation `Complex.UnitDisc.homeomorphUpperHalfPlane`
  between the unit disc and the upper half-plane, and its inverse;
* the action of each element of `SL(2, ℝ)`;
* the power maps `z ↦ z ^ n`.

We also relate differentiability of maps to and from the unit disc
to differentiability of the corresponding maps to and from `ℂ`.
-/

public section

open Function Metric Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane

namespace Complex.UnitDisc

variable {n : ℕ∞ω}

noncomputable instance : ChartedSpace ℂ 𝔻 :=
  isOpenEmbedding_coe.singletonChartedSpace

instance : IsManifold 𝓘(ℂ) ω 𝔻 :=
  isOpenEmbedding_coe.isManifold_singleton

/-- The inclusion map `𝔻 → ℂ` is a map of `C^n` manifolds. -/
theorem contMDiff_coe : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n ((↑) : 𝔻 → ℂ) :=
  fun _ ↦ contMDiffAt_extChartAt

/-- The inclusion map `𝔻 → ℂ` is a differentiable map of manifolds. -/
theorem mdifferentiable_coe : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((↑) : 𝔻 → ℂ) :=
  contMDiff_coe.mdifferentiable one_ne_zero

theorem contMDiffAt_ofComplex {z : ℂ} (hz : ‖z‖ < 1) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n ofComplex z := by
  rw [contMDiffAt_iff]
  constructor
  · rw [isEmbedding_coe.continuousAt_iff]
    exact continuousAt_id.congr (eventuallyEq_coe_comp_ofComplex hz).symm
  · simpa using! contDiffAt_id.congr_of_eventuallyEq (eventuallyEq_coe_comp_ofComplex hz)

theorem mdifferentiableAt_ofComplex {z : ℂ} (hz : ‖z‖ < 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ofComplex z :=
  (contMDiffAt_ofComplex hz).mdifferentiableAt one_ne_zero

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : 𝔻 → E} {z : 𝔻}

theorem mdifferentiableAt_iff :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f z ↔ DifferentiableAt ℂ (f ∘ ofComplex) z := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · exact (ofComplex_coe z ▸ hf).comp _ (mdifferentiableAt_ofComplex z.norm_lt_one)
  · simpa only [Function.comp_def, ofComplex_coe] using hf.comp z (mdifferentiable_coe z)

theorem mdifferentiable_iff :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f ↔ DifferentiableOn ℂ (f ∘ ofComplex) (ball 0 1) := by
  refine ⟨fun h z hz ↦ ?_, fun h z ↦ ?_⟩
  · lift z to 𝔻 using mem_ball_zero_iff.mp hz
    exact (mdifferentiableAt_iff.mp (h z)).differentiableWithinAt
  · exact mdifferentiableAt_iff.mpr <| h.differentiableAt <|
      isOpen_ball.mem_nhds <| mem_ball_zero_iff.mpr z.norm_lt_one

end Domain

section Codomain

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℂ E H}
  {f : M → 𝔻} {s : Set M} {x : M}

theorem contMDiffWithinAt_coe_comp_iff :
    ContMDiffWithinAt I 𝓘(ℂ) n (UnitDisc.coe ∘ f) s x ↔ ContMDiffWithinAt I 𝓘(ℂ) n f s x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (contMDiff_coe _).comp_contMDiffWithinAt x h⟩
  simpa [Function.comp_def] using
    (contMDiffAt_ofComplex (f x).norm_lt_one).comp_contMDiffWithinAt x h

theorem contMDiff_coe_comp_iff :
    ContMDiff I 𝓘(ℂ) n (UnitDisc.coe ∘ f) ↔ ContMDiff I 𝓘(ℂ) n f := by
  simp only [← contMDiffOn_univ, ContMDiffOn, contMDiffWithinAt_coe_comp_iff]

theorem mdifferentiableWithinAt_coe_comp_iff :
    MDifferentiableWithinAt I 𝓘(ℂ) (UnitDisc.coe ∘ f) s x ↔
      MDifferentiableWithinAt I 𝓘(ℂ) f s x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (mdifferentiable_coe _).comp_mdifferentiableWithinAt x h⟩
  simpa [Function.comp_def] using
    (mdifferentiableAt_ofComplex (f x).norm_lt_one).comp_mdifferentiableWithinAt x h

theorem mdifferentiableOn_coe_comp_iff :
    MDifferentiableOn I 𝓘(ℂ) (UnitDisc.coe ∘ f) s ↔ MDifferentiableOn I 𝓘(ℂ) f s := by
  simp only [MDifferentiableOn, mdifferentiableWithinAt_coe_comp_iff]

end Codomain

/-- A map from a normed space to the unit disc is differentiable on a set as a map of manifolds
iff it is differentiable on this set as a map to `ℂ`. -/
theorem mdifferentiableOn_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → 𝔻} {s : Set E} :
    MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) f s ↔ DifferentiableOn ℂ (UnitDisc.coe ∘ f) s := by
  rw [← mdifferentiableOn_iff_differentiableOn, mdifferentiableOn_coe_comp_iff]

/-- Postcomposition with a holomorphic self-map of the unit disc preserves holomorphy. -/
theorem _root_.MDifferentiable.differentiableOn_unitDisc_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : E → 𝔻} {s : Set E} {k : 𝔻 → 𝔻} (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k)
    (hf : DifferentiableOn ℂ (UnitDisc.coe ∘ f) s) :
    DifferentiableOn ℂ (UnitDisc.coe ∘ k ∘ f) s := by
  rw [← mdifferentiableOn_iff] at hf ⊢
  exact hk.comp_mdifferentiableOn hf

/-- A holomorphic self-map of the unit disc, viewed as a function `ℂ → ℂ`,
is differentiable on the unit ball. -/
theorem _root_.MDifferentiable.differentiableOn_coe_comp_ofComplex {k : 𝔻 → 𝔻}
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k) :
    DifferentiableOn ℂ (UnitDisc.coe ∘ k ∘ ofComplex) (ball 0 1) :=
  mdifferentiable_iff.mp (mdifferentiable_coe.comp hk)

theorem contMDiff_pow (k : ℕ+) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (· ^ k : 𝔻 → 𝔻) :=
  contMDiff_coe_comp_iff.mp fun z ↦
    (contDiff_id.pow (k : ℕ)).contDiffAt.comp_contMDiffAt (contMDiff_coe z)

theorem mdifferentiable_pow (k : ℕ+) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (· ^ k : 𝔻 → 𝔻) :=
  (contMDiff_pow k).mdifferentiable one_ne_zero

theorem contMDiff_homeomorphUpperHalfPlane : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n homeomorphUpperHalfPlane := by
  intro z
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) n (fun z : 𝔻 ↦ (homeomorphUpperHalfPlane z : ℂ)) z := by
    simp only [coe_homeomorphUpperHalfPlane_apply]
    have hz : (1 - z : ℂ) ≠ 0 := by simp [sub_eq_zero, z.coe_ne_one.symm]
    have : ContDiffAt ℂ n (fun w : ℂ ↦ I * (1 + w) / (1 - w)) z := by
      fun_prop (disch := assumption)
    exact this.comp_contMDiffAt (contMDiff_coe z)
  simpa [Function.comp_def] using
    (UpperHalfPlane.contMDiffAt_ofComplex (homeomorphUpperHalfPlane z).im_pos).comp z h

theorem contMDiff_homeomorphUpperHalfPlane_symm :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) n homeomorphUpperHalfPlane.symm := by
  refine contMDiff_coe_comp_iff.mp fun z ↦ ?_
  have hz := z.coe_add_I_ne_zero
  have : ContDiffAt ℂ n (fun w : ℂ ↦ (w - I) / (w + I)) z := by
    fun_prop (disch := assumption)
  exact (this.comp_contMDiffAt (UpperHalfPlane.contMDiff_coe z)).congr_of_eventuallyEq <|
    .of_forall coe_homeomorphUpperHalfPlane_symm_apply

/-- Each element of `SL(2, ℝ)` acts on the unit disc by a `C^n` map. -/
theorem contMDiff_sl_smul (g : SL(2, ℝ)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n (g • · : 𝔻 → 𝔻) :=
  contMDiff_homeomorphUpperHalfPlane_symm.comp <|
    (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ g) (by simp)).comp
      contMDiff_homeomorphUpperHalfPlane

/-- Each element of `SL(2, ℝ)` acts on the unit disc by a holomorphic map. -/
theorem mdifferentiable_sl_smul (g : SL(2, ℝ)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g • · : 𝔻 → 𝔻) :=
  (contMDiff_sl_smul g).mdifferentiable one_ne_zero

end Complex.UnitDisc
