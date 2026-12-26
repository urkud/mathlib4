/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The unit disc and the upper half-plane

In this file we define `Complex.UnitDisc.homeomorphUpperHalfPlane`,
a Möbius transformation between the unit disc and the upper half-plane,
and use it to transfer the actions of `GL (Fin 2) ℝ`, `PGL(2, ℝ)`, and `SL(2, ℝ)`
from the upper half-plane to the unit disc.

We show that these actions are transitive and that `SL(2, ℝ)` acts by holomorphic maps.
Note that the elements of `GL (Fin 2) ℝ` with negative determinant act by antiholomorphic maps.
-/

open scoped MatrixGroups UpperHalfPlane ComplexConjugate

public noncomputable section

@[simp]
theorem Circle.re_coe_eq_one {z : Circle} : (z : ℂ).re = 1 ↔ z = 1 := by
  refine ⟨fun h ↦ Circle.ext <| Complex.ext h ?_, fun h ↦ by simp [h]⟩
  simpa [h, Complex.normSq_apply] using z.normSq_coe

namespace UpperHalfPlane

theorem norm_sub_I_lt_norm_add_I (z : ℍ) :
    ‖(z - .I : ℂ)‖ < ‖(z + .I : ℂ)‖ := by
  suffices √(z.re ^ 2 + (z.im - 1) ^ 2) < √(z.re ^ 2 + (z.im + 1) ^ 2) by
    simpa [Complex.norm_eq_sqrt_sq_add_sq]
  gcongr √(_ + ?_)
  linear_combination 4 * z.im_pos

theorem coe_add_I_ne_zero (z : ℍ) : (z + .I : ℂ) ≠ 0 := by
  simpa using (norm_nonneg _).trans_lt z.norm_sub_I_lt_norm_add_I

end UpperHalfPlane

namespace Complex

namespace UnitDisc

private theorem homeomorphUpperHalfPlane_im_aux (z : 𝔻) :
    (I * (1 + z) / (1 - z)).im = (1 - ‖(z : ℂ)‖ ^ 2) / ‖(1 - z : ℂ)‖ ^ 2 := by
  simp [div_im, normSq_apply, ← normSq_eq_norm_sq, field]
  ring

/-- A Möbius transformation between the unit disc and the upper half-plane,
bundled as a homeomorphism.

The map is the inverse of the Cayley map `z ↦ (z - I) / (z + I)`. -/
def homeomorphUpperHalfPlane : 𝔻 ≃ₜ ℍ where
  toFun z := .mk (I * (1 + z) / (1 - z)) <| by
    rw [homeomorphUpperHalfPlane_im_aux]
    apply div_pos
    · simp [z.norm_lt_one]
    · simp [sub_eq_zero, z.coe_ne_one.symm]
  invFun z := .mk ((z - I) / (z + I)) <| by
    rw [norm_div, div_lt_one₀]
    · exact z.norm_sub_I_lt_norm_add_I
    · simp [z.coe_add_I_ne_zero]
  left_inv z := by
    ext
    have : 1 - (z : ℂ) ≠ 0 := by simp [sub_eq_zero, z.coe_ne_one.symm]
    simp [field]
  right_inv z := by
    ext
    have : (z + I : ℂ) ≠ 0 := by
      simpa using (norm_nonneg _).trans_lt z.norm_sub_I_lt_norm_add_I
    simp [field]
  continuous_toFun := by
    simp only [UpperHalfPlane.isEmbedding_coe.continuous_iff, Function.comp_def]
    suffices ∀ (x : 𝔻), (1 - x : ℂ) ≠ 0 by fun_prop (disch := assumption)
    simp [sub_eq_zero, (coe_ne_one _).symm]
  continuous_invFun := by
    simp only [isEmbedding_coe.continuous_iff, Function.comp_def, coe_mk]
    fun_prop (disch := exact UpperHalfPlane.coe_add_I_ne_zero)

theorem coe_homeomorphUpperHalfPlane_apply (z : 𝔻) :
    (homeomorphUpperHalfPlane z : ℂ) = I * (1 + z) / (1 - z) := by
  rfl

theorem coe_homeomorphUpperHalfPlane_symm_apply (z : ℍ) :
    (homeomorphUpperHalfPlane.symm z : ℂ) = (z - I) / (z + I) := by
  rfl

theorem re_homeomorphUpperHalfPlane_apply (z : 𝔻) :
    (homeomorphUpperHalfPlane z).re = -2 * z.im / ‖(1 - z : ℂ)‖ ^ 2 := by
  rw [← UpperHalfPlane.coe_re, coe_homeomorphUpperHalfPlane_apply, ← normSq_eq_norm_sq]
  simp [div_re, normSq_apply]
  ring

theorem im_homeomorphUpperHalfPlane_apply (z : 𝔻) :
    (homeomorphUpperHalfPlane z).im = (1 - ‖(z : ℂ)‖ ^ 2) / ‖(1 - z : ℂ)‖ ^ 2 :=
  homeomorphUpperHalfPlane_im_aux z

theorem re_homeomorphUpperHalfPlane_symm_apply (z : ℍ) :
    (homeomorphUpperHalfPlane.symm z).re = (‖(z : ℂ)‖ ^ 2 - 1) / ‖z + I‖ ^ 2 := by
  rw [← re_coe, coe_homeomorphUpperHalfPlane_symm_apply]
  simp [div_re, normSq_apply, ← normSq_eq_norm_sq]
  ring

theorem im_homeomorphUpperHalfPlane_symm_apply (z : ℍ) :
    (homeomorphUpperHalfPlane.symm z).im = -2 * z.re / ‖z + I‖ ^ 2 := by
  rw [← im_coe, coe_homeomorphUpperHalfPlane_symm_apply]
  simp [div_im, normSq_apply, ← normSq_eq_norm_sq]
  ring

instance : MulAction (GL (Fin 2) ℝ) 𝔻 :=
  homeomorphUpperHalfPlane.toEquiv.mulAction _

instance : MulAction PGL(2, ℝ) 𝔻 :=
  homeomorphUpperHalfPlane.toEquiv.mulAction _

instance : MulAction.IsPretransitive (GL (Fin 2) ℝ) 𝔻 where
  exists_smul_eq x y :=
    MulAction.exists_smul_eq (GL (Fin 2) ℝ) (homeomorphUpperHalfPlane x)
      (homeomorphUpperHalfPlane y) |>.imp fun c hc ↦ by simp [Equiv.smul_def, hc]

instance : MulAction.IsPretransitive PGL(2, ℝ) 𝔻 where
  exists_smul_eq x y :=
    MulAction.exists_smul_eq PGL(2, ℝ) (homeomorphUpperHalfPlane x)
      (homeomorphUpperHalfPlane y) |>.imp fun c hc ↦ by simp [Equiv.smul_def, hc]

instance : MulAction SL(2, ℝ) 𝔻 :=
  homeomorphUpperHalfPlane.toEquiv.mulAction _

theorem homeomorphUpperHalfPlane_sl_smul (g : SL(2, ℝ)) (z : 𝔻) :
    homeomorphUpperHalfPlane (g • z) = g • homeomorphUpperHalfPlane z := by
  simp [Equiv.smul_def]

/-- `SL(2, ℝ)` acts transitively on the unit disc. -/
instance : MulAction.IsPretransitive SL(2, ℝ) 𝔻 where
  exists_smul_eq x y :=
    MulAction.exists_smul_eq SL(2, ℝ) (homeomorphUpperHalfPlane x)
      (homeomorphUpperHalfPlane y) |>.imp fun c hc ↦ by simp [Equiv.smul_def, hc]

instance : FaithfulSMul PGL(2, ℝ) 𝔻 where
  eq_of_smul_eq_smul {a b} h := eq_of_smul_eq_smul (α := ℍ) fun x ↦ by
    simpa [Equiv.smul_def] using h <| homeomorphUpperHalfPlane.symm x

@[simp]
theorem pglMk_smul (g : GL (Fin 2) ℝ) (z : 𝔻) :
    (.mk g : PGL(2, ℝ)) • z = g • z := by
  simp [Equiv.smul_def]

/-- An explicit formula for the action of `GL (Fin 2) ℝ` on the unit disc,
the case of a matrix with a positive determinant. -/
theorem coe_gl_smul_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ)) (z : 𝔻) :
    (↑(g • z) : ℂ) =
      ((I * g 0 0 + g 1 0 - (g 0 1 - I * g 1 1)) * z + (I * g 0 0 + g 1 0 + (g 0 1 - I * g 1 1))) /
        ((I * g 0 0 - g 1 0 - (g 0 1 + I * g 1 1)) * z +
          (I * g 0 0 - g 1 0) + (g 0 1 + I * g 1 1)) := by
  rw [Equiv.smul_def]
  have : (1 - z : ℂ) ≠ 0 := by simp [sub_eq_zero, z.coe_ne_one.symm]
  have := (homeomorphUpperHalfPlane z).denom_ne_zero g
  simp [coe_homeomorphUpperHalfPlane_symm_apply, UpperHalfPlane.glPos_smul_def hg, field]
  simp [coe_homeomorphUpperHalfPlane_apply, UpperHalfPlane.num, UpperHalfPlane.denom, field]
  ring_nf
  rw [I_sq]
  ring

section Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → 𝔻} {s : Set E} {x : E}

/-- The action of an element of `SL(2, ℝ)` on the unit disc is holomorphic. -/
theorem _root_.DifferentiableWithinAt.unitDisc_sl_smul
    (hf : DifferentiableWithinAt ℂ (fun y ↦ (f y : ℂ)) s x) (g : SL(2, ℝ)) :
    DifferentiableWithinAt ℂ (fun y ↦ (↑(g • f y) : ℂ)) s x := by
  have h₁ : DifferentiableWithinAt ℂ (fun y ↦ (homeomorphUpperHalfPlane (f y) : ℂ)) s x := by
    simp only [coe_homeomorphUpperHalfPlane_apply, div_eq_mul_inv]
    exact ((hf.const_add 1).const_mul I).mul <|
      (hf.const_sub 1).inv (by simp [sub_eq_zero, (coe_ne_one _).symm])
  have h₂ : DifferentiableWithinAt ℂ (fun y ↦ (↑(g • homeomorphUpperHalfPlane (f y)) : ℂ)) s x := by
    simp only [UpperHalfPlane.coe_specialLinearGroup_apply, div_eq_mul_inv]
    exact ((h₁.const_mul _).add_const _).mul <| ((h₁.const_mul _).add_const _).inv <|
      (homeomorphUpperHalfPlane (f x)).denom_ne_zero g
  have h₃ (y : E) : (↑(g • f y) : ℂ) =
      (↑(g • homeomorphUpperHalfPlane (f y)) - I) *
        (↑(g • homeomorphUpperHalfPlane (f y)) + I)⁻¹ := by
    rw [← div_eq_mul_inv, ← coe_homeomorphUpperHalfPlane_symm_apply,
      ← homeomorphUpperHalfPlane_sl_smul, Homeomorph.symm_apply_apply]
  simp only [h₃]
  exact (h₂.sub_const _).mul <| (h₂.add_const _).inv (UpperHalfPlane.coe_add_I_ne_zero _)

@[simp]
theorem differentiableWithinAt_sl_smul_iff (g : SL(2, ℝ)) :
    DifferentiableWithinAt ℂ (fun y ↦ (↑(g • f y) : ℂ)) s x ↔
      DifferentiableWithinAt ℂ (fun y ↦ (f y : ℂ)) s x :=
  ⟨fun h ↦ by simpa using h.unitDisc_sl_smul g⁻¹, fun h ↦ h.unitDisc_sl_smul g⟩

@[simp]
theorem differentiableOn_sl_smul_iff (g : SL(2, ℝ)) :
    DifferentiableOn ℂ (fun y ↦ (↑(g • f y) : ℂ)) s ↔ DifferentiableOn ℂ (fun y ↦ (f y : ℂ)) s := by
  simp [DifferentiableOn]

@[simp]
theorem differentiableAt_sl_smul_iff (g : SL(2, ℝ)) :
    DifferentiableAt ℂ (fun y ↦ (↑(g • f y) : ℂ)) x ↔ DifferentiableAt ℂ (fun y ↦ (f y : ℂ)) x := by
  simp [← differentiableWithinAt_univ]

end Differentiable

lemma det_translate_pos (z : 𝔻) :
    0 < Matrix.det !![1 + z.re, -z.im; -z.im, 1 - z.re] := by
  simpa [← sq_sub_sq, ← pow_two, lt_sub_iff_add_lt', normSq_apply] using z.normSq_lt_one

/-- The matrix in `G(2, ℝ)` that corresponds to the Möbius transformation of the unit disc
that sends `0` to `z` and preserves the line passing through `0` and `z`.

See `coe_translate_smul` for an explicit formula for this map. -/
def translate (z : 𝔻) : PGL(2, ℝ) :=
  .mk <| .mkOfDetNeZero !![1 + z.re, -z.im; -z.im, 1 - z.re] (det_translate_pos z).ne'

theorem coe_translate_smul (z w : 𝔻) :
    (↑(z.translate • w) : ℂ) = (z + w) / (1 + conj ↑z * w) := by
  conv_rhs => rw [← z.coe.re_add_im, ← mul_div_mul_left _ _ (show 2 * I ≠ 0 by simp)]
  rw [translate, pglMk_smul, coe_gl_smul_of_det_pos]
  · congr 1
    · simp
      linear_combination -2 * z.im * I_sq
    · simp
      linear_combination 2 * z.im * w * I_sq
  · exact z.det_translate_pos

@[simp]
theorem translate_smul_zero (z : 𝔻) : z.translate • (0 : 𝔻) = z := by
  ext
  simp [coe_translate_smul]

theorem injective_translate : translate.Injective := by
  intro z w h
  simpa using congr($h • (0 : 𝔻))

@[simp]
theorem translate_inj {z w : 𝔻} : z.translate = w.translate ↔ z = w := injective_translate.eq_iff

@[simp] -- TODO: which side should be the `simp` normal form?
theorem translate_neg (z : 𝔻) : (-z).translate = z.translate⁻¹ := by
  simp only [translate, ← map_inv, MonoidHom.eq_iff, inv_inv, Matrix.ProjGenLinGroup.ker_mk,
    Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar,
    Units.val_mul, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
  use Units.mk0 _ z.det_translate_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp]
theorem translate_zero : translate 0 = 1 := by
  rw [translate, ← map_one Matrix.ProjGenLinGroup.mk]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end UnitDisc

end Complex
