/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

open scoped MatrixGroups UpperHalfPlane ComplexConjugate

public noncomputable section

@[simp]
theorem Circle.re_coe_eq_one {z : Circle} : (z : ℂ).re = 1 ↔ z = 1 := by
  refine ⟨fun h ↦ Circle.ext <| Complex.ext h ?_, fun h ↦ by simp [h]⟩
  simpa [h, Complex.normSq_apply] using z.normSq_coe

namespace UpperHalfPlane

theorem norm_sub_I_lt_norm_add_I (z : ℍ) :
    ‖(z - I : ℂ)‖ < ‖(z + I : ℂ)‖ := by
  suffices √(z.re ^ 2 + (z.im - 1) ^ 2) < √(z.re ^ 2 + (z.im + 1) ^ 2) by
    simpa [Complex.norm_eq_sqrt_sq_add_sq]
  gcongr √(_ + ?_)
  linear_combination 4 * z.im_pos

theorem coe_add_I_ne_zero (z : ℍ) : (z + .I : ℂ) ≠ 0 := by
  simpa using (norm_nonneg _).trans_lt z.norm_sub_I_lt_norm_add_I

@[simp]
theorem glScalar_smul (u : ℝˣ) (z : ℍ) :
    Matrix.GeneralLinearGroup.scalar (Fin 2) u • z = z := by
  rw [glPos_smul_def]
  · simp [num, denom]
  · simp [sq_pos_iff]

instance : MulAction PGL(2, ℝ) ℍ :=
  Matrix.ProjGenLinGroup.mulActionOfGL glScalar_smul

@[simp]
theorem pglMk_smul (g : GL (Fin 2) ℝ) (z : ℍ) :
    Matrix.ProjGenLinGroup.mk g • z = g • z :=
  Matrix.ProjGenLinGroup.mk_smul ..

def rotateI : Circle →* PGL(2, ℝ) where
  toFun z := by
    classical
    refine if hz : z = 1 then 1 else ?_
    refine .mk <|
      .mkOfDetNeZero !![Complex.im z, 1 - Complex.re z; Complex.re z - 1, Complex.im z] ?_
    rw [← z.re_coe_eq_one] at hz
    contrapose! hz
    linear_combination (norm := { simp [Complex.normSq_apply]; ring }) (z.normSq_coe - hz) / 2
  map_mul' := by
    intro x y
    split_ifs with hxy hx hy hy hx hy hy
    · simp
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · obtain rfl : x⁻¹ = y := by rwa [inv_eq_iff_mul_eq_one]
      rw [← map_mul, eq_comm, ← MonoidHom.mem_ker, Matrix.ProjGenLinGroup.ker_mk,
        Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, Set.mem_range]
      use -1 - (x : ℂ).im ^ 2 + 2 * (x : ℂ).re - (x : ℂ).re ^ 2
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · simp [hx, hy] at hxy
    · simp [hx]
    · simp [hy]
    · rw [← map_mul, MonoidHom.eq_iff, Matrix.ProjGenLinGroup.ker_mk,
        Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, Set.mem_range]
      simp
  map_one' := by simp

theorem isElliptic_of_smul_eq_self (g : GL (Fin 2) ℝ) (hg₀ : 0 < g.det.val) (z : ℍ)
    (hz : g • z = z) : g.IsElliptic := by
  replace hz : g 1 0 * (z * z : ℂ)  + (g 1 1 - g 0 0) * z + -g 0 1 = 0 := by
    rw [glPos_smul_def hg₀, UpperHalfPlane.ext_iff, coe_mk, div_eq_iff (denom_ne_zero g z),
      num, denom] at hz
    linear_combination -hz
  have : z.im * (g 1 1 - g 0 0 + 2 * g 1 0 * z.re) = 0 := by
    linear_combination (norm := { simp; ring }) congr(Complex.im $hz)
  simp only [mul_eq_zero, z.im_ne_zero, false_or] at this
  apply_fun Complex.re at hz
  simp at hz


theorem isHyperbolic_smul_ne_self (g : GL (Fin 2) ℝ) (hg₀ : 0 < g.det.val)
    (hg : g.IsHyperbolic) (z : ℍ) :
    g • z ≠ z := by
  simp only [Matrix.IsHyperbolic, Matrix.discr_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two] at hg
  intro hz
  replace hz : g 1 0 * (z : ℂ) ^ 2  + (g 1 1 - g 0 0) * z + -g 0 1 = 0 := by
    rw [glPos_smul_def hg₀, UpperHalfPlane.ext_iff, coe_mk, div_eq_iff (denom_ne_zero g z),
      num, denom] at hz
    linear_combination -hz
  by_cases h₀ : g 1 0 = 0
  · by_cases heq : g 0 0 = g 1 1
    · grind [ne_of_lt]
    · have : (z : ℂ) = g 0 1 / (g 1 1 - g 0 0) := by
        rw [eq_div_iff]
        · linear_combination (norm := { simp [h₀]; ring }) hz
        · simpa [sub_eq_zero] using Ne.symm heq
      exact z.im_ne_zero <| by simp [im, this, Complex.div_im]
  · rw [pow_two, quadratic_eq_zero_iff_discrim_eq_sq (mod_cast h₀), discrim] at hz
    norm_cast at hz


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
    simp only [UpperHalfPlane.isEmbedding_coe.continuous_iff, Function.comp_def,
      UpperHalfPlane.coe_mk]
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

@[simp] -- TODO: which side should be the `simp` normal form?
theorem translate_neg (z : 𝔻) : (-z).translate = z.translate⁻¹ := by
  simp only [translate, ← map_inv, MonoidHom.eq_iff, inv_inv,
    Matrix.ProjGenLinGroup.ker_mk, Matrix.GeneralLinearGroup.center_eq_range_scalar,
    Matrix.GeneralLinearGroup.mkOfDetNeZero_mul_mkOfDetNeZero, MonoidHom.mem_range]
  use Units.mk0 _ z.det_translate_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp]
theorem translate_zero : translate 0 = 1 := by
  simp [translate, ← Matrix.one_fin_two]

@[simp]
theorem translate_smul_eq_self {z w : 𝔻} : z.translate • w = w ↔ z = 0 := by
  rw [← coe_inj, coe_translate_smul]


end UnitDisc

end Complex
