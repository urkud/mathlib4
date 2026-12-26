/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Argument principle

In this file we prove the argument principle for functions on a closed disc.
Let `f` be a function that is meromorphic on a closed disc
and has neither zeros nor poles on its boundary circle.
Then the integral of the logarithmic derivative of `f` over the circle is equal to `2πi` times
the number of zeros minus the number of poles of `f` in the disc, counted with multiplicities.

We also prove a weighted version, where the logarithmic derivative is multiplied by a function `g`
and each zero or pole `z` is counted with weight `g z`.

## Main results

* `Complex.circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`,
  `Complex.circleIntegral_logDeriv_eq_finsum_divisor_closedBall`:
  the argument principle for a function meromorphic on a closed disc,
  with and without weights, formulated in terms of `MeromorphicOn.divisor`.
* `Complex.circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt`,
  `Complex.circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt`:
  the argument principle for a function analytic on a neighborhood of a closed disc,
  with and without weights, formulated in terms of `analyticOrderNatAt`.
-/

public section

open Function MeromorphicOn Metric
open scoped Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

/-- **Argument principle** for meromorphic functions on a closed disc, weighted version.

Let `f : ℂ → ℂ` be a function that is meromorphic on a closed disc
and has neither zeros nor poles on the boundary circle.
Let `g : ℂ → E` be a function that is complex differentiable on the open disc
and continuous on the closed disc.
Then the integral of the logarithmic derivative of `f` multiplied by `g` over the circle
is equal to `2πi` times the sum of `g z` over the zeros and poles `z` of `f` in the closed disc,
where zeros are counted with their multiplicities
and poles are counted with the negatives of their multiplicities.

See also `circleIntegral_logDeriv_eq_finsum_divisor_closedBall` for the usual argument principle,
i.e., the case `g z = 1`,
and `circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt`
for a version for analytic functions. -/
theorem circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) {g : ℂ → E} (hg : DiffContOnCl ℂ g (ball c r)) :
    ∮ z in C(c, r), logDeriv f z • g z =
      (2 * π * I) • ∑ᶠ z, divisor f (closedBall c r) z • g z := by
  set d := divisor f (closedBall c r)
  have htop : ∀ z ∈ closedBall c r, meromorphicOrderAt f z ≠ ⊤ := by
    intro z hz
    rcases NormedSpace.sphere_nonempty (x := c) |>.mpr hr with ⟨w, hw⟩
    refine hf_ball.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_closedBall
      (sphere_subset_closedBall hw) hz ?_
    simp [(hf_sphere w hw).meromorphicOrderAt_eq_zero_iff.2 (hf₀ w hw)]
  have hdfin : d.support.Finite := (divisor _ _).finiteSupport (isCompact_closedBall _ _)
  obtain ⟨s, hs⟩ : ∃ s : Finset ℂ, d.support = s := ⟨hdfin.toFinset, by simp⟩
  rcases hf_ball.extract_zeros_poles_logDeriv htop hs.le with ⟨fₐ, hfₐ_analytic, hfₐ_ne_zero, hf_fₐ⟩
  have hd₀ : ∀ x ∈ sphere c r, d x = 0 := fun x hx ↦ (hf_sphere x hx).divisor_eq_zero (hf₀ x hx)
  calc
    ∮ z in C(c, r), logDeriv f z • g z
      = ∮ z in C(c, r), (∑ w ∈ s, (d w / (z - w)) • g z) + (logDeriv fₐ z) • g z := by
      refine circleIntegral.integral_congr hr fun x hx ↦ ?_
      rw [hf_fₐ x (sphere_subset_closedBall hx) (hf_sphere x hx) (hf₀ x hx), add_smul,
        Finset.sum_smul]
    _ = ∑ w ∈ s, ∮ z in C(c, r), (d w / (z - w)) • g z := by
      have Hi : ∀ z ∈ s, CircleIntegrable (fun w ↦ (d z / (w - z)) • g w) c r := by
        intro z hz
        refine ContinuousOn.circleIntegrable hr ?_
        refine continuousOn_const.div (by fun_prop) (fun x hx ↦ ?_) |>.smul ?_
        · rw [sub_ne_zero]
          rintro rfl
          rw [← Finset.mem_coe, ← hs, mem_support] at hz
          exact hz <| hd₀ x hx
        · exact hg.continuousOn_ball.mono sphere_subset_closedBall
      rw [circleIntegral.integral_add, circleIntegral.integral_fun_sum,
        DiffContOnCl.circleIntegral_eq_zero hr, add_zero]
      · exact hfₐ_analytic.deriv.div hfₐ_analytic hfₐ_ne_zero
          |>.differentiableOn.diffContOnCl_ball subset_rfl |>.smul hg
      · exact Hi
      · exact .fun_sum _ Hi
      · refine hfₐ_analytic.deriv.div hfₐ_analytic hfₐ_ne_zero
          |>.continuousOn.mono sphere_subset_closedBall |>.smul ?_ |>.circleIntegrable hr
        exact hg.continuousOn_ball.mono sphere_subset_closedBall
    _ = (2 * π * I) • ∑ z ∈ s, d z • g z := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' : z ∈ ball c r := by
        rw [← Finset.mem_coe, ← hs, mem_support] at hz
        rw [← closedBall_sdiff_sphere]
        exact ⟨d.mem_of_apply_ne_zero hz, mt (hd₀ z) hz⟩
      simp only [div_eq_inv_mul, mul_smul, Int.cast_smul_eq_zsmul]
      rw [DiffContOnCl.circleIntegral_sub_inv_smul _ hz']
      · simp [mul_smul]
      · exact hg.const_smul (d z)
    _ = (2 * π * I) • ∑ᶠ z, d z • g z := by
      congr 1
      rw [finsum_eq_sum_of_support_subset]
      rw [← hs]
      simp +contextual [not_imp_not]

/-- **Argument principle** for meromorphic functions on a closed disc.

Let `f : ℂ → ℂ` be a function that is meromorphic on a closed disc
and has neither zeros nor poles on the boundary circle.
Then the integral of the logarithmic derivative of `f` over the circle
is equal to `2πi` times the number of zeros minus the number of poles of `f` in the closed disc,
counted with multiplicities.

See also `circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`
for a version that counts zeros and poles with a weight `g : ℂ → E`,
and `circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt`
for a version for analytic functions. -/
theorem circleIntegral_logDeriv_eq_finsum_divisor_closedBall (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∮ z in C(c, r), logDeriv f z = (2 * π * I) • ∑ᶠ z, (divisor f (closedBall c r) z : ℂ) := by
  simpa using circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall hr
    hf_ball hf_sphere hf₀ (diffContOnCl_const (c := (1 : ℂ)))

/-- **Argument principle** for functions analytic on a neighborhood of a closed disc,
weighted version.

Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc
and has no zeros on the boundary circle.
Let `g : ℂ → E` be a function that is complex differentiable on the open disc
and continuous on the closed disc.
Then the integral of the logarithmic derivative of `f` multiplied by `g` over the circle
is equal to `2πi` times the sum of `g z` over the zeros `z` of `f` in the closed disc,
counted with multiplicities.

See also `circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt`
for the usual argument principle, i.e., the case `g z = 1`,
and `circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`
for a version for meromorphic functions. -/
theorem circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0)
    {g : ℂ → E} (hg : DiffContOnCl ℂ g (ball c r)) :
    ∮ z in C(c, r), logDeriv f z • g z =
      (2 * π * I) • ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z • g z := by
  rw [circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall hr hf.meromorphicOn
    (hf.mono sphere_subset_closedBall) hf₀ hg]
  congr 1
  refine finsum_congr fun z ↦ ?_
  by_cases hz : z ∈ closedBall c r
  · simp only [hf.divisor_apply hz, natCast_zsmul, hz, finsum_true]
  · simp [hz]

/-- **Argument principle** for functions analytic on a neighborhood of a closed disc.

Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc
and has no zeros on the boundary circle.
Then the integral of the logarithmic derivative of `f` over the circle
is equal to `2πi` times the number of zeros of `f` in the closed disc,
counted with multiplicities.

See also `circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt`
for a version that counts zeros with a weight `g : ℂ → E`,
and `circleIntegral_logDeriv_eq_finsum_divisor_closedBall`
for a version for meromorphic functions. -/
theorem circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∮ z in C(c, r), logDeriv f z =
      (2 * π * I) • ∑ᶠ z ∈ closedBall c r, (analyticOrderNatAt f z : ℂ) := by
  simpa using circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt hr
    hf hf₀ (diffContOnCl_const (c := (1 : ℂ)))

end Complex
