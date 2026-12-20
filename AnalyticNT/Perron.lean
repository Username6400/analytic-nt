import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter
open Complex Real MeasureTheory intervalIntegral
open scoped Topology BigOperators Interval

/-!
# Perron 公式基础（待实现）

状态：
- Mathlib v4.37.0 尚无 Perron 公式；相关 Perron/StrongPNT 代码存在于上游
  `PrimeNumberTheoremAnd` 项目，但其工具链为 Lean v4.36.0，需按需移植。
- 本模块先提供垂直线上复幂的模长恒等式等基础工具，供后续截断 Perron 公式和
  围道积分误差估计使用。
-/

namespace AnalyticNT

noncomputable section

/-- 垂直线 `s = σ + i t` 上，对 `x > 0` 有 `‖x^s‖ = x^σ`。 -/
lemma norm_cpow_vertical {x σ t : ℝ} (hx : 0 < x) :
    ‖((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))‖ = x ^ σ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- 垂直线分母 `σ + i t` 的模长。 -/
lemma norm_vertical (σ t : ℝ) :
    ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ = Real.sqrt (σ ^ 2 + t ^ 2) := by
  rw [Complex.norm_def]
  simp [Complex.normSq_apply]
  ring_nf

/-- 当 `σ > 0` 时，垂直线分母 `σ + i t` 的模长至少为 `σ`。 -/
lemma sigma_le_norm_vertical {σ t : ℝ} (hσ : 0 < σ) :
    σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
  rw [norm_vertical]
  calc
    σ = Real.sqrt (σ ^ 2) := (Real.sqrt_sq hσ.le).symm
    _ ≤ Real.sqrt (σ ^ 2 + t ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg t]

/-- Perron 核 `x^s / s` 在垂直线 `s = σ + i t` 上的模上界：
`‖x^s / s‖ ≤ x^σ / σ`（`x > 0`, `σ > 0`）。 -/
lemma norm_perron_integrand_le {x σ t : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    ‖((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ x ^ σ / σ := by
  rw [norm_div, norm_cpow_vertical hx, norm_vertical]
  have hsqrt_pos : 0 < Real.sqrt (σ ^ 2 + t ^ 2) := by
    apply Real.sqrt_pos.mpr
    nlinarith [sq_pos_of_pos hσ, sq_nonneg t]
  have hle : σ ≤ Real.sqrt (σ ^ 2 + t ^ 2) := by
    simpa [norm_vertical] using sigma_le_norm_vertical hσ
  rw [div_le_div_iff₀ hsqrt_pos hσ]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx.le σ)

/-- 截断 Perron 垂直积分 `∫_{-T}^{T} x^(σ+it) / (σ+it) dt`。 -/
noncomputable def truncatedPerronIntegral (x σ T : ℝ) : ℂ :=
  ∫ t in (-T)..T,
    ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
      ((σ : ℂ) + (t : ℂ) * Complex.I)

/-- 截断 Perron 垂直积分的模上界：`‖∫_{-T}^{T} x^(σ+it)/(σ+it) dt‖ ≤ x^σ/σ · 2|T|`。 -/
lemma norm_truncatedPerronIntegral_le {x σ T : ℝ} (hx : 0 < x) (hσ : 0 < σ) :
    ‖truncatedPerronIntegral x σ T‖ ≤ (x ^ σ / σ) * (2 * |T|) := by
  unfold truncatedPerronIntegral
  have hbound : ‖∫ t in (-T)..T,
      ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (x ^ σ / σ) * |T - (-T)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    exact norm_perron_integrand_le hx hσ
  calc
    ‖∫ t in (-T)..T,
        ((x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (x ^ σ / σ) * |T - (-T)| := hbound
    _ = (x ^ σ / σ) * (2 * |T|) := by
      rw [show T - (-T) = 2 * T by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- 水平轮廓段上的 Perron 被积函数积分：
`∫_{σ'}^{σ} x^(u+iT) / (u+iT) du`。 -/
noncomputable def perronHorizontalIntegral (x σ' σ T : ℝ) : ℂ :=
  ∫ u in σ'..σ,
    ((x : ℂ) ^ ((u : ℂ) + (T : ℂ) * Complex.I)) /
      ((u : ℂ) + (T : ℂ) * Complex.I)

/-- 水平段积分上界：当 `1 ≤ x`, `σ' ≤ σ`, `T > 0` 时，
`‖∫_{σ'}^{σ} x^(u+iT)/(u+iT) du‖ ≤ x^σ / T · |σ - σ'|`。 -/
lemma norm_perron_horizontalIntegral_le {x σ' σ T : ℝ}
    (hx : 1 ≤ x) (hσσ' : σ' ≤ σ) (hT : 0 < T) :
    ‖perronHorizontalIntegral x σ' σ T‖ ≤ x ^ σ / T * |σ - σ'| := by
  have hxpos : 0 < x := by linarith
  unfold perronHorizontalIntegral
  have hpoint : ∀ u ∈ Set.uIoc σ' σ,
      ‖((x : ℂ) ^ ((u : ℂ) + (T : ℂ) * Complex.I)) /
          ((u : ℂ) + (T : ℂ) * Complex.I)‖ ≤ x ^ σ / T := by
    intro u hu
    have huIoc : u ∈ Set.Ioc σ' σ := by
      rwa [Set.uIoc_of_le hσσ'] at hu
    have hu_le : u ≤ σ := huIoc.2
    have hnorm_num : ‖((u : ℂ) + (T : ℂ) * Complex.I)‖ =
        Real.sqrt (u ^ 2 + T ^ 2) := norm_vertical u T
    have hT_le : T ≤ ‖((u : ℂ) + (T : ℂ) * Complex.I)‖ := by
      rw [hnorm_num]
      calc
        T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT.le).symm
        _ ≤ Real.sqrt (u ^ 2 + T ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [sq_nonneg u]
    have hxpow : x ^ u ≤ x ^ σ :=
      Real.rpow_le_rpow_of_exponent_le hx hu_le
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : ((u : ℂ) + (T : ℂ) * Complex.I).re = u := by simp
    rw [hre]
    calc
      x ^ u / ‖((u : ℂ) + (T : ℂ) * Complex.I)‖ ≤ x ^ u / T :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le u) hT hT_le
      _ ≤ x ^ σ / T := div_le_div_of_nonneg_right hxpow hT.le
  exact intervalIntegral.norm_integral_le_of_norm_le_const (C := x ^ σ / T) hpoint

/-- 水平轮廓段随 `T → ∞` 趋于零的收敛引理。 -/
lemma tendsto_perronHorizontalIntegral_zero {x σ' σ : ℝ}
    (hx : 1 ≤ x) (hσσ' : σ' ≤ σ) :
    Tendsto (fun T : ℝ => perronHorizontalIntegral x σ' σ T) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ => x ^ σ / T * |σ - σ'|) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (x ^ σ * |σ - σ'|)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact norm_perron_horizontalIntegral_le hx hσσ' hT

/-- 左侧垂直线 `s = σ' + i t` 上的 Perron 核积分。 -/
noncomputable def perronLeftVerticalIntegral (x σ' T : ℝ) : ℂ :=
  ∫ t in (-T)..T,
    ((x : ℂ) ^ ((σ' : ℂ) + (t : ℂ) * Complex.I)) /
      ((σ' : ℂ) + (t : ℂ) * Complex.I)

/-- 左侧垂直线积分上界：若 `x > 0` 且 `σ' ≠ 0`，则
`‖∫_{-T}^{T} x^(σ'+it)/(σ'+it) dt‖ ≤ (x^σ' / |σ'|) · 2|T|`。 -/
lemma norm_perronLeftVerticalIntegral_le {x σ' T : ℝ} (hx : 0 < x) (hσ' : σ' ≠ 0) :
    ‖perronLeftVerticalIntegral x σ' T‖ ≤ (x ^ σ' / |σ'|) * (2 * |T|) := by
  have habs_pos : 0 < |σ'| := abs_pos.mpr hσ'
  unfold perronLeftVerticalIntegral
  have hpoint : ∀ t ∈ Set.uIoc (-T) T,
      ‖((x : ℂ) ^ ((σ' : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤ x ^ σ' / |σ'| := by
    intro t _
    have hnorm_t : ‖((σ' : ℂ) + (t : ℂ) * Complex.I)‖ =
        Real.sqrt (σ' ^ 2 + t ^ 2) := norm_vertical σ' t
    have hle : |σ'| ≤ ‖((σ' : ℂ) + (t : ℂ) * Complex.I)‖ := by
      rw [hnorm_t]
      calc
        |σ'| = Real.sqrt (|σ'| ^ 2) := (Real.sqrt_sq (abs_nonneg σ')).symm
        _ = Real.sqrt (σ' ^ 2) := by rw [sq_abs]
        _ ≤ Real.sqrt (σ' ^ 2 + t ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [sq_nonneg t]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre : ((σ' : ℂ) + (t : ℂ) * Complex.I).re = σ' := by simp
    rw [hre]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le σ') habs_pos hle
  have hbound : ‖∫ t in (-T)..T,
      ((x : ℂ) ^ ((σ' : ℂ) + (t : ℂ) * Complex.I)) /
        ((σ' : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (x ^ σ' / |σ'|) * |T - (-T)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (C := x ^ σ' / |σ'|) hpoint
  calc
    ‖∫ t in (-T)..T,
        ((x : ℂ) ^ ((σ' : ℂ) + (t : ℂ) * Complex.I)) /
          ((σ' : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ (x ^ σ' / |σ'|) * |T - (-T)| := hbound
    _ = (x ^ σ' / |σ'|) * (2 * |T|) := by
      rw [show T - (-T) = 2 * T by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- 逆时针矩形边界 `[σ', σ] × [-T, T]` 上的复积分分解：
右侧竖线向上 + 上边从右向左 + 左侧竖线向下 + 下边从左向右。 -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (σ' σ T : ℝ) : ℂ :=
  (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I)
    - (∫ u in σ'..σ, f ((u : ℂ) + (T : ℂ) * Complex.I))
    - (∫ t in (-T)..T, f ((σ' : ℂ) + (t : ℂ) * Complex.I) * Complex.I)
    + (∫ u in σ'..σ, f ((u : ℂ) - (T : ℂ) * Complex.I))

/-- Perron 核 `f(s) = x^s / s` 在矩形边界上的积分。 -/
noncomputable def perronRectangleBoundary (x σ' σ T : ℝ) : ℂ :=
  rectBoundaryIntegral (fun s : ℂ => ((x : ℂ) ^ s) / s) σ' σ T

/-- 矩形留数定理接口：边界积分等于 `2πi` 乘以极点留数之和。 -/
def HasRectResidueFormula (f : ℂ → ℂ) (σ' σ T : ℝ)
    (poles : Finset ℂ) (residue : ℂ → ℂ) : Prop :=
  rectBoundaryIntegral f σ' σ T =
    2 * Real.pi * Complex.I * ∑ p ∈ poles, residue p

/-- 下方水平段上的 Perron 核积分 `∫_{σ'}^{σ} x^(u-iT)/(u-iT) du`。 -/
noncomputable def perronBelowHorizontalIntegral (x σ' σ T : ℝ) : ℂ :=
  ∫ u in σ'..σ,
    ((x : ℂ) ^ ((u : ℂ) - (T : ℂ) * Complex.I)) /
      ((u : ℂ) - (T : ℂ) * Complex.I)

/-- 矩形边界积分展开为四条边上的已命名积分：
右竖线（带因子 `i`）－上水平线－左竖线（带因子 `i`）＋下水平线。 -/
lemma perronRectangleBoundary_eq (x σ' σ T : ℝ) :
    perronRectangleBoundary x σ' σ T =
      Complex.I * truncatedPerronIntegral x σ T
        - perronHorizontalIntegral x σ' σ T
        - Complex.I * perronLeftVerticalIntegral x σ' T
        + perronBelowHorizontalIntegral x σ' σ T := by
  unfold perronRectangleBoundary rectBoundaryIntegral truncatedPerronIntegral
    perronHorizontalIntegral perronLeftVerticalIntegral perronBelowHorizontalIntegral
  dsimp only
  simp only [intervalIntegral.integral_mul_const]
  ring

/-- 简单极点留数接口：`f` 在 `p` 处满足 `(s - p) f(s) → r`。 -/
def IsSimplePoleWithResidue (f : ℂ → ℂ) (p r : ℂ) : Prop :=
  Tendsto (fun s : ℂ => (s - p) * f s) (𝓝[≠] p) (𝓝 r)

/-- Perron 核 `x^s / s` 在 `s = 0` 处是留数为 `1` 的简单极点。 -/
lemma perronKernel_isSimplePole_zero {x : ℝ} (hx : 0 < x) :
    IsSimplePoleWithResidue (fun s : ℂ => ((x : ℂ) ^ s) / s) 0 1 := by
  unfold IsSimplePoleWithResidue
  have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hcont : Tendsto (fun s : ℂ => (x : ℂ) ^ s) (𝓝 0) (𝓝 1) := by
    have hid : Tendsto (fun s : ℂ => s) (𝓝 0) (𝓝 0) := tendsto_id
    have h := hid.const_cpow (a := (x : ℂ)) (Or.inl hne)
    simpa using h
  have hlim : Tendsto (fun s : ℂ => (x : ℂ) ^ s) (𝓝[≠] 0) (𝓝 1) :=
    hcont.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := hs
  field_simp
  ring

/-- 矩形上的 Cauchy–Goursat 定理（接入 Mathlib `integral_boundary_rect_eq_zero_of_differentiableOn`）：
若 `f` 在闭矩形 `[σ', σ] × [-T, T]` 上复可微，则其逆时针边界积分为零。 -/
theorem rectBoundaryIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {σ' σ T : ℝ}
    (hf : DifferentiableOn ℂ f ([[σ', σ]] ×ℂ [[-T, T]])) :
    rectBoundaryIntegral f σ' σ T = 0 := by
  let z : ℂ := (σ' : ℂ) + (((-T : ℝ) : ℂ) * Complex.I)
  let w : ℂ := (σ : ℂ) + (((T : ℝ) : ℂ) * Complex.I)
  have hzre : z.re = σ' := by simp [z]
  have hzim : z.im = -T := by simp [z]
  have hwre : w.re = σ := by simp [w]
  have hwim : w.im = T := by simp [w]
  have hf' : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    simpa [hzre, hwre, hzim, hwim] using hf
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hf'
  have h' : (∫ x in σ'..σ, f ((x : ℂ) + (-T : ℂ) * Complex.I)) -
      (∫ x in σ'..σ, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-T)..T, f ((σ' : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    simpa [z, w, smul_eq_mul] using h
  have hsub : (∫ x in σ'..σ, f ((x : ℂ) + (-T : ℂ) * Complex.I)) =
      ∫ x in σ'..σ, f ((x : ℂ) - (T : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x _
    congr 1
    simp [sub_eq_add_neg]
  rw [hsub] at h'
  unfold rectBoundaryIntegral
  simp only [intervalIntegral.integral_mul_const]
  have hA : (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)) * Complex.I =
      Complex.I * (∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [mul_comm]
  have hC : (∫ t in (-T)..T, f ((σ' : ℂ) + (t : ℂ) * Complex.I)) * Complex.I =
      Complex.I * (∫ y in (-T)..T, f ((σ' : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [mul_comm]
  rw [hA, hC]
  have hrearr :
      Complex.I * (∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I)) -
        (∫ u in σ'..σ, f ((u : ℂ) + (T : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, f ((σ' : ℂ) + (y : ℂ) * Complex.I)) +
        (∫ u in σ'..σ, f ((u : ℂ) - (T : ℂ) * Complex.I)) =
      (∫ x in σ'..σ, f ((x : ℂ) - (T : ℂ) * Complex.I)) -
        (∫ x in σ'..σ, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-T)..T, f ((σ' : ℂ) + (y : ℂ) * Complex.I)) := by
    abel
  rw [hrearr]
  exact h'

section RectResidueAux

/-- 一般矩形边界积分（以复角点 `z, w` 表示）：
底边从左到右、上边从右到左、右边向上、左边向下。 -/
noncomputable def rectIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x in z.re..w.re, f ((x : ℂ) + (z.im : ℂ) * Complex.I))
    - (∫ x in z.re..w.re, f ((x : ℂ) + (w.im : ℂ) * Complex.I))
    + Complex.I * (∫ y in z.im..w.im, f ((w.re : ℂ) + (y : ℂ) * Complex.I))
    - Complex.I * (∫ y in z.im..w.im, f ((z.re : ℂ) + (y : ℂ) * Complex.I))

/-- 矩形积分的平移不变性。 -/
lemma rectIntegral_translate (f : ℂ → ℂ) (z w p : ℂ) :
    rectIntegral (fun s => f (s - p)) z w = rectIntegral f (z - p) (w - p) := by
  simp_rw [rectIntegral, sub_re, sub_im, ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

variable {x x₁ x₂ y y₁ y₂ : ℝ} {A : ℂ}

lemma inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
      Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact intervalIntegral.integral_congr fun x _ => by
    field_simp
    ring

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
      A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
        A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) =
      A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x : ℝ => A * I * (y : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2))
      volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    have hnum : Continuous (fun _ : ℝ => A * I * (y : ℂ)) := continuous_const
    have hden : Continuous (fun x : ℝ => (x : ℂ) ^ 2 + (y : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.pow 2).add continuous_const
    exact hnum.div hden (fun x => by
      norm_cast
      exact sq_add_sq_ne_zero hy)
  simp_rw [intervalIntegral.integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
      A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
        A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ((-x : ℝ) : ℂ) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose hx
      simpa using congr_arg Complex.re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose hx
      simpa using congr_arg Complex.im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

/-- 原点在矩形内部时，`c / s` 沿逆时针矩形边界的积分为 `2πi c`。 -/
lemma rectIntegral_const_div_zero {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    rectIntegral (fun s => c / s) z w = 2 * Complex.I * Real.pi * c := by
  simp only [rectIntegral]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := Real.arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := Real.arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := Real.arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := Real.arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, Real.arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

/-- 极点 `p` 位于矩形内部时，`c / (s - p)` 的矩形边界积分为 `2πi c`。 -/
lemma rectIntegral_const_div_sub {z w p c : ℂ}
    (h1 : (z - p).re < 0) (h2 : (z - p).im < 0)
    (h3 : 0 < (w - p).re) (h4 : 0 < (w - p).im) :
    rectIntegral (fun s => c / (s - p)) z w = 2 * Complex.I * Real.pi * c := by
  rw [rectIntegral_translate (fun s => c / s) z w p]
  exact rectIntegral_const_div_zero h1 h2 h3 h4

/-- 将对称矩形 `rectBoundaryIntegral` 与复角点版本 `rectIntegral` 对齐。 -/
lemma rectBoundaryIntegral_eq_rectIntegral (f : ℂ → ℂ) (σ' σ T : ℝ) :
    rectBoundaryIntegral f σ' σ T =
      rectIntegral f ((σ' : ℂ) + (((-T : ℝ) : ℂ) * Complex.I))
        ((σ : ℂ) + (((T : ℝ) : ℂ) * Complex.I)) := by
  have hzre : ((σ' : ℂ) + (((-T : ℝ) : ℂ) * Complex.I)).re = σ' := by simp
  have hzim : ((σ' : ℂ) + (((-T : ℝ) : ℂ) * Complex.I)).im = -T := by simp
  have hwre : ((σ : ℂ) + (((T : ℝ) : ℂ) * Complex.I)).re = σ := by simp
  have hwim : ((σ : ℂ) + (((T : ℝ) : ℂ) * Complex.I)).im = T := by simp
  have hbottom : (∫ x in σ'..σ,
      f ((x : ℂ) + (((-T : ℝ) : ℂ) * Complex.I))) =
      ∫ x in σ'..σ, f ((x : ℂ) - (T : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro x _
    congr 1
    simp [sub_eq_add_neg]
  unfold rectBoundaryIntegral rectIntegral
  rw [hzre, hzim, hwre, hwim]
  simp only [intervalIntegral.integral_mul_const]
  have hA : (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I)) * Complex.I =
      Complex.I * (∫ y in (-T)..T, f ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [mul_comm]
  have hC : (∫ t in (-T)..T, f ((σ' : ℂ) + (t : ℂ) * Complex.I)) * Complex.I =
      Complex.I * (∫ y in (-T)..T, f ((σ' : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [mul_comm]
  rw [hbottom, hA, hC]
  abel

/-- 极点 `p` 在对称矩形内部时，`(s - p)⁻¹` 的边界积分为 `2πi`。 -/
lemma rectBoundaryIntegral_inv_sub {p : ℂ} {σ' σ T : ℝ}
    (hx0 : σ' < p.re) (hx1 : p.re < σ) (hy0 : -T < p.im) (hy1 : p.im < T) :
    rectBoundaryIntegral (fun s => (s - p)⁻¹) σ' σ T = 2 * Real.pi * Complex.I := by
  rw [rectBoundaryIntegral_eq_rectIntegral]
  have h := rectIntegral_const_div_sub
    (z := (σ' : ℂ) + (((-T : ℝ) : ℂ) * Complex.I))
    (w := (σ : ℂ) + (((T : ℝ) : ℂ) * Complex.I))
    (p := p) (c := 1)
    ?_ ?_ ?_ ?_
  · simpa [one_div, mul_comm, mul_left_comm, mul_assoc] using h
  · have hre : (((σ' : ℂ) + (((-T : ℝ) : ℂ) * Complex.I)) - p).re = σ' - p.re := by simp
    linarith
  · have him : (((σ' : ℂ) + (((-T : ℝ) : ℂ) * Complex.I)) - p).im = -T - p.im := by simp
    linarith
  · have hre : (((σ : ℂ) + (((T : ℝ) : ℂ) * Complex.I)) - p).re = σ - p.re := by simp
    linarith
  · have him : (((σ : ℂ) + (((T : ℝ) : ℂ) * Complex.I)) - p).im = T - p.im := by simp
    linarith

/-- 矩形留数公式接口的简单极点特例：极点 `p` 在矩形内部时，
`(s - p)⁻¹` 的边界积分等于 `2πi` 乘以留数 `1`。 -/
lemma hasRectResidueFormula_inv_sub {p : ℂ} {σ' σ T : ℝ}
    (hx0 : σ' < p.re) (hx1 : p.re < σ) (hy0 : -T < p.im) (hy1 : p.im < T) :
    HasRectResidueFormula (fun s => (s - p)⁻¹) σ' σ T {p} (fun _ => 1) := by
  unfold HasRectResidueFormula
  rw [rectBoundaryIntegral_inv_sub hx0 hx1 hy0 hy1]
  simp [mul_comm]

/-- 矩形边界积分对常数倍线性。 -/
lemma rectBoundaryIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (σ' σ T : ℝ) :
    rectBoundaryIntegral (fun s => c * f s) σ' σ T =
      c * rectBoundaryIntegral f σ' σ T := by
  unfold rectBoundaryIntegral
  simp only [mul_assoc]
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- 矩形留数公式的常数倍简单极点特例：
极点 `p` 在矩形内部时，`c / (s - p)` 的边界积分等于 `2πi c`。 -/
lemma hasRectResidueFormula_const_div_sub {p c : ℂ} {σ' σ T : ℝ}
    (hx0 : σ' < p.re) (hx1 : p.re < σ) (hy0 : -T < p.im) (hy1 : p.im < T) :
    HasRectResidueFormula (fun s => c / (s - p)) σ' σ T {p} (fun _ => c) := by
  unfold HasRectResidueFormula
  have hfun : (fun s : ℂ => c / (s - p)) = fun s => c * (s - p)⁻¹ := by
    funext s
    rw [div_eq_mul_inv]
  rw [hfun, rectBoundaryIntegral_const_mul, rectBoundaryIntegral_inv_sub hx0 hx1 hy0 hy1]
  simp [mul_comm, mul_left_comm, mul_assoc]

private lemma continuousOn_vertical_side {f : ℂ → ℂ} {σ' σ T a : ℝ}
    (hf : ContinuousOn f ([[σ', σ]] ×ℂ [[-T, T]]))
    (hσσ' : σ' ≤ σ) (hTT : -T ≤ T) (ha0 : σ' ≤ a) (ha1 : a ≤ σ) :
    ContinuousOn (fun t : ℝ => f ((a : ℂ) + (t : ℂ) * Complex.I)) (Set.uIcc (-T) T) := by
  apply hf.comp' (by fun_prop) ?_
  intro t ht
  rw [Complex.mem_reProdIm]
  constructor
  · have hre : ((a : ℂ) + (t : ℂ) * Complex.I).re = a := by simp
    rw [hre]
    have : a ∈ Set.Icc σ' σ := ⟨ha0, ha1⟩
    rw [Set.uIcc_of_le hσσ']
    exact this
  · have him : ((a : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [him]
    exact ht

private lemma continuousOn_horizontal_side {f : ℂ → ℂ} {σ' σ T b : ℝ}
    (hf : ContinuousOn f ([[σ', σ]] ×ℂ [[-T, T]]))
    (hσσ' : σ' ≤ σ) (hTT : -T ≤ T) (hb0 : -T ≤ b) (hb1 : b ≤ T) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + (b : ℂ) * Complex.I)) (Set.uIcc σ' σ) := by
  apply hf.comp' (by fun_prop) ?_
  intro x hx
  rw [Complex.mem_reProdIm]
  constructor
  · have hre : ((x : ℂ) + (b : ℂ) * Complex.I).re = x := by simp
    rw [hre]
    exact hx
  · have him : ((x : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [him]
    have : b ∈ Set.Icc (-T) T := ⟨hb0, hb1⟩
    rw [Set.uIcc_of_le hTT]
    exact this

private lemma intervalIntegral_add_of_continuousOn {u v : ℝ → ℂ} {a b : ℝ}
    (hu : ContinuousOn u (Set.uIcc a b)) (hv : ContinuousOn v (Set.uIcc a b)) :
    (∫ t in a..b, (u t + v t)) = (∫ t in a..b, u t) + (∫ t in a..b, v t) :=
  intervalIntegral.integral_add hu.intervalIntegrable hv.intervalIntegrable

/-- 一般简单极点矩形留数公式：
若 `g` 在闭矩形 `[σ', σ] × [-T, T]` 上复可微，极点 `p` 位于矩形内部，
则 `g(s) + c / (s - p)` 沿逆时针矩形边界的积分为 `2πi c`。 -/
theorem rectBoundaryIntegral_add_simplePole {g : ℂ → ℂ} {p c : ℂ} {σ' σ T : ℝ}
    (hx0 : σ' < p.re) (hx1 : p.re < σ) (hy0 : -T < p.im) (hy1 : p.im < T)
    (hg : DifferentiableOn ℂ g ([[σ', σ]] ×ℂ [[-T, T]])) :
    rectBoundaryIntegral (fun s => g s + c / (s - p)) σ' σ T =
      2 * Real.pi * Complex.I * c := by
  have hσσ' : σ' ≤ σ := by linarith
  have hTT : -T ≤ T := by linarith
  have hgcont : ContinuousOn g ([[σ', σ]] ×ℂ [[-T, T]]) := hg.continuousOn
  have hgR : ContinuousOn (fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I))
      (Set.uIcc (-T) T) :=
    continuousOn_vertical_side hgcont hσσ' hTT hσσ' le_rfl
  have hgL : ContinuousOn (fun t : ℝ => g ((σ' : ℂ) + (t : ℂ) * Complex.I))
      (Set.uIcc (-T) T) :=
    continuousOn_vertical_side hgcont hσσ' hTT le_rfl hσσ'
  have hgT : ContinuousOn (fun x : ℝ => g ((x : ℂ) + (T : ℂ) * Complex.I))
      (Set.uIcc σ' σ) :=
    continuousOn_horizontal_side hgcont hσσ' hTT hTT le_rfl
  have hgB : ContinuousOn (fun x : ℝ => g ((x : ℂ) - (T : ℂ) * Complex.I))
      (Set.uIcc σ' σ) := by
    have h := continuousOn_horizontal_side hgcont hσσ' hTT le_rfl hTT (b := -T)
    simpa [sub_eq_add_neg] using h
  have hsR : ContinuousOn
      (fun t : ℝ => c / (((σ : ℂ) + (t : ℂ) * Complex.I) - p)) (Set.uIcc (-T) T) := by
    refine ContinuousOn.div (f := fun _ : ℝ => c)
      (g := fun t : ℝ => ((σ : ℂ) + (t : ℂ) * Complex.I) - p) continuousOn_const ?_ ?_
    · exact (by fun_prop : Continuous (fun t : ℝ =>
        ((σ : ℂ) + (t : ℂ) * Complex.I) - p)).continuousOn
    · intro t _ hzero
      have hre := congrArg Complex.re hzero
      simp at hre
      exact (ne_of_gt hx1) (by linarith)
  have hsL : ContinuousOn
      (fun t : ℝ => c / (((σ' : ℂ) + (t : ℂ) * Complex.I) - p)) (Set.uIcc (-T) T) := by
    refine ContinuousOn.div (f := fun _ : ℝ => c)
      (g := fun t : ℝ => ((σ' : ℂ) + (t : ℂ) * Complex.I) - p) continuousOn_const ?_ ?_
    · exact (by fun_prop : Continuous (fun t : ℝ =>
        ((σ' : ℂ) + (t : ℂ) * Complex.I) - p)).continuousOn
    · intro t _ hzero
      have hre := congrArg Complex.re hzero
      simp at hre
      exact (ne_of_lt hx0) (by linarith)
  have hsT : ContinuousOn
      (fun x : ℝ => c / (((x : ℂ) + (T : ℂ) * Complex.I) - p)) (Set.uIcc σ' σ) := by
    refine ContinuousOn.div (f := fun _ : ℝ => c)
      (g := fun x : ℝ => ((x : ℂ) + (T : ℂ) * Complex.I) - p) continuousOn_const ?_ ?_
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        ((x : ℂ) + (T : ℂ) * Complex.I) - p)).continuousOn
    · intro x _ hzero
      have him := congrArg Complex.im hzero
      simp at him
      exact (ne_of_gt hy1) (by linarith)
  have hsB : ContinuousOn
      (fun x : ℝ => c / (((x : ℂ) - (T : ℂ) * Complex.I) - p)) (Set.uIcc σ' σ) := by
    refine ContinuousOn.div (f := fun _ : ℝ => c)
      (g := fun x : ℝ => ((x : ℂ) - (T : ℂ) * Complex.I) - p) continuousOn_const ?_ ?_
    · exact (by fun_prop : Continuous (fun x : ℝ =>
        ((x : ℂ) - (T : ℂ) * Complex.I) - p)).continuousOn
    · intro x _ hzero
      have him := congrArg Complex.im hzero
      simp at him
      exact (ne_of_lt hy0) (by linarith)
  have hsplitR : (∫ t in (-T)..T,
      (g ((σ : ℂ) + (t : ℂ) * Complex.I) +
        c / (((σ : ℂ) + (t : ℂ) * Complex.I) - p)) * Complex.I) =
      (∫ t in (-T)..T, g ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) +
        ∫ t in (-T)..T, c / (((σ : ℂ) + (t : ℂ) * Complex.I) - p) * Complex.I := by
    simp_rw [add_mul]
    exact intervalIntegral_add_of_continuousOn (hgR.mul continuousOn_const)
      (hsR.mul continuousOn_const)
  have hsplitL : (∫ t in (-T)..T,
      (g ((σ' : ℂ) + (t : ℂ) * Complex.I) +
        c / (((σ' : ℂ) + (t : ℂ) * Complex.I) - p)) * Complex.I) =
      (∫ t in (-T)..T, g ((σ' : ℂ) + (t : ℂ) * Complex.I) * Complex.I) +
        ∫ t in (-T)..T, c / (((σ' : ℂ) + (t : ℂ) * Complex.I) - p) * Complex.I := by
    simp_rw [add_mul]
    exact intervalIntegral_add_of_continuousOn (hgL.mul continuousOn_const)
      (hsL.mul continuousOn_const)
  have hsplitT : (∫ x in σ'..σ,
      (g ((x : ℂ) + (T : ℂ) * Complex.I) +
        c / (((x : ℂ) + (T : ℂ) * Complex.I) - p))) =
      (∫ x in σ'..σ, g ((x : ℂ) + (T : ℂ) * Complex.I)) +
        ∫ x in σ'..σ, c / (((x : ℂ) + (T : ℂ) * Complex.I) - p) :=
    intervalIntegral_add_of_continuousOn hgT hsT
  have hsplitB : (∫ x in σ'..σ,
      (g ((x : ℂ) - (T : ℂ) * Complex.I) +
        c / (((x : ℂ) - (T : ℂ) * Complex.I) - p))) =
      (∫ x in σ'..σ, g ((x : ℂ) - (T : ℂ) * Complex.I)) +
        ∫ x in σ'..σ, c / (((x : ℂ) - (T : ℂ) * Complex.I) - p) :=
    intervalIntegral_add_of_continuousOn hgB hsB
  have hsplit : rectBoundaryIntegral (fun s => g s + c / (s - p)) σ' σ T =
      rectBoundaryIntegral g σ' σ T +
        rectBoundaryIntegral (fun s => c / (s - p)) σ' σ T := by
    unfold rectBoundaryIntegral
    rw [hsplitR, hsplitT, hsplitL, hsplitB]
    ring
  have hgzero : rectBoundaryIntegral g σ' σ T = 0 :=
    rectBoundaryIntegral_eq_zero_of_differentiableOn hg
  have hsing : rectBoundaryIntegral (fun s => c / (s - p)) σ' σ T =
      2 * Real.pi * Complex.I * c := by
    have hfun : (fun s : ℂ => c / (s - p)) = fun s => c * (s - p)⁻¹ := by
      funext s; rw [div_eq_mul_inv]
    rw [hfun, rectBoundaryIntegral_const_mul,
      rectBoundaryIntegral_inv_sub hx0 hx1 hy0 hy1]
    ring
  rw [hsplit, hgzero, hsing, zero_add]

/-- 将一般简单极点留数公式包装为 `HasRectResidueFormula` 接口实例。 -/
theorem hasRectResidueFormula_of_simplePole {g : ℂ → ℂ} {p c : ℂ} {σ' σ T : ℝ}
    (hx0 : σ' < p.re) (hx1 : p.re < σ) (hy0 : -T < p.im) (hy1 : p.im < T)
    (hg : DifferentiableOn ℂ g ([[σ', σ]] ×ℂ [[-T, T]])) :
    HasRectResidueFormula (fun s => g s + c / (s - p)) σ' σ T {p} (fun _ => c) := by
  unfold HasRectResidueFormula
  rw [rectBoundaryIntegral_add_simplePole hx0 hx1 hy0 hy1 hg]
  simp [mul_comm]

private lemma mem_rect_vertical {σ' σ T a : ℝ} (hσσ' : σ' ≤ σ)
    (ha0 : σ' ≤ a) (ha1 : a ≤ σ) {t : ℝ} (ht : t ∈ Set.uIcc (-T) T) :
    ((a : ℂ) + (t : ℂ) * Complex.I) ∈ [[σ', σ]] ×ℂ [[-T, T]] := by
  rw [Complex.mem_reProdIm]
  constructor
  · have hre : ((a : ℂ) + (t : ℂ) * Complex.I).re = a := by simp
    rw [hre]
    have : a ∈ Set.Icc σ' σ := ⟨ha0, ha1⟩
    rw [Set.uIcc_of_le hσσ']
    exact this
  · have him : ((a : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [him]
    exact ht

private lemma mem_rect_horizontal {σ' σ T b : ℝ} (hσσ' : σ' ≤ σ) (hTT : -T ≤ T)
    (hb0 : -T ≤ b) (hb1 : b ≤ T) {x : ℝ} (hx : x ∈ Set.uIcc σ' σ) :
    ((x : ℂ) + (b : ℂ) * Complex.I) ∈ [[σ', σ]] ×ℂ [[-T, T]] := by
  rw [Complex.mem_reProdIm]
  constructor
  · have hre : ((x : ℂ) + (b : ℂ) * Complex.I).re = x := by simp
    rw [hre]
    exact hx
  · have him : ((x : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [him]
    have : b ∈ Set.Icc (-T) T := ⟨hb0, hb1⟩
    rw [Set.uIcc_of_le hTT]
    exact this

/-- 一般简单极点矩形留数公式（任意函数版本）：
若 `g` 在闭矩形上复可微，极点 `p` 位于矩形内部，且 `f` 在矩形内除 `p` 外满足
`f(s) = g(s) + c / (s - p)`，则 `f` 沿逆时针矩形边界的积分为 `2πi c`。 -/
theorem rectBoundaryIntegral_simplePole {f g : ℂ → ℂ} {p c : ℂ} {σ' σ T : ℝ}
    (hx0 : σ' < p.re) (hx1 : p.re < σ) (hy0 : -T < p.im) (hy1 : p.im < T)
    (hg : DifferentiableOn ℂ g ([[σ', σ]] ×ℂ [[-T, T]]))
    (hfg : ∀ s ∈ [[σ', σ]] ×ℂ [[-T, T]], s ≠ p → f s = g s + c / (s - p)) :
    rectBoundaryIntegral f σ' σ T = 2 * Real.pi * Complex.I * c := by
  have hσσ' : σ' ≤ σ := by linarith
  have hTT : -T ≤ T := by linarith
  have hR : (∫ t in (-T)..T, f ((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.I) =
      ∫ t in (-T)..T,
        (g ((σ : ℂ) + (t : ℂ) * Complex.I) +
          c / (((σ : ℂ) + (t : ℂ) * Complex.I) - p)) * Complex.I := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have hmem := mem_rect_vertical hσσ' hσσ' le_rfl ht
    have hne : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ p := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [hfg _ hmem hne]
  have hL : (∫ t in (-T)..T, f ((σ' : ℂ) + (t : ℂ) * Complex.I) * Complex.I) =
      ∫ t in (-T)..T,
        (g ((σ' : ℂ) + (t : ℂ) * Complex.I) +
          c / (((σ' : ℂ) + (t : ℂ) * Complex.I) - p)) * Complex.I := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have hmem := mem_rect_vertical hσσ' le_rfl hσσ' ht
    have hne : ((σ' : ℂ) + (t : ℂ) * Complex.I) ≠ p := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [hfg _ hmem hne]
  have hT : (∫ x in σ'..σ, f ((x : ℂ) + (T : ℂ) * Complex.I)) =
      ∫ x in σ'..σ,
        (g ((x : ℂ) + (T : ℂ) * Complex.I) +
          c / (((x : ℂ) + (T : ℂ) * Complex.I) - p)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    have hmem := mem_rect_horizontal hσσ' hTT hTT le_rfl hx
    have hne : ((x : ℂ) + (T : ℂ) * Complex.I) ≠ p := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [hfg _ hmem hne]
  have hB : (∫ x in σ'..σ, f ((x : ℂ) - (T : ℂ) * Complex.I)) =
      ∫ x in σ'..σ,
        (g ((x : ℂ) - (T : ℂ) * Complex.I) +
          c / (((x : ℂ) - (T : ℂ) * Complex.I) - p)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    have hmem : ((x : ℂ) - (T : ℂ) * Complex.I) ∈ [[σ', σ]] ×ℂ [[-T, T]] := by
      have h := mem_rect_horizontal hσσ' hTT le_rfl hTT (b := -T) hx
      simpa [sub_eq_add_neg] using h
    have hne : ((x : ℂ) - (T : ℂ) * Complex.I) ≠ p := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    rw [hfg _ hmem hne]
  have heq : rectBoundaryIntegral f σ' σ T =
      rectBoundaryIntegral (fun s => g s + c / (s - p)) σ' σ T := by
    unfold rectBoundaryIntegral
    rw [hR, hT, hL, hB]
  rw [heq]
  exact rectBoundaryIntegral_add_simplePole hx0 hx1 hy0 hy1 hg

/-- 将任意函数版简单极点留数公式包装为 `HasRectResidueFormula` 接口实例。 -/
theorem hasRectResidueFormula_simplePole {f g : ℂ → ℂ} {p c : ℂ} {σ' σ T : ℝ}
    (hx0 : σ' < p.re) (hx1 : p.re < σ) (hy0 : -T < p.im) (hy1 : p.im < T)
    (hg : DifferentiableOn ℂ g ([[σ', σ]] ×ℂ [[-T, T]]))
    (hfg : ∀ s ∈ [[σ', σ]] ×ℂ [[-T, T]], s ≠ p → f s = g s + c / (s - p)) :
    HasRectResidueFormula f σ' σ T {p} (fun _ => c) := by
  unfold HasRectResidueFormula
  rw [rectBoundaryIntegral_simplePole hx0 hx1 hy0 hy1 hg hfg]
  simp [mul_comm]

end RectResidueAux

end

end AnalyticNT
