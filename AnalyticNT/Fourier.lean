import AnalyticNT.Basic

/-!
# Fourier 恒等式

已在 ProofMesh Host 的 Lean 验证器上编译通过的辅助引理：
`weightedCosKernel N 0 x` 等于加权素数指数和的模平方 `Complex.normSq`，从而非负。

后续可在此模块继续补充：
- 全圆余弦系数 `∫₀¹ H(N, 0, x) cos(2π h x) dx = ∑_{p-r=h} w(p)w(r)`
- 有限 Fourier 正交性、Parseval 恒等式等。
-/

open scoped BigOperators

namespace AnalyticNT

lemma pmH_eq (N : ℕ) (x : ℝ) :
    (∑ p ∈ Finset.range N, ∑ r ∈ Finset.range N,
      (if p.Prime then Real.log (p : ℝ) else 0) *
      (if r.Prime then Real.log (r : ℝ) else 0) *
      Real.cos (((p : ℝ) - (r : ℝ)) * 2 * Real.pi * x))
    = Complex.normSq (∑ p ∈ Finset.range N,
        (((if p.Prime then Real.log (p : ℝ) else 0) : ℝ) : ℂ) *
          Complex.exp (((p : ℝ) * 2 * Real.pi * x : ℝ) * Complex.I)) := by
  let w : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
  let θ : ℕ → ℝ := fun p => (p : ℝ) * 2 * Real.pi * x
  have hre : ∀ p : ℕ,
      ((w p : ℂ) * Complex.exp (((θ p : ℝ) : ℂ) * Complex.I)).re = w p * Real.cos (θ p) := by
    intro p
    rw [Complex.mul_re]
    simp [Complex.exp_ofReal_mul_I_re]
  have him : ∀ p : ℕ,
      ((w p : ℂ) * Complex.exp (((θ p : ℝ) : ℂ) * Complex.I)).im = w p * Real.sin (θ p) := by
    intro p
    rw [Complex.mul_im]
    simp [Complex.exp_ofReal_mul_I_im]
  have hnorm :
      Complex.normSq (∑ p ∈ Finset.range N,
          (w p : ℂ) * Complex.exp (((θ p : ℝ) : ℂ) * Complex.I))
      = (∑ p ∈ Finset.range N, w p * Real.cos (θ p)) ^ 2
        + (∑ p ∈ Finset.range N, w p * Real.sin (θ p)) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.re_sum, Complex.im_sum, hre, him, sq]
  change (∑ p ∈ Finset.range N, ∑ r ∈ Finset.range N,
      w p * w r * Real.cos (((p : ℝ) - (r : ℝ)) * 2 * Real.pi * x))
    = Complex.normSq (∑ p ∈ Finset.range N,
        (w p : ℂ) * Complex.exp (((θ p : ℝ) : ℂ) * Complex.I))
  rw [hnorm]
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hθ : θ p - θ r = ((p : ℝ) - (r : ℝ)) * 2 * Real.pi * x := by
    simp only [θ]; ring
  symm
  calc
    (w p * Real.cos (θ p)) * (w r * Real.cos (θ r)) +
        (w p * Real.sin (θ p)) * (w r * Real.sin (θ r))
        = w p * w r * (Real.cos (θ p) * Real.cos (θ r) + Real.sin (θ p) * Real.sin (θ r)) := by ring
    _ = w p * w r * Real.cos (θ p - θ r) := by rw [Real.cos_sub]
    _ = w p * w r * Real.cos (((p : ℝ) - (r : ℝ)) * 2 * Real.pi * x) := by rw [hθ]

lemma pmH_eq_target (N : ℕ) (x : ℝ) :
    (∑ p ∈ Finset.range N, ∑ r ∈ Finset.range N,
      (if p.Prime then Real.log (p : ℝ) else 0) *
      (if r.Prime then Real.log (r : ℝ) else 0) *
      Real.cos (((((p : ℤ) - r - (0 : ℤ) : ℤ) : ℝ) * 2 * Real.pi) * x))
    = Complex.normSq (∑ p ∈ Finset.range N,
        (((if p.Prime then Real.log (p : ℝ) else 0) : ℝ) : ℂ) *
          Complex.exp (((p : ℝ) * 2 * Real.pi * x : ℝ) * Complex.I)) := by
  have harg (p r : ℕ) :
      ((((p : ℤ) - r - (0 : ℤ) : ℤ) : ℝ) * 2 * Real.pi) * x
        = ((p : ℝ) - (r : ℝ)) * 2 * Real.pi * x := by
    push_cast
    ring
  calc
    (∑ p ∈ Finset.range N, ∑ r ∈ Finset.range N,
      (if p.Prime then Real.log (p : ℝ) else 0) *
      (if r.Prime then Real.log (r : ℝ) else 0) *
      Real.cos (((((p : ℤ) - r - (0 : ℤ) : ℤ) : ℝ) * 2 * Real.pi) * x))
      = (∑ p ∈ Finset.range N, ∑ r ∈ Finset.range N,
      (if p.Prime then Real.log (p : ℝ) else 0) *
      (if r.Prime then Real.log (r : ℝ) else 0) *
      Real.cos (((p : ℝ) - (r : ℝ)) * 2 * Real.pi * x)) := by
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro r _
        rw [harg p r]
    _ = _ := pmH_eq N x

lemma pmH_nonneg_target (N : ℕ) (x : ℝ) :
    0 ≤ (∑ p ∈ Finset.range N, ∑ r ∈ Finset.range N,
      (if p.Prime then Real.log (p : ℝ) else 0) *
      (if r.Prime then Real.log (r : ℝ) else 0) *
      Real.cos (((((p : ℤ) - r - (0 : ℤ) : ℤ) : ℝ) * 2 * Real.pi) * x)) := by
  rw [pmH_eq_target N x]
  exact Complex.normSq_nonneg _

/-- 利用 `Basic.lean` 中的定义重述恒等式：`weightedCosKernel N 0 x` 等于
加权素数指数和的模平方。 -/
lemma weightedCosKernel_zero_eq (N : ℕ) (x : ℝ) :
    weightedCosKernel N 0 x = Complex.normSq (weightedPrimeExpSum N x) := by
  unfold weightedCosKernel weightedPrimeExpSum primeWeight
  exact pmH_eq_target N x

/-- 加权素数余弦核在零频处非负。 -/
lemma weightedCosKernel_zero_nonneg (N : ℕ) (x : ℝ) :
    0 ≤ weightedCosKernel N 0 x := by
  rw [weightedCosKernel_zero_eq]
  exact Complex.normSq_nonneg _

end AnalyticNT
