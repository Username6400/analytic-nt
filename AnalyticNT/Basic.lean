import Mathlib

/-!
# 基础定义

对应 ProofMesh 任务 `L-goldbach-blue-linnik-short-two-power-variance` 中的核心对象：
- 加权素数指数和 `weightedPrimeExpSum`
- 加权素数余弦核 `weightedCosKernel`
- 大弧邻域 `majorArcSet`
- 余弦频带能量 `cosineVariance`
-/

open scoped BigOperators

namespace AnalyticNT

noncomputable section

/-- 素数权重：素数取自然对数，否则取 0。 -/
def primeWeight (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p : ℝ) else 0

/-- 加权素数指数和 ∑_{p < N} w(p) exp(2πi p x)。 -/
def weightedPrimeExpSum (N : ℕ) (x : ℝ) : ℂ :=
  ∑ p ∈ Finset.range N,
    (primeWeight p : ℂ) * Complex.exp ((((p : ℝ) * 2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- 加权素数余弦核 H(N, k, x)。 -/
def weightedCosKernel (N : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  ∑ p ∈ Finset.range N, ∑ r ∈ Finset.range N,
    primeWeight p * primeWeight r *
      Real.cos (((((p : ℤ) - r - k : ℤ) : ℝ) * 2 * Real.pi) * x)

/-- 大弧邻域 M(N)，其中 Q(N) = 2^(⌊log₂ N⌋ / 20)。 -/
def majorArcSet (N : ℕ) : Set ℝ :=
  let Q : ℕ := 2 ^ (Nat.log 2 N / 20)
  ⋃ q ∈ Finset.Icc 1 Q, ⋃ a : ℤ,
    {x : ℝ | |x - (a : ℝ) / (q : ℝ)| * (N : ℝ) ≤ (Q : ℝ)}

/-- 频带余弦能量 R(n, V, f)。 -/
def cosineVariance (n : ℕ) (V : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ h ∈ Finset.range n,
    (∫ x in V, f x * Real.cos (2 * Real.pi * ((h : ℝ) + 1) * x)) ^ 2

end

end AnalyticNT
