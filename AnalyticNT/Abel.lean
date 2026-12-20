import Mathlib

/-!
# Abel 求和与分部求和（待实现）

计划包含：
- 有限和形式的 Abel 变换（分部求和恒等式）
- 连续区间上的分部积分与 Stieltjes 积分接口
- 素数计数函数与 von Mangoldt 加权和的转换
-/

open scoped BigOperators

namespace AnalyticNT

/-- 有限 Abel 求和（分部求和）恒等式：
对任意实数列 `a`、`f`，有
`∑_{k<n} a k * f (k+1) = (∑_{k<n} a k) * f n - ∑_{k<n} (∑_{i<k} a i) * (f (k+1) - f k)`。 -/
lemma sum_mul_eq_partial_sum (a f : ℕ → ℝ) :
    ∀ n : ℕ,
      (∑ k ∈ Finset.range n, a k * f (k + 1))
        = (∑ k ∈ Finset.range n, a k) * f n
          - ∑ k ∈ Finset.range n, (∑ i ∈ Finset.range k, a i) * (f (k + 1) - f k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => a k * f (k + 1)),
      Finset.sum_range_succ (fun k => a k),
      Finset.sum_range_succ (fun k => (∑ i ∈ Finset.range k, a i) * (f (k + 1) - f k)), ih]
    ring

end AnalyticNT
