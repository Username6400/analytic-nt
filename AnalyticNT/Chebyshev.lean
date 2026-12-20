import Mathlib

/-!
# Chebyshev 型素数估计（待实现）

计划包含：
- `θ(x) = ∑_{p ≤ x} log p` 与 `ψ(x) = ∑_{n ≤ x} Λ(n)` 的定义
- 初等上下界 `c₁ x ≤ θ(x) ≤ c₂ x`
- 与加权素数指数和估计之间的接口
-/

open scoped BigOperators

namespace AnalyticNT

noncomputable section

/-- Chebyshev 第一函数 `θ(N) = ∑_{p < N} log p`。 -/
def chebyshevTheta (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter Nat.Prime, Real.log (p : ℝ)

lemma chebyshevTheta_nonneg (N : ℕ) : 0 ≤ chebyshevTheta N := by
  unfold chebyshevTheta
  apply Finset.sum_nonneg
  intro p hp
  have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
  exact Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)

lemma chebyshevTheta_mono {N M : ℕ} (h : N ≤ M) :
    chebyshevTheta N ≤ chebyshevTheta M := by
  unfold chebyshevTheta
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 h, hp.2⟩
  · intro p hp _
    have hp' : Nat.Prime p := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)

end

end AnalyticNT
