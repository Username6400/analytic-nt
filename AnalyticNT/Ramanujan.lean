import Mathlib

/-!
# Ramanujan 和与除数函数估计（待实现）

计划包含：
- Ramanujan 和 `c_q(n)` 的定义与基本恒等式
- `q / φ(q)²` 的初等估计与有限和界
- 模 q 的周期函数 Fourier 展开工具
-/

open scoped BigOperators

namespace AnalyticNT

noncomputable section

/-- Ramanujan 和 `c_q(n)` 的余弦形式：
`∑_{1 ≤ a ≤ q, gcd(a,q)=1} cos(2π n a / q)`。 -/
def ramanujanSum (q n : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Real.cos ((n : ℝ) * 2 * Real.pi * ((a : ℝ) / (q : ℝ)))

lemma ramanujanSum_zero (q : ℕ) : ramanujanSum q 0 = (Nat.totient q : ℝ) := by
  unfold ramanujanSum
  simp [Nat.totient, Nat.coprime_comm]

lemma ramanujanSum_one (n : ℕ) : ramanujanSum 1 n = 1 := by
  simp [ramanujanSum]

lemma ramanujanSum_zero_modulus (n : ℕ) : ramanujanSum 0 n = 0 := by
  simp [ramanujanSum]

lemma ramanujanSum_period (q n : ℕ) (hq : 0 < q) :
    ramanujanSum q (n + q) = ramanujanSum q n := by
  unfold ramanujanSum
  apply Finset.sum_congr rfl
  intro a _
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hq)
  have hang : ((n + q : ℕ) : ℝ) * 2 * Real.pi * ((a : ℝ) / (q : ℝ))
      = (n : ℝ) * 2 * Real.pi * ((a : ℝ) / (q : ℝ)) + (a : ℤ) * (2 * Real.pi) := by
    push_cast
    field_simp
  rw [hang, Real.cos_add_int_mul_two_pi]

end

end AnalyticNT
