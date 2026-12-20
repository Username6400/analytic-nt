import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# 素数定理与算术级数素数定理

状态说明（基于 Mathlib v4.37.0）：
- 已有（定性/渐近形式）：`Mathlib.NumberTheory.LSeries.WeakPNT` 提供 PNT 与
  PNT in AP，本文件将其封装为 `pnt_in_ap`。
- 尚未有：带显式误差项或零点自由区域的 PNT / PNT-in-AP（如 Siegel–Walfisz 型估计）。
  这些定量工具仍需后续实现或作为显式假设引入。
-/

open Filter Asymptotics Finset
open scoped Topology

namespace AnalyticNT

/-- 算术级数素数定理（定性形式）：对与 `q` 互素的 `a`，区间 `(0, x]` 中满足
`p ≡ a [MOD q]` 的素数个数渐近于 `x / (φ(q) log x)`。 -/
theorem pnt_in_ap {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    (fun x : ℝ => (#{p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} : ℝ)) ~[atTop]
      fun x => x / ((Nat.totient q : ℝ) * Real.log x) :=
  Nat.isEquivalent_card_prime_modEq ha

/-- 带误差项的素数分布目标接口：Chebyshev `θ` 函数的 de la Vallée Poussin 型幂节省误差界
`|θ(x) - x| ≤ C x exp(-c √log x)`。这是后续需要从零点自由区域/显式公式证明的定理。 -/
def thetaPowerSavingErrorBound : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- 带误差项素数计数分布的目标接口：`π(x) - x/log x` 的幂节省误差界。 -/
def primeCountingPowerSavingErrorBound : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- 素数计数误差定义：`π(⌊x⌋) - x / log x`。 -/
noncomputable def primeCountingError (x : ℝ) : ℝ :=
  (Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x

/-- 一般误差转化：若 `f(x) / x → 1`，则对任意 `ε > 0`，最终 `|f(x) - x| ≤ ε x`。 -/
lemma error_eventually_le_mul_of_tendsto_div {f : ℝ → ℝ}
    (hf : Tendsto (fun x : ℝ => f x / x) atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |f x - x| ≤ ε * x := by
  have hsub : Tendsto (fun x : ℝ => f x / x - 1) atTop (𝓝 0) := by
    simpa using hf.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim : Tendsto (fun x : ℝ => |f x / x - 1|) atTop (𝓝 0) := by
    simpa [abs_zero] using hsub.abs
  have hev : ∀ᶠ x : ℝ in atTop, |f x / x - 1| < ε :=
    (tendsto_order.1 hlim).2 ε hε
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  have hx' : f x - x = x * (f x / x - 1) := by
    field_simp
  rw [hx', abs_mul, abs_of_pos hxpos]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.le hxpos.le

/-- 由弱素数定理得到的 `θ` 误差形式：对任意 `ε > 0`，最终 `|θ(x) - x| ≤ ε x`。 -/
theorem theta_error_eventually_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ ε * x :=
  error_eventually_le_mul_of_tendsto_div Chebyshev.tendsto_theta_div_atTop hε

/-- 由弱素数定理得到的 `ψ` 误差形式：对任意 `ε > 0`，最终 `|ψ(x) - x| ≤ ε x`。 -/
theorem psi_error_eventually_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤ ε * x :=
  error_eventually_le_mul_of_tendsto_div Chebyshev.tendsto_psi_div_atTop hε

/-- 初等显式误差界：对 `x ≥ 0`，有 `|θ(x) - x| ≤ x`（由 `0 ≤ θ(x) ≤ log 4 * x ≤ 2x`）。 -/
theorem abs_theta_sub_self_le {x : ℝ} (hx : 0 ≤ x) :
    |Chebyshev.theta x - x| ≤ x := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith
  have htheta_ub : Chebyshev.theta x ≤ 2 * x := by
    calc
      Chebyshev.theta x ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx
      _ ≤ 2 * x := by gcongr
  have htheta_lb : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
  rw [abs_le]
  constructor <;> linarith

/-- 弱素数定理的 `o(x)` 形式：`θ(x) - x = o(x)`。 -/
theorem thetaError_isLittleO_id :
    (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] id := by
  rw [isLittleO_id_iff_tendsto (f := fun x : ℝ => Chebyshev.theta x - x)
    (by simp [Chebyshev.theta_zero])]
  have h : Tendsto (fun x : ℝ => Chebyshev.theta x / x - 1) atTop (𝓝 0) := by
    simpa using Chebyshev.tendsto_theta_div_atTop.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  field_simp

/-- 弱素数定理的 `o(x)` 形式：`ψ(x) - x = o(x)`。 -/
theorem psiError_isLittleO_id :
    (fun x : ℝ => Chebyshev.psi x - x) =o[atTop] id := by
  rw [isLittleO_id_iff_tendsto (f := fun x : ℝ => Chebyshev.psi x - x)
    (by simp [Chebyshev.psi_zero])]
  have h : Tendsto (fun x : ℝ => Chebyshev.psi x / x - 1) atTop (𝓝 0) := by
    simpa using Chebyshev.tendsto_psi_div_atTop.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with x hx
  field_simp

/-- 由弱素数定理（`Nat.isEquivalent_primeCounting`）得到的素数计数误差形式：
对任意 `ε > 0`，最终 `|π(x) - x/log x| ≤ ε * (x/log x)`。 -/
theorem primeCounting_error_eventually_le_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |primeCountingError x| ≤ ε * (x / Real.log x) := by
  have hneq : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hdiv : Tendsto (fun x : ℝ =>
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hneq).1 Nat.isEquivalent_primeCounting
  have hsub : Tendsto (fun x : ℝ =>
      (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) - 1) atTop (𝓝 0) := by
    simpa using hdiv.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim : Tendsto (fun x : ℝ =>
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) - 1|) atTop (𝓝 0) := by
    simpa [abs_zero] using hsub.abs
  have hev : ∀ᶠ x : ℝ in atTop,
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) - 1| < ε :=
    (tendsto_order.1 hlim).2 ε hε
  filter_upwards [hev, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hgpos : 0 < x / Real.log x := div_pos (by linarith) hlog
  have hx' : primeCountingError x = (x / Real.log x) *
      ((Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) - 1) := by
    unfold primeCountingError
    field_simp
  rw [hx', abs_mul, abs_of_pos hgpos]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left hx.le hgpos.le

/-- `ψ` 的显式初等误差界：对 `x ≥ 1`，
`|ψ(x) - x| ≤ x + 2√x log x`。 -/
theorem abs_psi_sub_self_le {x : ℝ} (hx : 1 ≤ x) :
    |Chebyshev.psi x - x| ≤ x + 2 * Real.sqrt x * Real.log x := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hθ : |Chebyshev.theta x - x| ≤ x := abs_theta_sub_self_le hx0
  have hψθ_le : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x :=
    Chebyshev.psi_sub_theta_le hx
  have hψθ_abs : |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * Real.sqrt x * Real.log x := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
    exact hψθ_le
  have hsplit : Chebyshev.psi x - x =
      (Chebyshev.psi x - Chebyshev.theta x) + (Chebyshev.theta x - x) := by ring
  have hsum : |Chebyshev.psi x - x| ≤
      |Chebyshev.psi x - Chebyshev.theta x| + |Chebyshev.theta x - x| := by
    rw [hsplit]
    exact abs_add_le ..
  linarith

end AnalyticNT
