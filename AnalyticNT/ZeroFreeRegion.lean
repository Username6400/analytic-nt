import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# 零点自由区域接口（待证明）

Mathlib v4.37.0 已证明：
- `riemannZeta_ne_zero_of_one_le_re`：`riemannZeta` 在 `Re s ≥ 1` 非零；
- `DirichletCharacter.LFunction_ne_zero_of_one_le_re`：Dirichlet L-函数在 `Re s ≥ 1` 非零
  （非主特征，或 `s ≠ 1`）。

尚未提供：`Re s < 1` 的经典 de la Vallée Poussin 型零点自由区域。
本文件给出参数化接口、单调性与已有基线封装。
-/

open Complex

namespace AnalyticNT

noncomputable section

/-- 参数化的 Riemann zeta 零点自由区域：
`0 < c` 且 `1 - c / log(|Im s| + 2) ≤ Re s` 且 `s ≠ 1` 时 `ζ(s) ≠ 0`。 -/
def RiemannZetaZeroFreeWith (c : ℝ) : Prop :=
  0 < c ∧
    ∀ s : ℂ, s ≠ 1 →
      1 - c / Real.log (|s.im| + 2) ≤ s.re → riemannZeta s ≠ 0

/-- Riemann zeta 的经典零点自由区域目标接口。 -/
def riemannZetaZeroFreeRegion : Prop :=
  ∃ c : ℝ, RiemannZetaZeroFreeWith c

lemma RiemannZetaZeroFreeWith.mono {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (h : RiemannZetaZeroFreeWith d) : RiemannZetaZeroFreeWith c := by
  refine ⟨hc, fun s hs hre => h.2 s hs ?_⟩
  have hlog : 0 < Real.log (|s.im| + 2) := by
    apply Real.log_pos
    have h' : (0 : ℝ) ≤ |s.im| := abs_nonneg _
    linarith
  have hdiv : c / Real.log (|s.im| + 2) ≤ d / Real.log (|s.im| + 2) := by
    gcongr
  linarith

/-- 参数化的 Dirichlet L-函数零点自由区域。 -/
def DirichletLZeroFreeWith (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (c : ℝ) : Prop :=
  0 < c ∧
    ∀ s : ℂ, s ≠ 1 →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
        DirichletCharacter.LFunction χ s ≠ 0

/-- Dirichlet L-函数零点自由区域目标接口。 -/
def dirichletLZeroFreeRegion (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ c : ℝ, DirichletLZeroFreeWith N χ c

lemma DirichletLZeroFreeWith.mono {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (h : DirichletLZeroFreeWith N χ d) :
    DirichletLZeroFreeWith N χ c := by
  refine ⟨hc, fun s hs hre => h.2 s hs ?_⟩
  have hlog : 0 < Real.log (|s.im| + 2) := by
    apply Real.log_pos
    have h' : (0 : ℝ) ≤ |s.im| := abs_nonneg _
    linarith
  have hdiv : c / Real.log (|s.im| + 2) ≤ d / Real.log (|s.im| + 2) := by
    gcongr
  linarith

/-- Mathlib 基线：`Re s ≥ 1` 时 Riemann zeta 非零。 -/
theorem riemannZeta_ne_zero_of_one_le_re' {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- Mathlib 基线：`Re s ≥ 1` 时 Dirichlet L-函数在 `s ≠ 1`（或非主特征）处非零。 -/
theorem dirichletL_ne_zero_of_one_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) hχs hs

end

end AnalyticNT
