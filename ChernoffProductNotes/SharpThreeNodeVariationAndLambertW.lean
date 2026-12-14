import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Sharp three-node variation bounds, a discrete Hopf curvature criterion, and the real Lambert W function

This file collects three self-contained pieces of elementary real analysis.

## 1. Sharp variation of three-node scale families

Let `A > 0`. A finite family of weights `c j` attached to scale nodes `α j ∈ [0, A]` is called
*tangent* if it satisfies the moment conditions
`∑ c j = 1`, `∑ c j * α j = 0`, `∑ c j * α j ^ 2 = -2`.
These are the conditions under which the combination `∑ c j M_{α j s}` of dilation operators
matches the negative square of the Ornstein–Uhlenbeck generator to second order.
We determine the exact minimum of the total variation `∑ |c j|`:
* for `0 < A ≤ 2` the minimum equals `16 / A ^ 2 - 1`, attained on the grid `0 < A / 2 < A`;
* for `2 ≤ A` the minimum equals `1 + 4 / (A ^ 2 - 2)`, attained on the grid `0 < 2 / A < A`
  (the node `0` carrying zero weight).
The two formulas agree at `A = 2`, where the minimum `3` is realised by `2 M_s - M_{2s}`.
Lower bounds are obtained from explicit dual quadratic certificates `q` with `|q| ≤ 1` on `[0, A]`
(linear programming duality, as in the classical Chebyshev extremal problems). In particular the bound
`1 + 4 / (A ^ 2 - 2)` is *not* valid for `√2 < A < 2`, and for `A = 3 / 2` the exact minimum is
`55 / 9`; the value `7` is the variation of the particular grid `0 < 1 < 3 / 2`.

## 2. A discrete Hopf curvature criterion

For a polynomial `p(z) = ∑ c k z ^ k` in a semigroup step with `∑ c k = 1` and `∑ k ^ 2 c k = -2`,
the real part of the symbol, `R(θ) = ∑ c k cos (k θ)`, satisfies `R(0) = 1` but has positive curvature
at `θ = 0`. Hence `R(θ) > 1` for all small `θ ≠ 0`, which violates the von Neumann stability
condition `|p(e^{iθ})| ≤ 1` (compare the Hopf boundary point lemma and von Neumann stability analysis).
We prove an explicit radius, the cosine form of the quadratic symbol on `(0, π)`, and show by the
example `2 z - z ^ 2` that `R(θ) > 1` can fail away from `θ = 0`.

## 3. The principal branch of the real Lambert W function

The map `w ↦ w e^w` is a strictly increasing bijection of `[0, ∞)` onto itself. Its inverse `W₀`
is constructed via the intermediate value theorem, and we prove the defining identity, uniqueness,
strict monotonicity and the classical two-sided estimate
`log x - log (log x) ≤ W₀(x) ≤ log x` for `x ≥ e`.

## References

* R. M. Corless, G. H. Gonnet, D. E. G. Hare, D. J. Jeffrey, D. E. Knuth,
  *On the Lambert W function*, Adv. Comput. Math. 5 (1996), 329–359.
* J. G. Charney, R. Fjørtoft, J. von Neumann, *Numerical integration of the barotropic vorticity
  equation*, Tellus 2 (1950), 237–254 (von Neumann stability analysis).
* E. Hopf, *A remark on linear elliptic differential equations of second order*,
  Proc. Amer. Math. Soc. 3 (1952), 791–793 (boundary point lemma).
* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990 (extremal problems and duality).
-/

open scoped BigOperators

namespace ChernoffProductNotes.ThreeNodeLambert

/-! ## 1. Sharp variation of tangent scale families -/

/-- Weak duality: any quadratic `q(α) = y₀ + y₁ α + y₂ α²` bounded by `1` in absolute value on the
nodes yields the lower bound `y₀ - 2 y₂` for the total variation of a tangent family. -/
theorem dual_certificate_bound {m : ℕ} (c α : Fin m → ℝ) (y₀ y₁ y₂ : ℝ)
    (hq : ∀ j, |y₀ + y₁ * α j + y₂ * α j ^ 2| ≤ 1)
    (h0 : ∑ j, c j = 1) (h1 : ∑ j, c j * α j = 0) (h2 : ∑ j, c j * α j ^ 2 = -2) :
    y₀ - 2 * y₂ ≤ ∑ j, |c j| := by
  have hval : ∑ j, c j * (y₀ + y₁ * α j + y₂ * α j ^ 2) = y₀ - 2 * y₂ := by
    have hpt : ∀ j, c j * (y₀ + y₁ * α j + y₂ * α j ^ 2) =
        y₀ * c j + y₁ * (c j * α j) + y₂ * (c j * α j ^ 2) := fun j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, h2]
    ring
  rw [← hval]
  apply Finset.sum_le_sum
  intro j _
  calc c j * (y₀ + y₁ * α j + y₂ * α j ^ 2)
      ≤ |c j * (y₀ + y₁ * α j + y₂ * α j ^ 2)| := le_abs_self _
    _ = |c j| * |y₀ + y₁ * α j + y₂ * α j ^ 2| := abs_mul _ _
    _ ≤ |c j| * 1 := mul_le_mul_of_nonneg_left (hq j) (abs_nonneg _)
    _ = |c j| := mul_one _

/-- Lower bound in the short-range regime `0 < A ≤ 2` (in fact valid for every `A > 0`):
`∑ |c j| ≥ 16 / A ^ 2 - 1`. The certificate is `q(α) = -1 + 8 α / A - 8 α² / A²`,
which equioscillates at `0, A / 2, A`. -/
theorem variation_lower_bound_short {m : ℕ} (A : ℝ) (hA : 0 < A) (c α : Fin m → ℝ)
    (hα_lo : ∀ j, 0 ≤ α j) (hα_hi : ∀ j, α j ≤ A)
    (h0 : ∑ j, c j = 1) (h1 : ∑ j, c j * α j = 0) (h2 : ∑ j, c j * α j ^ 2 = -2) :
    16 / A ^ 2 - 1 ≤ ∑ j, |c j| := by
  have h := dual_certificate_bound c α (-1) (8 / A) (-8 / A ^ 2) ?_ h0 h1 h2
  · have he : (-1 : ℝ) - 2 * (-8 / A ^ 2) = 16 / A ^ 2 - 1 := by ring
    linarith
  · intro j
    set t := α j / A with ht
    have ht0 : 0 ≤ t := div_nonneg (hα_lo j) hA.le
    have ht1 : t ≤ 1 := (div_le_one hA).mpr (hα_hi j)
    have hq : (-1 : ℝ) + 8 / A * α j + -8 / A ^ 2 * α j ^ 2 = -1 + 8 * t - 8 * t ^ 2 := by
      rw [ht]; field_simp; ring
    rw [hq, abs_le]
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (1 - 2 * t)]

/-- Lower bound in the long-range regime `A ≥ 2`: `∑ |c j| ≥ 1 + 4 / (A ^ 2 - 2)`.
The certificate is `q(α) = 1 - 2 (A α - 2)² / (A² - 2)²`, peaking at `α = 2 / A`. -/
theorem variation_lower_bound_long {m : ℕ} (A : ℝ) (hA : 2 ≤ A) (c α : Fin m → ℝ)
    (hα_lo : ∀ j, 0 ≤ α j) (hα_hi : ∀ j, α j ≤ A)
    (h0 : ∑ j, c j = 1) (h1 : ∑ j, c j * α j = 0) (h2 : ∑ j, c j * α j ^ 2 = -2) :
    1 + 4 / (A ^ 2 - 2) ≤ ∑ j, |c j| := by
  have hD : 0 < A ^ 2 - 2 := by nlinarith
  have hDne : A ^ 2 - 2 ≠ 0 := hD.ne'
  have h := dual_certificate_bound c α (1 - 8 / (A ^ 2 - 2) ^ 2) (8 * A / (A ^ 2 - 2) ^ 2)
    (-2 * A ^ 2 / (A ^ 2 - 2) ^ 2) ?_ h0 h1 h2
  · have he : (1 - 8 / (A ^ 2 - 2) ^ 2) - 2 * (-2 * A ^ 2 / (A ^ 2 - 2) ^ 2)
        = 1 + 4 / (A ^ 2 - 2) := by
      field_simp; ring
    linarith
  · intro j
    have hq : (1 - 8 / (A ^ 2 - 2) ^ 2) + 8 * A / (A ^ 2 - 2) ^ 2 * α j
        + -2 * A ^ 2 / (A ^ 2 - 2) ^ 2 * α j ^ 2
        = 1 - 2 * (A * α j - 2) ^ 2 / (A ^ 2 - 2) ^ 2 := by
      field_simp; ring
    have hlo : -(A ^ 2 - 2) ≤ A * α j - 2 := by nlinarith [hα_lo j]
    have hhi : A * α j - 2 ≤ A ^ 2 - 2 := by nlinarith [hα_hi j]
    have hsq : (A * α j - 2) ^ 2 ≤ (A ^ 2 - 2) ^ 2 := by nlinarith
    have hfrac : 2 * (A * α j - 2) ^ 2 / (A ^ 2 - 2) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hfrac0 : 0 ≤ 2 * (A * α j - 2) ^ 2 / (A ^ 2 - 2) ^ 2 := by positivity
    rw [hq, abs_le]
    constructor <;> linarith

/-- The sharp minimal variation as a function of the range `A`. -/
noncomputable def sharpMinVariation (A : ℝ) : ℝ :=
  if A ≤ 2 then 16 / A ^ 2 - 1 else 1 + 4 / (A ^ 2 - 2)

lemma sharpMinVariation_of_le_two {A : ℝ} (h : A ≤ 2) :
    sharpMinVariation A = 16 / A ^ 2 - 1 := by
  simp [sharpMinVariation, h]

lemma sharpMinVariation_of_two_le {A : ℝ} (h : 2 ≤ A) :
    sharpMinVariation A = 1 + 4 / (A ^ 2 - 2) := by
  rcases eq_or_lt_of_le h with h' | h'
  · subst h'; norm_num [sharpMinVariation]
  · simp [sharpMinVariation, not_le.mpr h']

/-- The sharp lower bound for every finite tangent family on `[0, A]`, `A > 0`. -/
theorem sharp_variation_lower_bound {m : ℕ} (A : ℝ) (hA : 0 < A) (c α : Fin m → ℝ)
    (hα_lo : ∀ j, 0 ≤ α j) (hα_hi : ∀ j, α j ≤ A)
    (h0 : ∑ j, c j = 1) (h1 : ∑ j, c j * α j = 0) (h2 : ∑ j, c j * α j ^ 2 = -2) :
    sharpMinVariation A ≤ ∑ j, |c j| := by
  by_cases h : A ≤ 2
  · rw [sharpMinVariation_of_le_two h]
    exact variation_lower_bound_short A hA c α hα_lo hα_hi h0 h1 h2
  · rw [sharpMinVariation_of_two_le (le_of_not_ge h)]
    exact variation_lower_bound_long A (le_of_not_ge h) c α hα_lo hα_hi h0 h1 h2

/-- The set of total variations of admissible three-node grids `0 ≤ α₀ < α₁ < α₂ ≤ A`
carrying a tangent family of weights. -/
def threeNodeVariations (A : ℝ) : Set ℝ :=
  {s | ∃ α c : Fin 3 → ℝ, 0 ≤ α 0 ∧ α 0 < α 1 ∧ α 1 < α 2 ∧ α 2 ≤ A ∧
    ∑ j, c j = 1 ∧ ∑ j, c j * α j = 0 ∧ ∑ j, c j * α j ^ 2 = -2 ∧ s = ∑ j, |c j|}

/-- Attainment in the short-range regime: the grid `0 < A / 2 < A` with weights
`(1 - 4 / A², 8 / A², -4 / A²)` has variation `16 / A² - 1`. -/
theorem short_grid_mem (A : ℝ) (hA : 0 < A) (hA2 : A ≤ 2) :
    16 / A ^ 2 - 1 ∈ threeNodeVariations A := by
  have hA2' : A ^ 2 ≤ 4 := by nlinarith
  have hApos : 0 < A ^ 2 := by positivity
  have hc0 : 1 - 4 / A ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hApos]; linarith
  refine ⟨![0, A / 2, A], ![1 - 4 / A ^ 2, 8 / A ^ 2, -4 / A ^ 2], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp; linarith
  · simp; linarith
  · simp
  · simp [Fin.sum_univ_three]; ring
  · simp [Fin.sum_univ_three]; field_simp; ring
  · simp [Fin.sum_univ_three]; field_simp; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [abs_of_nonpos hc0, abs_of_pos (by positivity), abs_of_neg (by
      have : 0 < 4 / A ^ 2 := by positivity
      rw [neg_div]; linarith)]
    ring

/-- Attainment in the long-range regime: the grid `0 < 2 / A < A` with weights
`(0, A² / (A² - 2), -2 / (A² - 2))` has variation `1 + 4 / (A² - 2)`. -/
theorem long_grid_mem (A : ℝ) (hA : Real.sqrt 2 < A) :
    1 + 4 / (A ^ 2 - 2) ∈ threeNodeVariations A := by
  have hA0 : 0 < A := lt_of_le_of_lt (Real.sqrt_nonneg 2) hA
  have hD : 0 < A ^ 2 - 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hDne : A ^ 2 - 2 ≠ 0 := hD.ne'
  refine ⟨![0, 2 / A, A], ![0, A ^ 2 / (A ^ 2 - 2), -2 / (A ^ 2 - 2)], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp; positivity
  · simp; rw [div_lt_iff₀ hA0]; nlinarith
  · simp
  · simp [Fin.sum_univ_three]; field_simp; ring
  · simp [Fin.sum_univ_three]; field_simp; ring
  · simp [Fin.sum_univ_three]; field_simp; ring
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [abs_zero, abs_of_pos (by positivity), abs_of_neg (by
      have : 0 < 2 / (A ^ 2 - 2) := by positivity
      rw [neg_div]; linarith)]
    field_simp; ring

/-- Lower bound for three-node grids. -/
theorem threeNode_lower_bound (A : ℝ) (hA : 0 < A) :
    sharpMinVariation A ∈ lowerBounds (threeNodeVariations A) := by
  rintro s ⟨α, c, h0', h01, h12, h2A, h0, h1, h2, rfl⟩
  refine sharp_variation_lower_bound A hA c α (fun j => ?_) (fun j => ?_) h0 h1 h2
  · fin_cases j <;> simp <;> linarith
  · fin_cases j <;> simp <;> linarith

/-- **Sharp three-node variation.** For every `A > 0` (in particular over the whole range
`A > √2`), the minimum of `∑ |c j|` over admissible three-node grids in `[0, A]` equals
`sharpMinVariation A`: `16 / A² - 1` for `A ≤ 2`, and `1 + 4 / (A² - 2)` for `A ≥ 2`. -/
theorem isLeast_threeNodeVariations (A : ℝ) (hA : 0 < A) :
    IsLeast (threeNodeVariations A) (sharpMinVariation A) := by
  refine ⟨?_, threeNode_lower_bound A hA⟩
  by_cases h : A ≤ 2
  · rw [sharpMinVariation_of_le_two h]; exact short_grid_mem A hA h
  · rw [sharpMinVariation_of_two_le (le_of_not_ge h)]
    apply long_grid_mem
    rw [Real.sqrt_lt' (by linarith)]; have h' := lt_of_not_ge h; nlinarith

/-- The whole range `A > √2`, as a corollary. -/
theorem isLeast_threeNodeVariations_of_sqrt_two_lt (A : ℝ) (hA : Real.sqrt 2 < A) :
    IsLeast (threeNodeVariations A) (sharpMinVariation A) :=
  isLeast_threeNodeVariations A (lt_of_le_of_lt (Real.sqrt_nonneg 2) hA)

/-- The long-range regime: for `A ≥ 2` the minimum is `1 + 4 / (A² - 2)`. -/
theorem isLeast_threeNodeVariations_long (A : ℝ) (hA : 2 ≤ A) :
    IsLeast (threeNodeVariations A) (1 + 4 / (A ^ 2 - 2)) := by
  rw [← sharpMinVariation_of_two_le hA]
  exact isLeast_threeNodeVariations A (by linarith)

/-- The short-range regime: for `0 < A ≤ 2` the minimum is `16 / A² - 1`. -/
theorem isLeast_threeNodeVariations_short (A : ℝ) (hA : 0 < A) (hA2 : A ≤ 2) :
    IsLeast (threeNodeVariations A) (16 / A ^ 2 - 1) := by
  rw [← sharpMinVariation_of_le_two hA2]
  exact isLeast_threeNodeVariations A hA

/-- At `A = 2` the minimum is `3`, realised by `2 M_s - M_{2s}`. -/
theorem isLeast_threeNodeVariations_two : IsLeast (threeNodeVariations 2) 3 := by
  have h := isLeast_threeNodeVariations_long 2 le_rfl
  norm_num at h
  exact h

/-- The exact instance `A = 3 / 2`: the minimum equals `55 / 9`. -/
theorem isLeast_threeNodeVariations_three_halves :
    IsLeast (threeNodeVariations (3 / 2)) (55 / 9) := by
  have h := isLeast_threeNodeVariations_short (3 / 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- The grid `0 < 1 < 3 / 2` carries a unique tangent family, namely `(-1/3, 4, -8/3)`,
whose variation is `7`; it is admissible for `A = 3 / 2` but not optimal. -/
theorem variation_grid_zero_one_three_halves (c : Fin 3 → ℝ)
    (h0 : ∑ j, c j = 1) (h1 : ∑ j, c j * (![0, 1, 3 / 2] : Fin 3 → ℝ) j = 0)
    (h2 : ∑ j, c j * (![0, 1, 3 / 2] : Fin 3 → ℝ) j ^ 2 = -2) :
    c 0 = -1 / 3 ∧ c 1 = 4 ∧ c 2 = -8 / 3 ∧ ∑ j, |c j| = 7 := by
  simp [Fin.sum_univ_three] at h0 h1 h2
  have e2 : c 2 = -8 / 3 := by linarith
  have e1 : c 1 = 4 := by linarith
  have e0 : c 0 = -1 / 3 := by linarith
  refine ⟨e0, e1, e2, ?_⟩
  rw [Fin.sum_univ_three, e0, e1, e2]
  norm_num [abs_of_neg, abs_of_pos]

/-- The bound `1 + 4 / (A² - 2)` fails for every `√2 < A < 2`: the short-range grid exceeds it. -/
theorem long_bound_fails_below_two (A : ℝ) (hA : Real.sqrt 2 < A) (hA2 : A < 2) :
    ∃ s ∈ threeNodeVariations A, s < 1 + 4 / (A ^ 2 - 2) := by
  have hA0 : 0 < A := lt_of_le_of_lt (Real.sqrt_nonneg 2) hA
  have hD : 0 < A ^ 2 - 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨16 / A ^ 2 - 1, short_grid_mem A hA0 hA2.le, ?_⟩
  have hApos : 0 < A ^ 2 := by positivity
  have h4 : A ^ 2 < 4 := by nlinarith
  rw [← sub_pos]
  have : 1 + 4 / (A ^ 2 - 2) - (16 / A ^ 2 - 1) = 2 * (A ^ 2 - 4) ^ 2 / (A ^ 2 * (A ^ 2 - 2)) := by
    field_simp; ring
  rw [this]
  have : 0 < (A ^ 2 - 4) ^ 2 := by
    have : A ^ 2 - 4 ≠ 0 := by linarith
    positivity
  positivity

/-! ## 2. A discrete Hopf curvature criterion -/

/-- The quadratic symbol identity: under `∑ c k = 1` and `∑ k² c k = -2`,
`∑ c k (1 - (k θ)² / 2) = 1 + θ²`. -/
theorem hopf_quadratic_symbol_eq {m : ℕ} (c : Fin m → ℝ)
    (h0 : ∑ k : Fin m, c k = 1) (h2 : ∑ k : Fin m, c k * ((k : ℕ) : ℝ) ^ 2 = -2) (θ : ℝ) :
    ∑ k : Fin m, c k * (1 - (((k : ℕ) : ℝ) * θ) ^ 2 / 2) = 1 + θ ^ 2 := by
  have hpt : ∀ k : Fin m, c k * (1 - (((k : ℕ) : ℝ) * θ) ^ 2 / 2) =
      c k - (θ ^ 2 / 2) * (c k * ((k : ℕ) : ℝ) ^ 2) := fun k => by ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h0, h2]; ring

/-- **Hopf quadratic symbol, cosine form.** Replacing `θ² / 2` by `1 - cos θ`, the quadratic symbol
`∑ c k (1 - k² (1 - cos θ))` equals `3 - 2 cos θ` and is strictly greater than `1` for every
`θ ∈ (0, π)`. -/
theorem hopf_quad_symbol_strictly_gt_one {m : ℕ} (c : Fin m → ℝ)
    (h0 : ∑ k : Fin m, c k = 1) (h2 : ∑ k : Fin m, c k * ((k : ℕ) : ℝ) ^ 2 = -2)
    (θ : ℝ) (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    1 < ∑ k : Fin m, c k * (1 - ((k : ℕ) : ℝ) ^ 2 * (1 - Real.cos θ)) := by
  have hpt : ∀ k : Fin m, c k * (1 - ((k : ℕ) : ℝ) ^ 2 * (1 - Real.cos θ)) =
      c k - (1 - Real.cos θ) * (c k * ((k : ℕ) : ℝ) ^ 2) := fun k => by ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h0, h2]
  have hcos : Real.cos θ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ0
    simpa using this
  linarith

/-- **Hopf curvature criterion for the full symbol.** Under `∑ c k = 1` and `∑ k² c k = -2`,
the real symbol `R(θ) = ∑ c k cos (k θ)` exceeds `1` for all `0 < θ < δ`, with the explicit radius
`δ = 1 / ((m + 1)² (∑ |c k| + 1)) < π`. -/
theorem hopf_symbol_gt_one_near_zero {m : ℕ} (c : Fin m → ℝ)
    (h0 : ∑ k : Fin m, c k = 1) (h2 : ∑ k : Fin m, c k * ((k : ℕ) : ℝ) ^ 2 = -2)
    (θ : ℝ) (hθ0 : 0 < θ)
    (hθδ : θ < 1 / (((m : ℝ) + 1) ^ 2 * (∑ k : Fin m, |c k| + 1))) :
    1 < ∑ k : Fin m, c k * Real.cos (((k : ℕ) : ℝ) * θ) := by
  set S := ∑ k : Fin m, |c k| with hS
  set N : ℝ := (m : ℝ) + 1 with hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hN1 : 1 ≤ N := by simp [hN]
  have hden : 0 < N ^ 2 * (S + 1) := by positivity
  have hθN : N ^ 2 * θ * (S + 1) < 1 := by
    rw [lt_div_iff₀ hden] at hθδ; linarith
  have hNθ1 : N * θ ≤ 1 := by
    have h1 : N * θ ≤ N ^ 2 * θ * (S + 1) := by
      have : N ≤ N ^ 2 * (S + 1) := by nlinarith
      nlinarith
    linarith
  -- per-term estimate from `Real.cos_bound`
  have hterm : ∀ k : Fin m, c k * (1 - (((k : ℕ) : ℝ) * θ) ^ 2 / 2) - |c k| * ((N * θ) ^ 4 * (5 / 96))
      ≤ c k * Real.cos (((k : ℕ) : ℝ) * θ) := by
    intro k
    have hk : ((k : ℕ) : ℝ) ≤ N := by
      have : ((k : ℕ) : ℝ) < m := by exact_mod_cast k.isLt
      linarith
    have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs : |((k : ℕ) : ℝ) * θ| ≤ N * θ := by
      rw [abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_right hk hθ0.le
    have hb := Real.cos_bound (le_trans habs hNθ1)
    have hb' : |Real.cos (((k : ℕ) : ℝ) * θ) - (1 - (((k : ℕ) : ℝ) * θ) ^ 2 / 2)|
        ≤ (N * θ) ^ 4 * (5 / 96) := by
      refine le_trans hb ?_
      have := pow_le_pow_left₀ (abs_nonneg _) habs 4
      linarith
    have hprod : |c k * (Real.cos (((k : ℕ) : ℝ) * θ) - (1 - (((k : ℕ) : ℝ) * θ) ^ 2 / 2))|
        ≤ |c k| * ((N * θ) ^ 4 * (5 / 96)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb' (abs_nonneg _)
    have := neg_abs_le (c k * (Real.cos (((k : ℕ) : ℝ) * θ) - (1 - (((k : ℕ) : ℝ) * θ) ^ 2 / 2)))
    nlinarith
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hterm k)
  rw [Finset.sum_sub_distrib, hopf_quadratic_symbol_eq c h0 h2 θ, ← Finset.sum_mul] at hsum
  -- error term is strictly smaller than `θ²`
  have herr : S * ((N * θ) ^ 4 * (5 / 96)) < θ ^ 2 := by
    have hx : 0 ≤ N ^ 2 * θ := by positivity
    have hsq : (N ^ 2 * θ) ^ 2 * S ≤ (N ^ 2 * θ * (S + 1)) ^ 2 := by nlinarith
    have hlt1 : (N ^ 2 * θ * (S + 1)) ^ 2 < 1 := by
      have : 0 ≤ N ^ 2 * θ * (S + 1) := by positivity
      nlinarith
    have key : S * (N ^ 4 * θ ^ 2) < 1 := by nlinarith
    have hθ2 : 0 < θ ^ 2 := by positivity
    have : S * ((N * θ) ^ 4 * (5 / 96)) = (5 / 96) * (S * (N ^ 4 * θ ^ 2)) * θ ^ 2 := by ring
    rw [this]; nlinarith
  rw [← hS] at hsum
  linarith

/-- The radius of `hopf_symbol_gt_one_near_zero` lies in `(0, π)`. -/
theorem hopf_radius_mem_Ioo {m : ℕ} (c : Fin m → ℝ) :
    1 / (((m : ℝ) + 1) ^ 2 * (∑ k : Fin m, |c k| + 1)) ∈ Set.Ioo 0 Real.pi := by
  have hS0 : 0 ≤ ∑ k : Fin m, |c k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hden : 1 ≤ ((m : ℝ) + 1) ^ 2 * (∑ k : Fin m, |c k| + 1) := by
    have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) + 1 := by simp
      nlinarith
    nlinarith
  refine ⟨by positivity, ?_⟩
  have : 1 / (((m : ℝ) + 1) ^ 2 * (∑ k : Fin m, |c k| + 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hden
  linarith [Real.pi_gt_three]

/-- The inequality `R(θ) > 1` cannot hold on all of `(0, π)`: for `2 z - z²`
(that is, `c = (0, 2, -1)`), which satisfies `∑ c k = 1` and `∑ k² c k = -2`, one has `R(π) = -3`. -/
theorem hopf_symbol_counterexample_at_pi :
    (∑ k : Fin 3, (![0, 2, -1] : Fin 3 → ℝ) k = 1) ∧
    (∑ k : Fin 3, (![0, 2, -1] : Fin 3 → ℝ) k * ((k : ℕ) : ℝ) ^ 2 = -2) ∧
    ∑ k : Fin 3, (![0, 2, -1] : Fin 3 → ℝ) k * Real.cos (((k : ℕ) : ℝ) * Real.pi) = -3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]
    norm_num

/-! ## 3. The principal branch of the real Lambert W function on `[0, ∞)` -/

/-- The map `w ↦ w e^w`. -/
noncomputable def wexp (w : ℝ) : ℝ := w * Real.exp w

theorem wexp_strictMonoOn : StrictMonoOn wexp (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold wexp
  have h1 : Real.exp a < Real.exp b := Real.exp_lt_exp.mpr hab
  have h2 : 0 < Real.exp a := Real.exp_pos a
  nlinarith

theorem continuous_wexp : Continuous wexp := continuous_id.mul Real.continuous_exp

theorem exists_wexp_eq (x : ℝ) (hx : 0 ≤ x) : ∃ w, 0 ≤ w ∧ wexp w = x := by
  have hmem : x ∈ Set.Icc (wexp 0) (wexp x) := by
    refine ⟨by simp [wexp, hx], ?_⟩
    unfold wexp
    have := Real.add_one_le_exp x
    nlinarith
  obtain ⟨w, hw, hwx⟩ := intermediate_value_Icc hx continuous_wexp.continuousOn hmem
  exact ⟨w, hw.1, hwx⟩

/-- The principal real Lambert function `W₀` on `[0, ∞)` (set to `0` for negative arguments). -/
noncomputable def lambertW0 (x : ℝ) : ℝ :=
  if hx : 0 ≤ x then Classical.choose (exists_wexp_eq x hx) else 0

theorem lambertW0_nonneg (x : ℝ) : 0 ≤ lambertW0 x := by
  unfold lambertW0
  split_ifs with hx
  · exact (Classical.choose_spec (exists_wexp_eq x hx)).1
  · exact le_rfl

/-- The defining identity `W₀(x) e^{W₀(x)} = x` for `x ≥ 0`. -/
theorem lambertW0_mul_exp (x : ℝ) (hx : 0 ≤ x) :
    lambertW0 x * Real.exp (lambertW0 x) = x := by
  unfold lambertW0
  rw [dif_pos hx]
  exact (Classical.choose_spec (exists_wexp_eq x hx)).2

theorem wexp_lambertW0 (x : ℝ) (hx : 0 ≤ x) : wexp (lambertW0 x) = x :=
  lambertW0_mul_exp x hx

/-- Uniqueness: a nonnegative solution of `w e^w = x` equals `W₀(x)`. -/
theorem lambertW0_unique (x w : ℝ) (hw : 0 ≤ w) (h : w * Real.exp w = x) :
    w = lambertW0 x := by
  have hx : 0 ≤ x := by rw [← h]; positivity
  exact wexp_strictMonoOn.injOn hw (lambertW0_nonneg x) (by
    rw [wexp_lambertW0 x hx]; exact h)

theorem lambertW0_wexp (w : ℝ) (hw : 0 ≤ w) : lambertW0 (w * Real.exp w) = w :=
  (lambertW0_unique _ w hw rfl).symm

theorem lambertW0_zero : lambertW0 0 = 0 := by
  simpa using lambertW0_wexp 0 le_rfl

theorem lambertW0_exp_one : lambertW0 (Real.exp 1) = 1 := by
  simpa using lambertW0_wexp 1 zero_le_one

/-- `W₀` is strictly increasing on `[0, ∞)`. -/
theorem lambertW0_strictMonoOn : StrictMonoOn lambertW0 (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  by_contra h
  rw [not_lt] at h
  have := wexp_strictMonoOn.monotoneOn (lambertW0_nonneg y) (lambertW0_nonneg x) h
  rw [wexp_lambertW0 x hx, wexp_lambertW0 y hy] at this
  linarith

/-- Comparison principle: for `x ≥ 0` and `w ≥ 0`, `w ≤ W₀(x)` iff `w e^w ≤ x`. -/
theorem le_lambertW0_iff (x w : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    w ≤ lambertW0 x ↔ w * Real.exp w ≤ x := by
  have := wexp_strictMonoOn.le_iff_le (a := w) (b := lambertW0 x) hw (lambertW0_nonneg x)
  rw [wexp_lambertW0 x hx] at this
  exact this.symm

theorem lambertW0_le_iff (x w : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w) :
    lambertW0 x ≤ w ↔ x ≤ w * Real.exp w := by
  have := wexp_strictMonoOn.le_iff_le (a := lambertW0 x) (b := w) (lambertW0_nonneg x) hw
  rw [wexp_lambertW0 x hx] at this
  exact this.symm

/-- Upper bound `W₀(x) ≤ log x` for `x ≥ e`. -/
theorem lambertW0_le_log (x : ℝ) (hx : Real.exp 1 ≤ x) : lambertW0 x ≤ Real.log x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  rw [lambertW0_le_iff x _ hx0.le (by linarith), Real.exp_log hx0]
  nlinarith

/-- Lower bound `log x - log (log x) ≤ W₀(x)` for `x ≥ e`. -/
theorem log_sub_log_log_le_lambertW0 (x : ℝ) (hx : Real.exp 1 ≤ x) :
    Real.log x - Real.log (Real.log x) ≤ lambertW0 x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hlog0 : 0 < Real.log x := by linarith
  have hll : Real.log (Real.log x) ≤ Real.log x - 1 := Real.log_le_sub_one_of_pos hlog0
  have hll0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog
  have hL0 : 0 ≤ Real.log x - Real.log (Real.log x) := by linarith
  rw [le_lambertW0_iff x _ hx0.le hL0, Real.exp_sub, Real.exp_log hx0, Real.exp_log hlog0]
  rw [mul_div_assoc', div_le_iff₀ hlog0]
  nlinarith

/-- **Two-sided estimate.** For `x ≥ e`, `log x - log (log x) ≤ W₀(x) ≤ log x`. -/
theorem lambertW0_log_bounds (x : ℝ) (hx : Real.exp 1 ≤ x) :
    Real.log x - Real.log (Real.log x) ≤ lambertW0 x ∧ lambertW0 x ≤ Real.log x :=
  ⟨log_sub_log_log_le_lambertW0 x hx, lambertW0_le_log x hx⟩

end ChernoffProductNotes.ThreeNodeLambert
