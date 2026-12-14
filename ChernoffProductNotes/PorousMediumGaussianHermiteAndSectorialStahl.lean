import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Porous-medium accretivity, Gaussian Hermite analysis, and a uniform sectorial Stahl contraction

This file collects three groups of elementary but fully rigorous results that support the
analysis of Chernoff product formulas for nonlinear and non-self-adjoint evolution problems.

## 1. Porous-medium nonlinearity and discrete `ℓ¹`-contractivity

For an exponent `m > 0` (the porous-medium range is `m > 1`) we consider the odd power
nonlinearity `ϑ_m(u) = |u|^{m-1} u`. We prove that `ϑ_m` is strictly increasing and satisfies the
monotonicity inequality `(ϑ_m(u) - ϑ_m(v))(u - v) ≥ 0`. On a finite weighted symmetric graph with
graph Laplacian `(L ψ)_i = ∑_j w_ij (ψ_i - ψ_j)` we prove the Crandall–Tartar `ℓ¹`-contraction of
the implicit Euler step `u + τ L ϑ(u) = f` for every strictly increasing `ϑ`, and hence uniqueness of
the step. This is the discrete form of the `T`-accretivity in `L¹` that underlies the
Crandall–Liggett generation theorem for the porous-medium equation `∂_t u = Δ ϑ_m(u)`.
We also include a pressure-monotonicity lemma and a coercive `ℓ²` contraction for the quantile
(Wasserstein-2) formulation.

## 2. Gaussian measure and Hermite polynomials

With the standard Gaussian density `γ(x) = (2π)^{-1/2} e^{-x²/2}` we prove `∫ γ = 1`, the moment
recursion `∫ x^{n+2} γ = (n+1) ∫ x^n γ` (by integration by parts), all odd moments vanish, the even
moments are `∏_{i<p} (2i+1)`, and in particular `∫ x² γ = 1`, `∫ x⁴ γ = 3`, `∫ x⁶ γ = 15`.
For the probabilists' Hermite polynomials `H₀ = 1`, `H₁ = x`, `H₂ = x² - 1`, `H₃ = x³ - 3x` we
compute the full Gram matrix `∫ H_j H_k γ = δ_jk k!`. On the span of `H₀, …, H₃` the
Ornstein–Uhlenbeck semigroup acts by modal damping `P_t H_k = e^{-kt} H_k`; we prove the semigroup
law, the Parseval identity, `L²(γ)`-contractivity, the spectral-gap decay of the mean-zero part,
and the eigenvalue relation `H_k'' - x H_k' = -k H_k` for the Ornstein–Uhlenbeck generator.

## 3. Uniform sectorial Joukowski–Stahl contraction

For `λ = r e^{iϑ}` with `|ϑ| ≤ θ < π` and `0 < r_min ≤ r ≤ r_max`, the square root
`ζ = √r e^{iϑ/2}` satisfies `|(ζ - 1)/(ζ + 1)| ≤ ρ < 1` with the explicit uniform constant
`ρ² = (r_max + 1 - 2√r_min cos(θ/2)) / (r_max + 1 + 2√r_min cos(θ/2))`. This is the geometric
convergence factor for rational approximation after the conformal opening of the branch cut,
in the spirit of Stahl's theory. We also include the monotone-scheme sub/supersolution
telescopes giving two-sided a posteriori envelopes.

## References

* M. G. Crandall and L. Tartar, *Some relations between nonexpansive and order preserving
  mappings*, Proc. Amer. Math. Soc. 78 (1980), 385–390.
* M. G. Crandall and T. M. Liggett, *Generation of semi-groups of nonlinear transformations on
  general Banach spaces*, Amer. J. Math. 93 (1971), 265–298.
* J. L. Vázquez, *The Porous Medium Equation: Mathematical Theory*, Oxford University Press, 2007.
* H. Stahl, *Best uniform rational approximation of `x^α` on `[0,1]`*, Acta Math. 190 (2003),
  241–306.
* G. E. Uhlenbeck and L. S. Ornstein, *On the theory of the Brownian motion*, Phys. Rev. 36
  (1930), 823–841.
-/

open scoped BigOperators Nat
open MeasureTheory Real Finset

namespace ChernoffProductNotes.PorousHermiteStahl

/-! ## 1. Porous-medium nonlinearity -/

section Porous

/-- The odd power nonlinearity `ϑ_m(u) = |u|^{m-1} u` of the porous-medium equation. -/
noncomputable def porousPhi (m u : ℝ) : ℝ := |u| ^ (m - 1) * u

theorem porousPhi_of_nonneg {m u : ℝ} (hm : 0 < m) (hu : 0 ≤ u) : porousPhi m u = u ^ m := by
  unfold porousPhi
  rcases hu.eq_or_lt with h | h
  · subst h; simp [Real.zero_rpow hm.ne']
  · rw [abs_of_pos h, Real.rpow_sub_one h.ne']
    field_simp

theorem porousPhi_neg (m u : ℝ) : porousPhi m (-u) = -porousPhi m u := by
  unfold porousPhi; rw [abs_neg]; ring

theorem porousPhi_of_nonpos {m u : ℝ} (hm : 0 < m) (hu : u ≤ 0) :
    porousPhi m u = -((-u) ^ m) := by
  have h := porousPhi_neg m (-u)
  rw [neg_neg] at h
  rw [h, porousPhi_of_nonneg hm (by linarith)]

/-- `ϑ_m` is strictly increasing for every `m > 0`, in particular in the porous-medium range `m > 1`. -/
theorem porousPhi_strictMono {m : ℝ} (hm : 0 < m) : StrictMono (porousPhi m) := by
  intro u v huv
  rcases le_or_gt 0 u with hu | hu
  · rw [porousPhi_of_nonneg hm hu, porousPhi_of_nonneg hm (hu.trans huv.le)]
    exact Real.rpow_lt_rpow hu huv hm
  · rcases le_or_gt v 0 with hv | hv
    · rw [porousPhi_of_nonpos hm hu.le, porousPhi_of_nonpos hm hv]
      have := Real.rpow_lt_rpow (by linarith : (0 : ℝ) ≤ -v) (by linarith : -v < -u) hm
      linarith
    · rw [porousPhi_of_nonpos hm hu.le, porousPhi_of_nonneg hm hv.le]
      have h1 := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < -u) m
      have h2 := Real.rpow_pos_of_pos hv m
      linarith

/-- Monotonicity inequality for a monotone scalar function. -/
theorem monotone_mul_sub_nonneg {ϑ : ℝ → ℝ} (hϑ : Monotone ϑ) (u v : ℝ) :
    0 ≤ (ϑ u - ϑ v) * (u - v) := by
  rcases le_total u v with h | h
  · have := hϑ h; nlinarith
  · have := hϑ h; nlinarith

/-- The porous-medium monotonicity inequality `(ϑ_m(u) - ϑ_m(v))(u - v) ≥ 0`. -/
theorem porousPhi_monotone_ineq {m : ℝ} (hm : 0 < m) (u v : ℝ) :
    0 ≤ (porousPhi m u - porousPhi m v) * (u - v) :=
  monotone_mul_sub_nonneg (porousPhi_strictMono hm).monotone u v

theorem sign_sub_mul_sub_nonneg (x y : ℝ) : 0 ≤ (Real.sign x - Real.sign y) * (x - y) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, hx, hy] <;> nlinarith

theorem sign_mul_self_eq_abs (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [Real.sign_of_neg hx, abs_of_neg hx]
  · simp [hx]
  · simp [Real.sign_of_pos hx, abs_of_pos hx]

theorem sign_mul_le_abs (x c : ℝ) : Real.sign x * c ≤ |c| := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [Real.sign_of_neg hx, neg_le_abs]
  · simp [hx]
  · simp [Real.sign_of_pos hx, le_abs_self]

theorem sign_sub_of_strictMono {ϑ : ℝ → ℝ} (hϑ : StrictMono ϑ) (u v : ℝ) :
    Real.sign (ϑ u - ϑ v) = Real.sign (u - v) := by
  rcases lt_trichotomy u v with h | h | h
  · rw [Real.sign_of_neg (by linarith [hϑ h]), Real.sign_of_neg (by linarith)]
  · subst h; simp
  · rw [Real.sign_of_pos (by linarith [hϑ h]), Real.sign_of_pos (by linarith)]

/-- The weighted graph Laplacian `(L ψ)_i = ∑_j w_ij (ψ_i - ψ_j)` on the vertex set `Fin n`. -/
def graphLaplacian {n : ℕ} (w : Fin n → Fin n → ℝ) (ψ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, w i j * (ψ i - ψ j)

/-- Sign accretivity of a symmetric nonnegatively weighted graph Laplacian:
`∑_i sign(p_i) (L p)_i ≥ 0`. -/
theorem graphLaplacian_sign_accretive {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j) (p : Fin n → ℝ) :
    0 ≤ ∑ i, Real.sign (p i) * graphLaplacian w p i := by
  have h1 : ∑ i, Real.sign (p i) * graphLaplacian w p i =
      ∑ i, ∑ j, w i j * (Real.sign (p i) * (p i - p j)) := by
    simp only [graphLaplacian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, Real.sign (p i) * graphLaplacian w p i =
      ∑ i, ∑ j, w i j * (Real.sign (p j) * (p j - p i)) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym j i]
  have h3 : 2 * ∑ i, Real.sign (p i) * graphLaplacian w p i =
      ∑ i, ∑ j, w i j * ((Real.sign (p i) - Real.sign (p j)) * (p i - p j)) := by
    rw [two_mul]
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h4 : 0 ≤ ∑ i, ∑ j, w i j * ((Real.sign (p i) - Real.sign (p j)) * (p i - p j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hw i j) (sign_sub_mul_sub_nonneg _ _)
  linarith

/-- **Crandall–Tartar discrete `ℓ¹`-contraction.** For a strictly increasing nonlinearity `ϑ`,
a symmetric nonnegatively weighted graph Laplacian `L` and `τ ≥ 0`, solutions of
`u + τ L ϑ(u) = f` and `v + τ L ϑ(v) = g` satisfy `∑ |u_i - v_i| ≤ ∑ |f_i - g_i|`. -/
theorem implicit_step_l1_contraction {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    {ϑ : ℝ → ℝ} (hϑ : StrictMono ϑ) {τ : ℝ} (hτ : 0 ≤ τ) (u v f g : Fin n → ℝ)
    (hu : ∀ i, u i + τ * graphLaplacian w (fun j => ϑ (u j)) i = f i)
    (hv : ∀ i, v i + τ * graphLaplacian w (fun j => ϑ (v j)) i = g i) :
    ∑ i, |u i - v i| ≤ ∑ i, |f i - g i| := by
  set p : Fin n → ℝ := fun j => ϑ (u j) - ϑ (v j) with hp
  have hlin : ∀ i, graphLaplacian w (fun j => ϑ (u j)) i - graphLaplacian w (fun j => ϑ (v j)) i
      = graphLaplacian w p i := by
    intro i
    simp only [graphLaplacian, hp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hacc := graphLaplacian_sign_accretive w hsym hw p
  have key : ∀ i, |u i - v i| + τ * (Real.sign (p i) * graphLaplacian w p i) =
      Real.sign (p i) * (f i - g i) := by
    intro i
    have habs : |u i - v i| = Real.sign (p i) * (u i - v i) := by
      rw [hp]; dsimp only; rw [sign_sub_of_strictMono hϑ, sign_mul_self_eq_abs]
    linear_combination habs + Real.sign (p i) * hu i - Real.sign (p i) * hv i
      - τ * Real.sign (p i) * hlin i
  have hsum : ∑ i, |u i - v i| + τ * ∑ i, Real.sign (p i) * graphLaplacian w p i =
      ∑ i, Real.sign (p i) * (f i - g i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => key i
  have hle : ∑ i, Real.sign (p i) * (f i - g i) ≤ ∑ i, |f i - g i| :=
    Finset.sum_le_sum fun i _ => sign_mul_le_abs _ _
  nlinarith [mul_nonneg hτ hacc]

/-- Uniqueness of the implicit Euler step for a strictly increasing nonlinearity. -/
theorem implicit_step_unique {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    {ϑ : ℝ → ℝ} (hϑ : StrictMono ϑ) {τ : ℝ} (hτ : 0 ≤ τ) (u v f : Fin n → ℝ)
    (hu : ∀ i, u i + τ * graphLaplacian w (fun j => ϑ (u j)) i = f i)
    (hv : ∀ i, v i + τ * graphLaplacian w (fun j => ϑ (v j)) i = f i) : u = v := by
  have h := implicit_step_l1_contraction w hsym hw hϑ hτ u v f f hu hv
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at h
  have h0 : ∑ i, |u i - v i| = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => abs_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)] at h0
  funext i
  have := h0 i (Finset.mem_univ i)
  rw [abs_eq_zero, sub_eq_zero] at this
  exact this

/-- `ℓ¹`-contraction of the implicit porous-medium step `u + τ L ϑ_m(u) = f`, `m > 0`. -/
theorem porous_implicit_step_l1_contraction {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ) (u v f g : Fin n → ℝ)
    (hu : ∀ i, u i + τ * graphLaplacian w (fun j => porousPhi m (u j)) i = f i)
    (hv : ∀ i, v i + τ * graphLaplacian w (fun j => porousPhi m (v j)) i = g i) :
    ∑ i, |u i - v i| ≤ ∑ i, |f i - g i| :=
  implicit_step_l1_contraction w hsym hw (porousPhi_strictMono hm) hτ u v f g hu hv

/-- Uniqueness of the implicit porous-medium step. -/
theorem porous_implicit_step_unique {n : ℕ} (w : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    {m τ : ℝ} (hm : 0 < m) (hτ : 0 ≤ τ) (u v f : Fin n → ℝ)
    (hu : ∀ i, u i + τ * graphLaplacian w (fun j => porousPhi m (u j)) i = f i)
    (hv : ∀ i, v i + τ * graphLaplacian w (fun j => porousPhi m (v j)) i = f i) : u = v :=
  implicit_step_unique w hsym hw (porousPhi_strictMono hm) hτ u v f hu hv

/-- For every `m > 0` the negative pressure `-u^{-m}` is increasing on `(0, ∞)`. -/
theorem porous_pressure_monotone (m u v : ℝ) (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) :
    0 ≤ -(u ^ (-m) - v ^ (-m)) * (u - v) := by
  rcases le_total u v with huv | hvu
  · have hpow : v ^ (-m) ≤ u ^ (-m) := by
      rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hu m) (Real.rpow_le_rpow hu.le huv hm.le)
    nlinarith
  · have hpow : u ^ (-m) ≤ v ^ (-m) := by
      rw [Real.rpow_neg hu.le, Real.rpow_neg hv.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hv m) (Real.rpow_le_rpow hv.le hvu hm.le)
    nlinarith

/-- Coercive `ℓ²` contraction of an explicit quantile step: if `∑ e_i F_i = D ≥ 0` and
`∑ F_i² ≤ 2 L D`, then for `0 ≤ α` with `2 α L ≤ 1` the step `e - α F` does not increase the
`ℓ²` norm. This is the discrete Wasserstein-2 contraction in the quantile formulation. -/
theorem quantile_coercive_l2_contraction {n : ℕ} (e flux : Fin n → ℝ) (D α L : ℝ)
    (hα : 0 ≤ α) (hcfl : 2 * α * L ≤ 1) (hD : 0 ≤ D)
    (hibp : ∑ i, e i * flux i = D) (hflux : ∑ i, flux i ^ 2 ≤ 2 * L * D) :
    ∑ i, (e i - α * flux i) ^ 2 ≤ ∑ i, e i ^ 2 := by
  have hexp : ∑ i, (e i - α * flux i) ^ 2 =
      ∑ i, e i ^ 2 - 2 * α * ∑ i, e i * flux i + α ^ 2 * ∑ i, flux i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hibp]
  have h1 : α ^ 2 * ∑ i, flux i ^ 2 ≤ α ^ 2 * (2 * L * D) :=
    mul_le_mul_of_nonneg_left hflux (sq_nonneg α)
  have h2 : (2 * α * L) * (α * D) ≤ 1 * (α * D) :=
    mul_le_mul_of_nonneg_right hcfl (mul_nonneg hα hD)
  nlinarith [mul_nonneg hα hD]

end Porous

/-! ## 2. Gaussian measure, moments and Hermite polynomials -/

section Gaussian

/-- The unnormalized Gaussian kernel `e^{-x²/2}`. -/
noncomputable def gaussKernel (x : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * x ^ 2)

/-- The standard Gaussian density `γ(x) = (2π)^{-1/2} e^{-x²/2}`. -/
noncomputable def gaussDensity (x : ℝ) : ℝ := (Real.sqrt (2 * π))⁻¹ * gaussKernel x

/-- The Gaussian moments `∫ x^n γ(x) dx`. -/
noncomputable def gaussMoment (n : ℕ) : ℝ := ∫ x, x ^ n * gaussDensity x

theorem integrable_pow_mul_gaussKernel (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * gaussKernel x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (n : ℝ))
    (by have := n.cast_nonneg (α := ℝ); linarith)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussKernel, Real.rpow_natCast]

theorem integrable_pow_mul_gaussDensity (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * gaussDensity x) := by
  refine ((integrable_pow_mul_gaussKernel n).const_mul (Real.sqrt (2 * π))⁻¹).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussDensity]; ring

theorem integral_gaussKernel : ∫ x, gaussKernel x = Real.sqrt (2 * π) := by
  have h := integral_gaussian (1 / 2)
  rw [show π / (1 / 2) = 2 * π by ring] at h
  exact h

/-- The Gaussian density is a probability density: `∫ γ = 1`. -/
theorem integral_gaussDensity : ∫ x, gaussDensity x = 1 := by
  simp only [gaussDensity]
  rw [integral_const_mul, integral_gaussKernel]
  have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  field_simp

theorem gaussDensity_pos (x : ℝ) : 0 < gaussDensity x := by
  unfold gaussDensity gaussKernel
  have : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  positivity

theorem hasDerivAt_gaussKernel (x : ℝ) : HasDerivAt gaussKernel (-x * gaussKernel x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp
  unfold gaussKernel
  convert h using 1
  simp; ring

theorem gaussMoment_eq (n : ℕ) :
    gaussMoment n = (Real.sqrt (2 * π))⁻¹ * ∫ x, x ^ n * gaussKernel x := by
  rw [gaussMoment, ← integral_const_mul]
  congr 1; funext x; simp only [gaussDensity]; ring

/-- Integration by parts: `∫ x^{n+2} e^{-x²/2} = (n+1) ∫ x^n e^{-x²/2}`. -/
theorem integral_pow_succ_succ_mul_gaussKernel (n : ℕ) :
    ∫ x, x ^ (n + 2) * gaussKernel x = (n + 1) * ∫ x, x ^ n * gaussKernel x := by
  have hd : ∀ x, HasDerivAt (fun x => x ^ (n + 1) * gaussKernel x)
      ((n + 1 : ℝ) * (x ^ n * gaussKernel x) - x ^ (n + 2) * gaussKernel x) x := by
    intro x
    have := (hasDerivAt_pow (n + 1) x).mul (hasDerivAt_gaussKernel x)
    convert this using 1
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have hint1 := (integrable_pow_mul_gaussKernel n).const_mul (n + 1 : ℝ)
  have hint := hint1.sub (integrable_pow_mul_gaussKernel (n + 2))
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd hint
    (integrable_pow_mul_gaussKernel (n + 1))
  rw [integral_sub hint1 (integrable_pow_mul_gaussKernel (n + 2)), integral_const_mul] at h0
  linarith

theorem integral_pow_one_mul_gaussKernel : ∫ x, x ^ 1 * gaussKernel x = 0 := by
  have hd : ∀ x, HasDerivAt gaussKernel (-(x ^ 1 * gaussKernel x)) x := by
    intro x; convert hasDerivAt_gaussKernel x using 1; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (integrable_pow_mul_gaussKernel 1).neg
    (by simpa using integrable_pow_mul_gaussKernel 0)
  rw [integral_neg] at h0
  linarith

theorem gaussMoment_zero : gaussMoment 0 = 1 := by
  rw [gaussMoment]; simpa using integral_gaussDensity

theorem gaussMoment_one : gaussMoment 1 = 0 := by
  rw [gaussMoment_eq, integral_pow_one_mul_gaussKernel, mul_zero]

/-- Gaussian moment recursion `∫ x^{n+2} γ = (n+1) ∫ x^n γ`. -/
theorem gaussMoment_succ_succ (n : ℕ) : gaussMoment (n + 2) = (n + 1) * gaussMoment n := by
  rw [gaussMoment_eq, gaussMoment_eq, integral_pow_succ_succ_mul_gaussKernel]; ring

/-- All odd Gaussian moments vanish: `∫ x^{2p+1} γ = 0`. -/
theorem gaussMoment_odd (p : ℕ) : gaussMoment (2 * p + 1) = 0 := by
  induction p with
  | zero => simpa using gaussMoment_one
  | succ p ih =>
    rw [show 2 * (p + 1) + 1 = (2 * p + 1) + 2 by ring, gaussMoment_succ_succ, ih, mul_zero]

/-- Even Gaussian moments: `∫ x^{2p} γ = ∏_{i<p} (2i+1) = (2p-1)!!`. -/
theorem gaussMoment_even (p : ℕ) :
    gaussMoment (2 * p) = ∏ i ∈ Finset.range p, (2 * (i : ℝ) + 1) := by
  induction p with
  | zero => simpa using gaussMoment_zero
  | succ p ih =>
    rw [show 2 * (p + 1) = 2 * p + 2 by ring, gaussMoment_succ_succ, ih, Finset.prod_range_succ]
    push_cast; ring

theorem gaussMoment_two : gaussMoment 2 = 1 := by
  simpa [Finset.prod_range_succ] using gaussMoment_even 1

theorem gaussMoment_three : gaussMoment 3 = 0 := by simpa using gaussMoment_odd 1

theorem gaussMoment_four : gaussMoment 4 = 3 := by
  have := gaussMoment_even 2
  simp [Finset.prod_range_succ] at this
  rw [this]; norm_num

theorem gaussMoment_five : gaussMoment 5 = 0 := by simpa using gaussMoment_odd 2

theorem gaussMoment_six : gaussMoment 6 = 15 := by
  have := gaussMoment_even 3
  simp [Finset.prod_range_succ] at this
  rw [this]; norm_num

/-- The probabilists' Hermite polynomials of degree at most three. -/
def hermite : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | 2, x => x ^ 2 - 1
  | 3, x => x ^ 3 - 3 * x
  | _, _ => 0

/-- Monomial coefficients of the Hermite polynomials `H₀, …, H₃`. -/
def hermiteCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 0 => -1
  | 2, 2 => 1
  | 3, 1 => -3
  | 3, 3 => 1
  | _, _ => 0

theorem hermite_eq_sum (k : ℕ) (hk : k < 4) (x : ℝ) :
    hermite k x = ∑ i ∈ Finset.range 4, hermiteCoeff k i * x ^ i := by
  interval_cases k <;> simp [hermite, hermiteCoeff, Finset.sum_range_succ] <;> ring

/-- The explicit polynomials agree with Mathlib's probabilists' Hermite polynomials. -/
theorem hermite_eq_polynomial_hermite (k : ℕ) (hk : k < 4) (x : ℝ) :
    hermite k x = ((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval x := by
  interval_cases k <;>
    simp [hermite, Polynomial.hermite_succ, Polynomial.derivative_mul] <;> ring

theorem hermite_mul_gaussDensity_eq (j k : ℕ) (hj : j < 4) (hk : k < 4) (x : ℝ) :
    hermite j x * hermite k x * gaussDensity x =
      ∑ i ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
        hermiteCoeff j i * hermiteCoeff k l * (x ^ (i + l) * gaussDensity x) := by
  rw [hermite_eq_sum j hj, hermite_eq_sum k hk, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem integrable_hermite_mul (j k : ℕ) (hj : j < 4) (hk : k < 4) :
    Integrable (fun x => hermite j x * hermite k x * gaussDensity x) := by
  simp_rw [hermite_mul_gaussDensity_eq j k hj hk]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
    (integrable_pow_mul_gaussDensity _).const_mul _

theorem integral_hermite_mul (j k : ℕ) (hj : j < 4) (hk : k < 4) :
    ∫ x, hermite j x * hermite k x * gaussDensity x =
      ∑ i ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
        hermiteCoeff j i * hermiteCoeff k l * gaussMoment (i + l) := by
  simp_rw [hermite_mul_gaussDensity_eq j k hj hk]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
    (integrable_pow_mul_gaussDensity _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => (integrable_pow_mul_gaussDensity _).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, gaussMoment]

/-- Gram matrix of `H₀, …, H₃` in `L²(γ)`: `∫ H_j H_k γ = δ_jk k!`. -/
theorem hermite_gram (j k : Fin 4) :
    ∫ x, hermite j x * hermite k x * gaussDensity x = if j = k then ((j : ℕ)! : ℝ) else 0 := by
  rw [integral_hermite_mul _ _ j.2 k.2]
  fin_cases j <;> fin_cases k <;>
    simp [Finset.sum_range_succ, hermiteCoeff, gaussMoment_zero, gaussMoment_one,
      gaussMoment_two, gaussMoment_three, gaussMoment_four, gaussMoment_five,
      gaussMoment_six, Nat.factorial] <;> norm_num

/-- Orthogonality of the Hermite polynomials: `∫ H_j H_k γ = 0` for `j ≠ k`. -/
theorem hermite_orthogonal (j k : Fin 4) (h : j ≠ k) :
    ∫ x, hermite j x * hermite k x * gaussDensity x = 0 := by
  rw [hermite_gram, if_neg h]

/-- Norms of the Hermite polynomials: `∫ H_k² γ = k!`. -/
theorem hermite_norm_sq (k : Fin 4) :
    ∫ x, hermite k x ^ 2 * gaussDensity x = ((k : ℕ)! : ℝ) := by
  simp_rw [sq]
  rw [hermite_gram, if_pos rfl]

/-- Element `∑_k a_k H_k` of the span of `H₀, …, H₃`. -/
noncomputable def hermiteSpan (a : Fin 4 → ℝ) (x : ℝ) : ℝ := ∑ k : Fin 4, a k * hermite k x

/-- Ornstein–Uhlenbeck modal damping of coefficients: `(P_t a)_k = e^{-kt} a_k`. -/
noncomputable def ouCoeff (t : ℝ) (a : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => Real.exp (-((k : ℕ) : ℝ) * t) * a k

/-- Ornstein–Uhlenbeck semigroup on the span of `H₀, …, H₃`. -/
noncomputable def ouSemigroup (t : ℝ) (a : Fin 4 → ℝ) : ℝ → ℝ := hermiteSpan (ouCoeff t a)

/-- `P_t H_k = e^{-kt} H_k`. -/
theorem ouSemigroup_hermite (t : ℝ) (k : Fin 4) (x : ℝ) :
    ouSemigroup t (Pi.single k 1) x = Real.exp (-((k : ℕ) : ℝ) * t) * hermite k x := by
  simp [ouSemigroup, hermiteSpan, ouCoeff, Pi.single_apply]

theorem ouCoeff_zero (a : Fin 4 → ℝ) : ouCoeff 0 a = a := by
  funext k; simp [ouCoeff]

/-- Semigroup law `P_s P_t = P_{s+t}`. -/
theorem ouCoeff_add (s t : ℝ) (a : Fin 4 → ℝ) : ouCoeff s (ouCoeff t a) = ouCoeff (s + t) a := by
  funext k
  simp only [ouCoeff]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem ouSemigroup_add (s t : ℝ) (a : Fin 4 → ℝ) :
    ouSemigroup s (ouCoeff t a) = ouSemigroup (s + t) a := by
  rw [ouSemigroup, ouSemigroup, ouCoeff_add]

/-- Parseval identity on the span: `∫ (∑ a_k H_k)² γ = ∑ a_k² k!`. -/
theorem integral_hermiteSpan_sq (a : Fin 4 → ℝ) :
    ∫ x, hermiteSpan a x ^ 2 * gaussDensity x = ∑ k : Fin 4, a k ^ 2 * ((k : ℕ)! : ℝ) := by
  have hpt : ∀ x, hermiteSpan a x ^ 2 * gaussDensity x =
      ∑ j : Fin 4, ∑ k : Fin 4, a j * a k * (hermite j x * hermite k x * gaussDensity x) := by
    intro x
    simp only [hermiteSpan]
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (integrable_hermite_mul _ _ j.2 k.2).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_hermite_mul _ _ j.2 k.2).const_mul _]
  simp_rw [integral_const_mul, hermite_gram, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

/-- `L²(γ)`-contractivity of the Ornstein–Uhlenbeck semigroup on the span, for `t ≥ 0`. -/
theorem ouSemigroup_l2_contraction {t : ℝ} (ht : 0 ≤ t) (a : Fin 4 → ℝ) :
    ∫ x, ouSemigroup t a x ^ 2 * gaussDensity x ≤ ∫ x, hermiteSpan a x ^ 2 * gaussDensity x := by
  rw [ouSemigroup, integral_hermiteSpan_sq, integral_hermiteSpan_sq]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [ouCoeff]
  have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  have he1 : Real.exp (-((k : ℕ) : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he0 := Real.exp_pos (-((k : ℕ) : ℝ) * t)
  have hf : (0 : ℝ) ≤ a k ^ 2 * ((k : ℕ)! : ℝ) := by positivity
  have hsq : Real.exp (-((k : ℕ) : ℝ) * t) ^ 2 ≤ 1 := by nlinarith
  calc (Real.exp (-((k : ℕ) : ℝ) * t) * a k) ^ 2 * ((k : ℕ)! : ℝ)
      = Real.exp (-((k : ℕ) : ℝ) * t) ^ 2 * (a k ^ 2 * ((k : ℕ)! : ℝ)) := by ring
    _ ≤ 1 * (a k ^ 2 * ((k : ℕ)! : ℝ)) := mul_le_mul_of_nonneg_right hsq hf
    _ = a k ^ 2 * ((k : ℕ)! : ℝ) := one_mul _

/-- Spectral-gap decay: the variance of `P_t f` decays at least like `e^{-2t}` times the variance
of `f`, where the mean of `f = ∑ a_k H_k` under `γ` is `a₀`. -/
theorem ouSemigroup_spectral_gap {t : ℝ} (ht : 0 ≤ t) (a : Fin 4 → ℝ) :
    (∫ x, ouSemigroup t a x ^ 2 * gaussDensity x) - a 0 ^ 2 ≤
      Real.exp (-2 * t) * ((∫ x, hermiteSpan a x ^ 2 * gaussDensity x) - a 0 ^ 2) := by
  rw [ouSemigroup, integral_hermiteSpan_sq, integral_hermiteSpan_sq]
  simp only [Fin.sum_univ_four, ouCoeff]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, neg_zero, zero_mul,
    Real.exp_zero, one_mul, Nat.factorial, Nat.cast_one, mul_one]
  norm_num
  have e2 : Real.exp (-(2 * t)) ^ 2 ≤ Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
  have e1 : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (-(3 * t)) ^ 2 ≤ Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; nlinarith
  have k2 : Real.exp (-(2 * t)) = Real.exp (-2 * t) := by ring_nf
  have h1 : 0 ≤ a 2 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ a 3 ^ 2 := sq_nonneg _
  have p2 := mul_le_mul_of_nonneg_right e2 h1
  have p3 := mul_le_mul_of_nonneg_right e3 h2
  rw [mul_pow, mul_pow, mul_pow, e1]
  rw [k2] at p2 ⊢
  linarith

/-- First derivatives of `H₀, …, H₃`. -/
def hermiteDeriv : ℕ → ℝ → ℝ
  | 1, _ => 1
  | 2, x => 2 * x
  | 3, x => 3 * x ^ 2 - 3
  | _, _ => 0

/-- Second derivatives of `H₀, …, H₃`. -/
def hermiteDeriv2 : ℕ → ℝ → ℝ
  | 2, _ => 2
  | 3, x => 6 * x
  | _, _ => 0

theorem hasDerivAt_hermite (k : ℕ) (hk : k < 4) (x : ℝ) :
    HasDerivAt (hermite k) (hermiteDeriv k x) x := by
  interval_cases k
  · exact hasDerivAt_const x (1 : ℝ)
  · exact hasDerivAt_id x
  · have e : hermite 2 = fun y => y ^ 2 - 1 := by funext y; rfl
    rw [e]
    have := (hasDerivAt_pow 2 x).sub_const 1
    convert this using 1; simp [hermiteDeriv]
  · have e : hermite 3 = fun y => y ^ 3 - 3 * id y := by funext y; rfl
    rw [e]
    have := (hasDerivAt_pow 3 x).sub ((hasDerivAt_id x).const_mul 3)
    convert this using 1; simp [hermiteDeriv]

theorem hasDerivAt_hermiteDeriv (k : ℕ) (hk : k < 4) (x : ℝ) :
    HasDerivAt (hermiteDeriv k) (hermiteDeriv2 k x) x := by
  interval_cases k
  · exact hasDerivAt_const x (0 : ℝ)
  · exact hasDerivAt_const x (1 : ℝ)
  · have e : hermiteDeriv 2 = fun y => 2 * id y := by funext y; rfl
    rw [e]
    have := (hasDerivAt_id x).const_mul (2 : ℝ)
    convert this using 1; simp [hermiteDeriv2]
  · have e : hermiteDeriv 3 = fun y => 3 * y ^ 2 - 3 := by funext y; rfl
    rw [e]
    have := ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).sub_const 3
    convert this using 1; simp [hermiteDeriv2]; ring

/-- The Hermite polynomials are eigenfunctions of the Ornstein–Uhlenbeck generator
`A = d²/dx² - x d/dx`: `H_k'' - x H_k' = -k H_k`. -/
theorem ou_generator_hermite (k : ℕ) (hk : k < 4) (x : ℝ) :
    hermiteDeriv2 k x - x * hermiteDeriv k x = -(k : ℝ) * hermite k x := by
  interval_cases k <;> simp [hermite, hermiteDeriv, hermiteDeriv2] <;> ring

end Gaussian

/-! ## 3. Uniform sectorial Joukowski–Stahl contraction -/

section Stahl

/-- The square root `ζ = √r e^{iϑ/2}` of `λ = r e^{iϑ}`. -/
noncomputable def sectorSqrt (r ϑ : ℝ) : ℂ :=
  (Real.sqrt r : ℂ) * Complex.exp ((ϑ / 2 : ℝ) * Complex.I)

theorem sectorSqrt_re (r ϑ : ℝ) : (sectorSqrt r ϑ).re = Real.sqrt r * Real.cos (ϑ / 2) := by
  rw [sectorSqrt, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem sectorSqrt_im (r ϑ : ℝ) : (sectorSqrt r ϑ).im = Real.sqrt r * Real.sin (ϑ / 2) := by
  rw [sectorSqrt, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- `ζ² = λ = r e^{iϑ}`. -/
theorem sectorSqrt_sq {r : ℝ} (hr : 0 ≤ r) (ϑ : ℝ) :
    sectorSqrt r ϑ ^ 2 = (r : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I) := by
  rw [sectorSqrt, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

theorem sectorSqrt_normSq {r : ℝ} (hr : 0 ≤ r) (ϑ : ℝ) :
    (sectorSqrt r ϑ).re ^ 2 + (sectorSqrt r ϑ).im ^ 2 = r := by
  rw [sectorSqrt_re, sectorSqrt_im, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq,
    mul_one, Real.sq_sqrt hr]

/-- On the sector `|ϑ| ≤ θ < π`, `Re ζ ≥ √r cos(θ/2)`. -/
theorem sectorSqrt_re_lower {r ϑ θ : ℝ} (hϑ : |ϑ| ≤ θ) (hθ : θ < π) :
    Real.sqrt r * Real.cos (θ / 2) ≤ (sectorSqrt r ϑ).re := by
  have hθ0 : 0 ≤ θ := (abs_nonneg ϑ).trans hϑ
  rw [sectorSqrt_re]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg r)
  rw [← Real.cos_abs (ϑ / 2), abs_div, abs_two]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
  linarith

theorem cos_half_pos {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π) : 0 < Real.cos (θ / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

/-- The explicit squared contraction constant
`ρ² = (r_max + 1 - 2√r_min cos(θ/2)) / (r_max + 1 + 2√r_min cos(θ/2))`. -/
noncomputable def stahlRhoSq (rmin rmax θ : ℝ) : ℝ :=
  (rmax + 1 - 2 * Real.sqrt rmin * Real.cos (θ / 2)) /
    (rmax + 1 + 2 * Real.sqrt rmin * Real.cos (θ / 2))

/-- The explicit uniform contraction constant `ρ = √(ρ²)`. -/
noncomputable def stahlRho (rmin rmax θ : ℝ) : ℝ := Real.sqrt (stahlRhoSq rmin rmax θ)

/-- **Uniform sectorial Joukowski–Stahl bound.** For `0 < r_min ≤ r ≤ r_max` and
`|ϑ| ≤ θ < π`, the Cayley image of `ζ = √r e^{iϑ/2}` satisfies `|(ζ-1)/(ζ+1)| ≤ ρ`. -/
theorem joukowski_sector_bound {rmin rmax r ϑ θ : ℝ} (hrmin : 0 < rmin) (hr1 : rmin ≤ r)
    (hr2 : r ≤ rmax) (hϑ : |ϑ| ≤ θ) (hθ : θ < π) :
    ‖(sectorSqrt r ϑ - 1) / (sectorSqrt r ϑ + 1)‖ ≤ stahlRho rmin rmax θ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg ϑ).trans hϑ
  have hr0 : 0 ≤ r := hrmin.le.trans hr1
  set a := (sectorSqrt r ϑ).re with ha
  set b := (sectorSqrt r ϑ).im with hb
  set c := Real.sqrt rmin * Real.cos (θ / 2) with hc
  have hcos := cos_half_pos hθ0 hθ
  have hc0 : 0 < c := mul_pos (Real.sqrt_pos.mpr hrmin) hcos
  have hca : c ≤ a := by
    have h1 : c ≤ Real.sqrt r * Real.cos (θ / 2) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr1) hcos.le
    exact h1.trans (sectorSqrt_re_lower hϑ hθ)
  have hab : a ^ 2 + b ^ 2 = r := sectorSqrt_normSq hr0 ϑ
  have hnum : ‖sectorSqrt r ϑ - 1‖ ^ 2 = r + 1 - 2 * a := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [← ha, ← hb]; nlinarith
  have hden : ‖sectorSqrt r ϑ + 1‖ ^ 2 = r + 1 + 2 * a := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    rw [← ha, ← hb]; nlinarith
  have hB : 0 < r + 1 + 2 * a := by linarith
  have hD : 0 < rmax + 1 + 2 * c := by linarith
  rw [stahlRho, ← abs_of_nonneg (norm_nonneg ((sectorSqrt r ϑ - 1) / (sectorSqrt r ϑ + 1)))]
  apply Real.abs_le_sqrt
  have hq : stahlRhoSq rmin rmax θ = (rmax + 1 - 2 * c) / (rmax + 1 + 2 * c) := by
    rw [stahlRhoSq, hc]; ring
  rw [norm_div, div_pow, hnum, hden, hq, div_le_div_iff₀ hB hD]
  nlinarith [mul_nonneg (sub_nonneg.mpr hca) (by linarith : (0 : ℝ) ≤ r + 1),
    mul_nonneg (hc0.le.trans hca) (sub_nonneg.mpr hr2)]

/-- The uniform constant is strictly less than one. -/
theorem stahlRho_lt_one {rmin rmax θ : ℝ} (hrmin : 0 < rmin) (hrr : rmin ≤ rmax)
    (hθ0 : 0 ≤ θ) (hθ : θ < π) : stahlRho rmin rmax θ < 1 := by
  have hc0 : 0 < Real.sqrt rmin * Real.cos (θ / 2) :=
    mul_pos (Real.sqrt_pos.mpr hrmin) (cos_half_pos hθ0 hθ)
  have hq : stahlRhoSq rmin rmax θ < 1 := by
    rw [stahlRhoSq, div_lt_one (by nlinarith)]
    nlinarith
  rw [stahlRho, ← Real.sqrt_one]
  rcases le_or_gt 0 (stahlRhoSq rmin rmax θ) with h | h
  · exact Real.sqrt_lt_sqrt h hq
  · rw [Real.sqrt_eq_zero_of_nonpos h.le, Real.sqrt_one]; norm_num

/-- Uniform sectorial contraction: a single `ρ < 1` bounds the Cayley image of `√λ` over the
whole truncated sector `{r e^{iϑ} : r_min ≤ r ≤ r_max, |ϑ| ≤ θ}`. -/
theorem joukowski_sector_uniform_contraction {rmin rmax θ : ℝ} (hrmin : 0 < rmin)
    (hrr : rmin ≤ rmax) (hθ0 : 0 ≤ θ) (hθ : θ < π) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ r ϑ : ℝ, rmin ≤ r → r ≤ rmax → |ϑ| ≤ θ →
      ‖(sectorSqrt r ϑ - 1) / (sectorSqrt r ϑ + 1)‖ ≤ ρ :=
  ⟨stahlRho rmin rmax θ, stahlRho_lt_one hrmin hrr hθ0 hθ,
    fun _ _ hr1 hr2 hϑ => joukowski_sector_bound hrmin hr1 hr2 hϑ hθ⟩

/-- Geometric decay of the powers of the Cayley factor, uniformly on the truncated sector. -/
theorem joukowski_sector_pow_bound {rmin rmax r ϑ θ : ℝ} (hrmin : 0 < rmin) (hr1 : rmin ≤ r)
    (hr2 : r ≤ rmax) (hϑ : |ϑ| ≤ θ) (hθ : θ < π) (n : ℕ) :
    ‖((sectorSqrt r ϑ - 1) / (sectorSqrt r ϑ + 1)) ^ n‖ ≤ stahlRho rmin rmax θ ^ n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (joukowski_sector_bound hrmin hr1 hr2 hϑ hθ) n

/-- Blaschke factor after the conformal opening of the cut: for `ζ > 0` and a point
`u + iv` with `u > 0`, `((ζ-u)² + v²)/((ζ+u)² + v²) < 1`. -/
theorem conformal_blaschke_factor_lt_one (ζ u v : ℝ) (hζ : 0 < ζ) (hu : 0 < u) :
    ((ζ - u) ^ 2 + v ^ 2) / ((ζ + u) ^ 2 + v ^ 2) < 1 := by
  have hden : 0 < (ζ + u) ^ 2 + v ^ 2 := by positivity
  rw [div_lt_one hden]
  nlinarith [mul_pos hζ hu]

/-- Pointwise addition of a constant. -/
def addConstFn {X : Type*} (u : X → ℝ) (c : ℝ) : X → ℝ := fun x => u x + c

/-- Supersolution telescope for a monotone scheme `S` with `S(f + c) ≤ S f + c` (`c ≥ 0`):
`S^n u₀ ≤ v_n + ∑_{k<n} δ_k`. -/
theorem monotone_scheme_supersolution_bound {X : Type*} (S : (X → ℝ) → (X → ℝ))
    (hmono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) → ∀ x, S f x ≤ S g x)
    (hshift : ∀ (f : X → ℝ) (c : ℝ), 0 ≤ c → ∀ x, S (addConstFn f c) x ≤ S f x + c)
    (u₀ : X → ℝ) (v : ℕ → X → ℝ) (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (h0 : ∀ x, u₀ x ≤ v 0 x) (hsuper : ∀ k x, S (v k) x ≤ v (k + 1) x + δ k) :
    ∀ (n : ℕ) (x : X), (S^[n] u₀) x ≤ v n x + ∑ k ∈ Finset.range n, δ k
  | 0, x => by simpa using h0 x
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have hC : 0 ≤ ∑ k ∈ Finset.range n, δ k := Finset.sum_nonneg fun k _ => hδ k
    have ih : ∀ y, (S^[n] u₀) y ≤ addConstFn (v n) (∑ k ∈ Finset.range n, δ k) y :=
      fun y => monotone_scheme_supersolution_bound S hmono hshift u₀ v δ hδ h0 hsuper n y
    have h1 := hmono _ _ ih x
    have h2 := hshift (v n) _ hC x
    linarith [hsuper n x]

/-- Subsolution telescope for a monotone scheme `S` with `S f - c ≤ S(f - c)` (`c ≥ 0`):
`w_n - ∑_{k<n} η_k ≤ S^n u₀`. -/
theorem monotone_scheme_subsolution_bound {X : Type*} (S : (X → ℝ) → (X → ℝ))
    (hmono : ∀ f g : X → ℝ, (∀ x, f x ≤ g x) → ∀ x, S f x ≤ S g x)
    (hshift : ∀ (f : X → ℝ) (c : ℝ), 0 ≤ c → ∀ x, S f x - c ≤ S (addConstFn f (-c)) x)
    (u₀ : X → ℝ) (w : ℕ → X → ℝ) (η : ℕ → ℝ) (hη : ∀ k, 0 ≤ η k)
    (h0 : ∀ x, w 0 x ≤ u₀ x) (hsub : ∀ k x, w (k + 1) x - η k ≤ S (w k) x) :
    ∀ (n : ℕ) (x : X), w n x - ∑ k ∈ Finset.range n, η k ≤ (S^[n] u₀) x
  | 0, x => by simpa using h0 x
  | n + 1, x => by
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    have hE : 0 ≤ ∑ k ∈ Finset.range n, η k := Finset.sum_nonneg fun k _ => hη k
    have ih : ∀ y, addConstFn (w n) (-∑ k ∈ Finset.range n, η k) y ≤ (S^[n] u₀) y := by
      intro y
      have := monotone_scheme_subsolution_bound S hmono hshift u₀ w η hη h0 hsub n y
      simp only [addConstFn]; linarith
    have h1 := hmono _ _ ih x
    have h2 := hshift (w n) _ hE x
    linarith [hsub n x]

/-- Two-sided a posteriori certificate: if both the numerical and the exact solution lie in the
envelope `[L, U]`, their pointwise distance is at most `U - L`. -/
theorem envelope_error_certificate {X : Type*} (unum uex L U : X → ℝ)
    (hnum : ∀ x, L x ≤ unum x ∧ unum x ≤ U x) (hex : ∀ x, L x ≤ uex x ∧ uex x ≤ U x) (x : X) :
    |unum x - uex x| ≤ U x - L x := by
  obtain ⟨h1, h2⟩ := hnum x
  obtain ⟨h3, h4⟩ := hex x
  rw [abs_le]; constructor <;> linarith

end Stahl

end ChernoffProductNotes.PorousHermiteStahl
