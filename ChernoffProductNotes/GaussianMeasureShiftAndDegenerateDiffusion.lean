import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Gaussian measure shifts, the drift coefficient two, and degenerate root-free diffusions

This file studies the small-time expansion of a Chernoff-type operator built from a Gaussian
measure with covariance `2 t g A` and an exponential (Girsanov) weight, together with two
measure-free alternatives: the pure Fréchet shift and root-free symmetric shifts for diffusion
matrices of arbitrary rank.

## Main results

* `gaussDensity_integral_one`, `gaussDensity_integral_mul_id`, `gaussDensity_integral_mul_sq`,
  `gaussDensity_integral_mul_cube`, `gaussDensity_integral_mul_four`: for `s > 0` and the density
  `ρₛ(y) = exp(-y²/(2s)) / √(2πs)` the Lebesgue integrals `∫ ρₛ yⁿ` equal `1, 0, s, 0, 3s²` for
  `n = 0, …, 4`.
* `heatKernel_moments`, `heatKernel_integrable_mul_pow`: the same for the heat-kernel density
  `exp(-y²/(4tga)) / √(4πtga)`, whose variance is `2tga`.
* `moment_coord`, `moment_coord2`, `moment_coord3`, `moment_coord4`: for the product Gaussian
  measure on `Fin d → ℝ` with independent coordinates of variances `vₖ` (computed with
  `integral_fintype_prod_eq_prod`), `E[yₖ] = 0`, `E[yₖ yₗ] = δₖₗ vₖ`, `E[yₖ yₗ yₘ] = 0`, and the
  Isserlis formula for fourth moments.  Degenerate variances `vₖ = 0` are allowed.
* `heatKernel_secondOrder_expectation` (one mode) and `gaussian_shift_secondOrder_expectation`
  (`d` independent modes, `A = diag(aₖ)`, `aₖ ≥ 0`): against the second-order expansion
  `W₂(y) = 1 + ⟨B/g, y⟩ + ½⟨B/g, y⟩²` of the weight `exp⟨B/g, y⟩` and the quadratic Taylor
  polynomial `φ + ⟨∇φ, y⟩ + ½⟨D²φ y, y⟩`, the Gaussian expectation with covariance `2 t g A` is,
  exactly,
  `φ + t g Tr(A D²φ) + 2 t ⟨A∇φ, B⟩ + t ⟨AB, B⟩ φ / g
     + t² (⟨AB, B⟩ Tr(A D²φ) + 2 ⟨D²φ AB, AB⟩)`.
  Thus the covariance `2 t g A` forces the coefficient `2` in front of the drift term and the sign
  `+` in front of `⟨AB, B⟩ φ / g`; the `t²` term is given in closed form.
* `cameron_martin_density_ratio`, `cameron_martin_sqrt_shift`: the Cameron–Martin density ratio
  on a real inner product space.
* `frechet_shift_drift`, `frechet_shift_drift_tendsto`, `pure_shift_generator`: the shift
  `f(x + τ B(x))` has derivative `Df(x) B(x)` at `τ = 0`.  No Gaussian measure is involved, so the
  statement holds also when `B(x) ∉ A^{1/2}(H)`, where the shifted and centred Gaussian measures
  are mutually singular (Feldman–Hájek) and no Girsanov density exists.
* `diffusionMatrix_posSemidef`, `weighted_directional_eq_matrix_hessian`,
  `symmetric_shift_defect`, `degenerate_rank_rootfree_diffusion_defect`,
  `degenerate_rank_rootfree_matrix_defect`: for root-free diffusion matrices
  `A(x) = ∑_q w_q v_q(x) v_q(x)ᵀ` of any rank, the symmetric shift step
  `∑_q w_q ½(f(x + √(2τ) v_q) + f(x − √(2τ) v_q))` equals
  `f(x) + τ ∑ᵢⱼ Aᵢⱼ(x) ∂ᵢ∂ⱼ f(x)` up to `τ²/6 · ∑_q w_q M_q`, where `M_q` bounds the fourth
  directional derivative.
* `diffusionMatrix_rankOne_det_zero`, `singular_planar_diffusion_defect`: the estimate covers
  singular matrices, `det A(x) = 0`.

## References

* I. D. Remizov, *Explicit formula for evolution semigroup for diffusion in Hilbert space*,
  Infin. Dimens. Anal. Quantum Probab. Relat. Top. 21 (2018).
* P. R. Chernoff, *Note on product formulas for operator semigroups*, J. Funct. Anal. 2 (1968).
* V. I. Bogachev, *Gaussian Measures*, Amer. Math. Soc., 1998.
* L. Isserlis, *On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables*, Biometrika 12 (1918).
-/

open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ChernoffProductNotes.GaussianShift

/-! ## One-dimensional Gaussian moments as Lebesgue integrals -/

/-- Centred Gaussian density with variance `s`. -/
noncomputable def gaussDensity (s y : ℝ) : ℝ :=
  (√(2 * π * s))⁻¹ * Real.exp (-y ^ 2 / (2 * s))

/-- Heat-kernel density `exp(-y²/(4tga)) / √(4πtga)`; its variance is `2tga`. -/
noncomputable def heatKernelDensity (t g a y : ℝ) : ℝ :=
  Real.exp (-y ^ 2 / (4 * t * g * a)) / √(4 * π * t * g * a)

/-- The heat-kernel density is the Gaussian density with variance `2tga`. -/
theorem heatKernelDensity_eq_gaussDensity (t g a y : ℝ) :
    heatKernelDensity t g a y = gaussDensity (2 * t * g * a) y := by
  unfold heatKernelDensity gaussDensity
  rw [show 4 * π * t * g * a = 2 * π * (2 * t * g * a) by ring,
    show 4 * t * g * a = 2 * (2 * t * g * a) by ring, div_eq_inv_mul]

/-- `yⁿ exp(-b y²)` is Lebesgue integrable for `b > 0`. -/
theorem integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (n : ℝ))
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  simpa [Real.rpow_natCast] using h

/-- Odd Gaussian moments vanish. -/
theorem integral_odd_pow_mul_exp_neg_mul_sq (b : ℝ) (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * Real.exp (-b * x ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => x ^ (2 * k + 1) * Real.exp (-b * x ^ 2)) volume
  have hodd : ∀ x : ℝ, (-x) ^ (2 * k + 1) * Real.exp (-b * (-x) ^ 2)
      = -(x ^ (2 * k + 1) * Real.exp (-b * x ^ 2)) := by
    intro x; rw [Odd.neg_pow ⟨k, rfl⟩, neg_sq]; ring
  simp only [hodd, integral_neg] at h
  linarith

/-- Even Gaussian moments through the Gamma function. -/
theorem integral_even_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) (q : ℝ)
    (hq : q = 2 * k) :
    ∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2)
      = b ^ (-(q + 1) / 2) * Real.Gamma ((q + 1) / 2) := by
  have h := integral_comp_abs (f := fun x : ℝ => x ^ (2 * k) * Real.exp (-b * x ^ 2))
  simp only [Even.pow_abs (even_two_mul k), sq_abs] at h
  rw [h]
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-b * x ^ 2)
      = ∫ x in Set.Ioi (0 : ℝ), x ^ q * Real.exp (-b * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [Real.rpow_two, hq, show ((2 : ℝ) * k) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [h2, integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by rw [hq]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith) hb]
  ring

/-- Moments of `gaussDensity` in terms of `∫ yⁿ exp(-y²/(2s))`. -/
theorem integral_gaussDensity_mul_pow (s : ℝ) (n : ℕ) :
    ∫ y, gaussDensity s y * y ^ n
      = (√(2 * π * s))⁻¹ * ∫ y : ℝ, y ^ n * Real.exp (-(1 / (2 * s)) * y ^ 2) := by
  rw [← integral_const_mul]
  congr 1; funext y
  unfold gaussDensity
  rw [show -y ^ 2 / (2 * s) = -(1 / (2 * s)) * y ^ 2 by ring]; ring

/-- `ρₛ(y) yⁿ` is Lebesgue integrable. -/
theorem integrable_gaussDensity_mul_pow {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Integrable (fun y => gaussDensity s y * y ^ n) := by
  have h := (integrable_pow_mul_exp_neg_mul_sq (b := 1 / (2 * s)) (by positivity) n).const_mul
    (√(2 * π * s))⁻¹
  refine h.congr (ae_of_all _ fun y => ?_)
  simp only [gaussDensity]
  rw [show -y ^ 2 / (2 * s) = -(1 / (2 * s)) * y ^ 2 by ring]; ring

private theorem inv_rpow_neg {c : ℝ} (hc : 0 < c) (r : ℝ) : (1 / c) ^ (-r) = c ^ r := by
  rw [one_div, Real.rpow_neg (inv_nonneg.2 hc.le), Real.inv_rpow hc.le, inv_inv]

private theorem sqrt_two_pi_mul {s : ℝ} (hs : 0 < s) : √(2 * π * s) = √(2 * s) * √π := by
  rw [show 2 * π * s = 2 * s * π by ring, Real.sqrt_mul (by positivity)]

/-- `∫ ρₛ = 1`. -/
theorem gaussDensity_integral_one {s : ℝ} (hs : 0 < s) : ∫ y, gaussDensity s y = 1 := by
  have h := integral_gaussDensity_mul_pow s 0
  simp only [pow_zero, mul_one, one_mul] at h
  rw [h]
  have h0 := integral_even_pow_mul_exp_neg_mul_sq (b := 1 / (2 * s)) (by positivity) 0 0 (by simp)
  simp only [mul_zero, pow_zero, one_mul] at h0
  rw [h0, show (-((0 : ℝ) + 1) / 2) = -(1 / 2) by norm_num, show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num,
    inv_rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq, sqrt_two_pi_mul hs]
  have : 0 < √(2 * s) := Real.sqrt_pos.2 (by positivity)
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- `∫ ρₛ(y) y dy = 0`. -/
theorem gaussDensity_integral_mul_id (s : ℝ) : ∫ y, gaussDensity s y * y = 0 := by
  have h := integral_gaussDensity_mul_pow s 1
  simp only [pow_one] at h
  rw [h]
  have h1 := integral_odd_pow_mul_exp_neg_mul_sq (1 / (2 * s)) 0
  simp only [mul_zero, zero_add, pow_one] at h1
  rw [h1, mul_zero]

/-- `∫ ρₛ(y) y² dy = s`. -/
theorem gaussDensity_integral_mul_sq {s : ℝ} (hs : 0 < s) : ∫ y, gaussDensity s y * y ^ 2 = s := by
  rw [integral_gaussDensity_mul_pow]
  have h0 := integral_even_pow_mul_exp_neg_mul_sq (b := 1 / (2 * s)) (by positivity) 1 2 (by norm_num)
  rw [show 2 * 1 = 2 from rfl] at h0
  rw [h0, show (-((2 : ℝ) + 1) / 2) = -(1 + 1 / 2) by norm_num,
    show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, inv_rpow_neg (by positivity),
    Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, sqrt_two_pi_mul hs]
  have : 0 < √(2 * s) := Real.sqrt_pos.2 (by positivity)
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- `∫ ρₛ(y) y³ dy = 0`. -/
theorem gaussDensity_integral_mul_cube (s : ℝ) : ∫ y, gaussDensity s y * y ^ 3 = 0 := by
  rw [integral_gaussDensity_mul_pow]
  have h1 := integral_odd_pow_mul_exp_neg_mul_sq (1 / (2 * s)) 1
  rw [show 2 * 1 + 1 = 3 from rfl] at h1
  rw [h1, mul_zero]

/-- `∫ ρₛ(y) y⁴ dy = 3 s²`. -/
theorem gaussDensity_integral_mul_four {s : ℝ} (hs : 0 < s) :
    ∫ y, gaussDensity s y * y ^ 4 = 3 * s ^ 2 := by
  rw [integral_gaussDensity_mul_pow]
  have h0 := integral_even_pow_mul_exp_neg_mul_sq (b := 1 / (2 * s)) (by positivity) 2 4 (by norm_num)
  rw [show 2 * 2 = 4 from rfl] at h0
  have hG : Real.Gamma (5 / 2) = 3 / 4 * √π := by
    rw [show (5 / 2 : ℝ) = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [h0, show (-((4 : ℝ) + 1) / 2) = -(2 + 1 / 2) by norm_num,
    show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num, inv_rpow_neg (by positivity),
    Real.rpow_add (by positivity), ← Real.sqrt_eq_rpow, hG, sqrt_two_pi_mul hs,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have : 0 < √(2 * s) := Real.sqrt_pos.2 (by positivity)
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  ring


/-! ## Moments of Mathlib's centred Gaussian `gaussianReal 0 v` -/

/-- The `n`-th moment of the centred Gaussian `gaussianReal 0 v`. -/
noncomputable def gaussMoment (v : ℝ≥0) (n : ℕ) : ℝ := ∫ x, x ^ n ∂(gaussianReal 0 v)

/-- Mathlib's centred Gaussian density coincides with `gaussDensity`. -/
theorem gaussianPDFReal_zero_eq (v : ℝ≥0) (x : ℝ) : gaussianPDFReal 0 v x = gaussDensity v x := by
  simp [gaussianPDFReal, gaussDensity]

/-- For `v ≠ 0` the moment is a Lebesgue integral against `gaussDensity v`. -/
theorem integral_pow_gaussianReal_eq {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    gaussMoment v n = ∫ x, gaussDensity v x * x ^ n := by
  rw [gaussMoment, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, gaussianPDFReal_zero_eq]

/-- All polynomial moments of `gaussianReal 0 v` are finite. -/
theorem integrable_pow_gaussianReal (v : ℝ≥0) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v) (n : ENNReal) (ENNReal.natCast_ne_top n)).integrable_norm_pow'
  refine h.mono' (continuous_pow n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp [norm_pow]

/-- Zeroth moment. -/
@[simp] theorem gaussMoment_zero (v : ℝ≥0) : gaussMoment v 0 = 1 := by simp [gaussMoment]

/-- First moment. -/
@[simp] theorem gaussMoment_one (v : ℝ≥0) : gaussMoment v 1 = 0 := by
  simp [gaussMoment, integral_id_gaussianReal]

private theorem pos_of_ne {v : ℝ≥0} (hv : v ≠ 0) : (0 : ℝ) < v := by
  exact_mod_cast pos_iff_ne_zero.2 hv

/-- Second moment, valid also for `v = 0`. -/
@[simp] theorem gaussMoment_two (v : ℝ≥0) : gaussMoment v 2 = v := by
  by_cases hv : v = 0
  · subst hv; simp [gaussMoment]
  · rw [integral_pow_gaussianReal_eq hv, gaussDensity_integral_mul_sq (pos_of_ne hv)]

/-- Third moment. -/
@[simp] theorem gaussMoment_three (v : ℝ≥0) : gaussMoment v 3 = 0 := by
  by_cases hv : v = 0
  · subst hv; simp [gaussMoment]
  · rw [integral_pow_gaussianReal_eq hv, gaussDensity_integral_mul_cube]

/-- Fourth moment. -/
@[simp] theorem gaussMoment_four (v : ℝ≥0) : gaussMoment v 4 = 3 * (v : ℝ) ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp [gaussMoment]
  · rw [integral_pow_gaussianReal_eq hv, gaussDensity_integral_mul_four (pos_of_ne hv)]

/-! ## Product Gaussian measure on `Fin d → ℝ` -/

section Product

variable {d : ℕ}

/-- Product Gaussian measure on `Fin d → ℝ` with independent centred coordinates of variances
`vₖ` (diagonal covariance). -/
noncomputable def gaussianProduct (v : Fin d → ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi (fun k => gaussianReal 0 (v k))

instance (v : Fin d → ℝ≥0) : IsProbabilityMeasure (gaussianProduct v) := by
  unfold gaussianProduct; infer_instance

/-- Fubini for monomials: `E[∏ⱼ yⱼ^{cⱼ}] = ∏ⱼ E[yⱼ^{cⱼ}]`. -/
theorem integral_prod_pow (v : Fin d → ℝ≥0) (c : Fin d → ℕ) :
    ∫ y, ∏ j, y j ^ c j ∂(gaussianProduct v) = ∏ j, gaussMoment (v j) (c j) := by
  unfold gaussianProduct gaussMoment
  exact integral_fintype_prod_eq_prod (fun j (x : ℝ) => x ^ c j)

/-- Monomials are integrable for the product Gaussian measure. -/
theorem integrable_prod_pow (v : Fin d → ℝ≥0) (c : Fin d → ℕ) :
    Integrable (fun y : Fin d → ℝ => ∏ j, y j ^ c j) (gaussianProduct v) :=
  Integrable.fintype_prod (f := fun j (x : ℝ) => x ^ c j)
    (fun j => integrable_pow_gaussianReal (v j) (c j))

/-- Indicator exponent of the coordinate `k`. -/
def ix (k : Fin d) : Fin d → ℕ := fun j => if j = k then 1 else 0

/-- `∏ⱼ yⱼ^{δⱼₖ} = yₖ`. -/
theorem prod_pow_ix (y : Fin d → ℝ) (k : Fin d) : ∏ j, y j ^ ix k j = y k := by
  simp [ix, pow_ite]

/-- Exponents add under products. -/
theorem prod_pow_add (y : Fin d → ℝ) (a b : Fin d → ℕ) :
    ∏ j, y j ^ (a j + b j) = (∏ j, y j ^ a j) * ∏ j, y j ^ b j := by
  simp [pow_add, Finset.prod_mul_distrib]

/-- Monomial representation of a coordinate. -/
theorem mono1 (y : Fin d → ℝ) (k : Fin d) : y k = ∏ j, y j ^ ix k j := (prod_pow_ix y k).symm

/-- Monomial representation of `yₖ yₗ`. -/
theorem mono2 (y : Fin d → ℝ) (k l : Fin d) : y k * y l = ∏ j, y j ^ (ix k j + ix l j) := by
  rw [prod_pow_add, prod_pow_ix, prod_pow_ix]

/-- Monomial representation of `yₖ yₗ yₘ`. -/
theorem mono3 (y : Fin d → ℝ) (k l m : Fin d) :
    y k * y l * y m = ∏ j, y j ^ (ix k j + ix l j + ix m j) := by
  rw [prod_pow_add, prod_pow_add, prod_pow_ix, prod_pow_ix, prod_pow_ix]

/-- Monomial representation of `yₖ yₗ yₘ yₙ`. -/
theorem mono4 (y : Fin d → ℝ) (k l m n : Fin d) :
    y k * y l * y m * y n = ∏ j, y j ^ (ix k j + ix l j + ix m j + ix n j) := by
  rw [prod_pow_add, prod_pow_add, prod_pow_add, prod_pow_ix, prod_pow_ix, prod_pow_ix, prod_pow_ix]

/-- A product of moments vanishes if one exponent is `1` or `3`. -/
theorem prod_gaussMoment_eq_zero (v : Fin d → ℝ≥0) (c : Fin d → ℕ) (j : Fin d)
    (h : c j = 1 ∨ c j = 3) : ∏ i, gaussMoment (v i) (c i) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rcases h with h | h <;> simp [h]

variable (v : Fin d → ℝ≥0)

/-- Coordinates are integrable. -/
theorem integrable_coord (k : Fin d) : Integrable (fun y : Fin d → ℝ => y k) (gaussianProduct v) := by
  simpa only [← mono1] using integrable_prod_pow v (ix k)

/-- Products of two coordinates are integrable. -/
theorem integrable_coord2 (k l : Fin d) :
    Integrable (fun y : Fin d → ℝ => y k * y l) (gaussianProduct v) := by
  simpa only [← mono2] using integrable_prod_pow v (fun j => ix k j + ix l j)

/-- Products of three coordinates are integrable. -/
theorem integrable_coord3 (k l m : Fin d) :
    Integrable (fun y : Fin d → ℝ => y k * y l * y m) (gaussianProduct v) := by
  simpa only [← mono3] using integrable_prod_pow v (fun j => ix k j + ix l j + ix m j)

/-- Products of four coordinates are integrable. -/
theorem integrable_coord4 (k l m n : Fin d) :
    Integrable (fun y : Fin d → ℝ => y k * y l * y m * y n) (gaussianProduct v) := by
  simpa only [← mono4] using integrable_prod_pow v (fun j => ix k j + ix l j + ix m j + ix n j)

/-- `E[yₖ] = 0`. -/
theorem moment_coord (k : Fin d) : ∫ y, y k ∂(gaussianProduct v) = 0 := by
  simp_rw [mono1 _ k]
  rw [integral_prod_pow]
  exact prod_gaussMoment_eq_zero v _ k (Or.inl (by simp [ix]))

/-- `E[yₖ yₗ] = δₖₗ vₖ`. -/
theorem moment_coord2 (k l : Fin d) :
    ∫ y, y k * y l ∂(gaussianProduct v) = if k = l then (v k : ℝ) else 0 := by
  simp_rw [mono2 _ k l]
  rw [integral_prod_pow]
  by_cases h : k = l
  · subst h
    rw [Finset.prod_eq_single k (fun j _ hj => by simp [ix, hj]) (by simp)]
    simp [ix]
  · rw [prod_gaussMoment_eq_zero v _ k (Or.inl (by simp [ix, h])), if_neg h]

/-- `E[yₖ yₗ yₘ] = 0`. -/
theorem moment_coord3 (k l m : Fin d) : ∫ y, y k * y l * y m ∂(gaussianProduct v) = 0 := by
  simp_rw [mono3 _ k l m]
  rw [integral_prod_pow]
  by_cases hkl : k = l
  · subst hkl
    by_cases hkm : k = m
    · subst hkm; exact prod_gaussMoment_eq_zero v _ k (Or.inr (by simp [ix]))
    · exact prod_gaussMoment_eq_zero v _ m (Or.inl (by simp [ix, Ne.symm hkm]))
  · by_cases hkm : k = m
    · subst hkm; exact prod_gaussMoment_eq_zero v _ l (Or.inl (by simp [ix, Ne.symm hkl]))
    · exact prod_gaussMoment_eq_zero v _ k (Or.inl (by simp [ix, hkl, hkm]))

/-- Fourth mixed moment (Isserlis formula). -/
theorem moment_coord4 (k l m n : Fin d) :
    ∫ y, y k * y l * y m * y n ∂(gaussianProduct v)
      = (if k = l ∧ m = n then (v k : ℝ) * v m else 0)
        + (if k = m ∧ l = n then (v k : ℝ) * v l else 0)
        + (if k = n ∧ l = m then (v k : ℝ) * v l else 0) := by
  simp_rw [mono4 _ k l m n]
  rw [integral_prod_pow]
  by_cases hkl : k = l
  · subst hkl
    by_cases hmn : m = n
    · subst hmn
      by_cases hkm : k = m
      · subst hkm
        rw [Finset.prod_eq_single k (fun j _ hj => by simp [ix, hj]) (by simp)]
        simp [ix]; ring
      · rw [Fintype.prod_eq_mul k m hkm (fun j hj => by simp [ix, hj.1, hj.2])]
        simp [ix, hkm, Ne.symm hkm]
    · by_cases hkm : k = m
      · subst hkm
        rw [prod_gaussMoment_eq_zero v _ n (Or.inl (by simp [ix, Ne.symm hmn]))]
        simp [hmn]
      · rw [prod_gaussMoment_eq_zero v _ m (Or.inl (by simp [ix, Ne.symm hkm, hmn]))]
        simp [hmn, hkm]
  · by_cases hkm : k = m
    · subst hkm
      by_cases hln : l = n
      · subst hln
        rw [Fintype.prod_eq_mul k l hkl (fun j hj => by simp [ix, hj.1, hj.2])]
        simp [ix, hkl, Ne.symm hkl]
      · rw [prod_gaussMoment_eq_zero v _ l (Or.inl (by simp [ix, Ne.symm hkl, hln]))]
        simp [hkl, hln, Ne.symm hkl]
    · by_cases hkn : k = n
      · subst hkn
        by_cases hlm : l = m
        · subst hlm
          rw [Fintype.prod_eq_mul k l hkl (fun j hj => by simp [ix, hj.1, hj.2])]
          simp [ix, hkl, Ne.symm hkl]
        · rw [prod_gaussMoment_eq_zero v _ l (Or.inl (by simp [ix, Ne.symm hkl, hlm]))]
          simp [hkl, hlm, hkm]
      · rw [prod_gaussMoment_eq_zero v _ k (Or.inl (by simp [ix, hkl, hkm, hkn]))]
        simp [hkl, hkm, hkn]

end Product


/-! ## Expectations of polynomials of degree at most four -/

section Expectation

variable {d : ℕ} (v : Fin d → ℝ≥0)

/-- Linear form `y ↦ ∑ₖ cₖ yₖ`. -/
def linForm (c : Fin d → ℝ) (y : Fin d → ℝ) : ℝ := ∑ k, c k * y k

/-- Quadratic form `y ↦ ∑ₖₗ Cₖₗ yₖ yₗ`. -/
def quadForm (C : Fin d → Fin d → ℝ) (y : Fin d → ℝ) : ℝ := ∑ k, ∑ l, C k l * (y k * y l)

/-- Linear forms are integrable. -/
theorem integrable_linForm (c : Fin d → ℝ) : Integrable (linForm c) (gaussianProduct v) := by
  unfold linForm
  exact integrable_finsetSum _ (fun k _ => (integrable_coord v k).const_mul (c k))

/-- Quadratic forms are integrable. -/
theorem integrable_quadForm (C : Fin d → Fin d → ℝ) :
    Integrable (quadForm C) (gaussianProduct v) := by
  unfold quadForm
  exact integrable_finsetSum _ (fun k _ => integrable_finsetSum _
    (fun l _ => (integrable_coord2 v k l).const_mul (C k l)))

/-- `⟨b, y⟩⟨c, y⟩` is the quadratic form of `b cᵀ`. -/
theorem linForm_mul_linForm (b c : Fin d → ℝ) (y : Fin d → ℝ) :
    linForm b y * linForm c y = quadForm (fun k l => b k * c l) y := by
  simp only [linForm, quadForm, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Expansion of a cubic product into monomials. -/
theorem quadForm_mul_linForm_eq (C : Fin d → Fin d → ℝ) (c : Fin d → ℝ) (y : Fin d → ℝ) :
    quadForm C y * linForm c y = ∑ k, ∑ l, ∑ m, C k l * c m * (y k * y l * y m) := by
  simp only [linForm, quadForm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Expansion of a quartic product into monomials. -/
theorem quadForm_mul_quadForm_eq (C D : Fin d → Fin d → ℝ) (y : Fin d → ℝ) :
    quadForm C y * quadForm D y
      = ∑ k, ∑ m, ∑ l, ∑ n, C k l * D m n * (y k * y l * y m * y n) := by
  simp only [quadForm, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => by ring

/-- Cubic products are integrable. -/
theorem integrable_quadForm_mul_linForm (C : Fin d → Fin d → ℝ) (c : Fin d → ℝ) :
    Integrable (fun y => quadForm C y * linForm c y) (gaussianProduct v) := by
  simp_rw [quadForm_mul_linForm_eq]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun m _ => (integrable_coord3 v k l m).const_mul _

/-- Quartic products are integrable. -/
theorem integrable_quadForm_mul_quadForm (C D : Fin d → Fin d → ℝ) :
    Integrable (fun y => quadForm C y * quadForm D y) (gaussianProduct v) := by
  simp_rw [quadForm_mul_quadForm_eq]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun n _ =>
      (integrable_coord4 v k l m n).const_mul _

/-- `E[⟨c, y⟩] = 0`. -/
theorem integral_linForm (c : Fin d → ℝ) : ∫ y, linForm c y ∂(gaussianProduct v) = 0 := by
  unfold linForm
  rw [integral_finsetSum _ (fun k _ => (integrable_coord v k).const_mul (c k))]
  simp [integral_const_mul, moment_coord]

/-- `E[⟨C y, y⟩] = ∑ₖ Cₖₖ vₖ`. -/
theorem integral_quadForm (C : Fin d → Fin d → ℝ) :
    ∫ y, quadForm C y ∂(gaussianProduct v) = ∑ k, C k k * v k := by
  unfold quadForm
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _
    (fun l _ => (integrable_coord2 v k l).const_mul (C k l)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ (fun l _ => (integrable_coord2 v k l).const_mul (C k l))]
  simp [integral_const_mul, moment_coord2]

/-- `E[⟨b, y⟩⟨c, y⟩] = ∑ₖ bₖ cₖ vₖ`. -/
theorem integral_linForm_mul_linForm (b c : Fin d → ℝ) :
    ∫ y, linForm b y * linForm c y ∂(gaussianProduct v) = ∑ k, b k * c k * v k := by
  simp_rw [linForm_mul_linForm]
  exact integral_quadForm v _

/-- Odd moments of order three vanish: `E[⟨C y, y⟩⟨c, y⟩] = 0`. -/
theorem integral_quadForm_mul_linForm (C : Fin d → Fin d → ℝ) (c : Fin d → ℝ) :
    ∫ y, quadForm C y * linForm c y ∂(gaussianProduct v) = 0 := by
  simp_rw [quadForm_mul_linForm_eq]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun m _ => (integrable_coord3 v k l m).const_mul _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun m _ => (integrable_coord3 v k l m).const_mul _]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => (integrable_coord3 v k l m).const_mul _]
  simp [integral_const_mul, moment_coord3]

/-- Contraction of two matrices against the Isserlis pairing. -/
theorem isserlis_sum (C D : Fin d → Fin d → ℝ) (w : Fin d → ℝ) :
    ∑ k, ∑ m, ∑ l, ∑ n, C k l * D m n *
        ((if k = l ∧ m = n then w k * w m else 0) + (if k = m ∧ l = n then w k * w l else 0)
          + (if k = n ∧ l = m then w k * w l else 0))
      = (∑ k, C k k * w k) * (∑ m, D m m * w m) + ∑ k, ∑ l, C k l * D k l * (w k * w l)
        + ∑ k, ∑ l, C k l * D l k * (w k * w l) := by
  simp only [mul_add, Finset.sum_add_distrib]
  have h1 : ∑ k, ∑ m, ∑ l, ∑ n, C k l * D m n * (if k = l ∧ m = n then w k * w m else 0)
      = (∑ k, C k k * w k) * (∑ m, D m m * w m) := by
    simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
  have h2 : ∑ k, ∑ m, ∑ l, ∑ n, C k l * D m n * (if k = m ∧ l = n then w k * w l else 0)
      = ∑ k, ∑ l, C k l * D k l * (w k * w l) := by
    simp only [ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h3 : ∑ k, ∑ m, ∑ l, ∑ n, C k l * D m n * (if k = n ∧ l = m then w k * w l else 0)
      = ∑ k, ∑ l, C k l * D l k * (w k * w l) := by
    simp only [ite_and, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1, h2, h3]

/-- Fourth-order moment of a product of two quadratic forms (Isserlis/Wick). -/
theorem integral_quadForm_mul_quadForm (C D : Fin d → Fin d → ℝ) :
    ∫ y, quadForm C y * quadForm D y ∂(gaussianProduct v)
      = (∑ k, C k k * v k) * (∑ m, D m m * v m) + ∑ k, ∑ l, C k l * D k l * ((v k : ℝ) * v l)
        + ∑ k, ∑ l, C k l * D l k * ((v k : ℝ) * v l) := by
  simp_rw [quadForm_mul_quadForm_eq]
  rw [← isserlis_sum C D (fun k => (v k : ℝ))]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun n _ =>
      (integrable_coord4 v k l m n).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun n _ =>
      (integrable_coord4 v k l m n).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun n _ =>
      (integrable_coord4 v k l m n).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun n _ => (integrable_coord4 v k l m n).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, moment_coord4]

end Expectation


/-! ## Second-order Girsanov weight against the quadratic Taylor polynomial -/

section Girsanov

variable {d : ℕ}

private theorem iadd {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg

/-- **Second-order weight against the quadratic Taylor polynomial, general variances.** For
the product Gaussian with variances `vₖ` and weight coefficients `bₖ`, the expectation is an
explicit polynomial in the data; the last group of terms comes from fourth moments. -/
theorem integral_secondOrderWeight_mul_quadraticTaylor (v : Fin d → ℝ≥0) (b p : Fin d → ℝ)
    (φ : ℝ) (H : Fin d → Fin d → ℝ) :
    ∫ y, (1 + linForm b y + linForm b y ^ 2 / 2) * (φ + linForm p y + quadForm H y / 2)
        ∂(gaussianProduct v)
      = φ + (∑ k, H k k * v k) / 2 + ∑ k, b k * p k * v k + φ / 2 * ∑ k, b k * b k * v k
        + ((∑ k, b k * b k * v k) * (∑ m, H m m * v m)
          + ∑ k, ∑ l, b k * b l * H k l * ((v k : ℝ) * v l)
          + ∑ k, ∑ l, b k * b l * H l k * ((v k : ℝ) * v l)) / 4 := by
  set bb : Fin d → Fin d → ℝ := fun k l => b k * b l with hbb
  have key : ∀ y, (1 + linForm b y + linForm b y ^ 2 / 2) * (φ + linForm p y + quadForm H y / 2)
      = φ + linForm p y + 1 / 2 * quadForm H y + φ * linForm b y
        + linForm b y * linForm p y + 1 / 2 * (quadForm H y * linForm b y)
        + φ / 2 * quadForm bb y + 1 / 2 * (quadForm bb y * linForm p y)
        + 1 / 4 * (quadForm bb y * quadForm H y) := by
    intro y
    have h := linForm_mul_linForm b b y
    linear_combination (1 / 2 * (φ + linForm p y + quadForm H y / 2)) * h
  simp_rw [key]
  have i0 : Integrable (fun _ : Fin d → ℝ => φ) (gaussianProduct v) := integrable_const φ
  have i1 := integrable_linForm v p
  have i2 := (integrable_quadForm v H).const_mul (1 / 2)
  have i3 := (integrable_linForm v b).const_mul φ
  have i4 : Integrable (fun y => linForm b y * linForm p y) (gaussianProduct v) := by
    simp_rw [linForm_mul_linForm]; exact integrable_quadForm v _
  have i5 := (integrable_quadForm_mul_linForm v H b).const_mul (1 / 2)
  have i6 := (integrable_quadForm v bb).const_mul (φ / 2)
  have i7 := (integrable_quadForm_mul_linForm v bb p).const_mul (1 / 2)
  have i8 := (integrable_quadForm_mul_quadForm v bb H).const_mul (1 / 4)
  rw [integral_add ?_ i8, integral_add ?_ i7, integral_add ?_ i6, integral_add ?_ i5,
    integral_add ?_ i4, integral_add ?_ i3, integral_add ?_ i2, integral_add i0 i1]
  rotate_left
  · exact iadd i0 i1
  · exact iadd (iadd i0 i1) i2
  · exact iadd (iadd (iadd i0 i1) i2) i3
  · exact iadd (iadd (iadd (iadd i0 i1) i2) i3) i4
  · exact iadd (iadd (iadd (iadd (iadd i0 i1) i2) i3) i4) i5
  · exact iadd (iadd (iadd (iadd (iadd (iadd i0 i1) i2) i3) i4) i5) i6
  · exact iadd (iadd (iadd (iadd (iadd (iadd (iadd i0 i1) i2) i3) i4) i5) i6) i7
  simp only [integral_const_mul, integral_linForm, integral_quadForm,
    integral_linForm_mul_linForm, integral_quadForm_mul_linForm, integral_quadForm_mul_quadForm,
    integral_const, hbb]
  simp
  ring

/-- Variances `σₖ² = 2 t g aₖ` from the diagonal covariance `2 t g A`. -/
noncomputable def covarianceDiag (t g : ℝ) (a : Fin d → ℝ) : Fin d → ℝ≥0 :=
  fun k => (2 * t * g * a k).toNNReal

/-- **Gaussian covariance-shift identity, `d` independent modes.** With covariance
`2 t g A`, `A = diag(aₖ)` (degenerate `aₖ = 0` allowed), weight coefficients `B/g`, and a
symmetric Hessian `H`, the expectation of `W₂ · (quadratic Taylor polynomial)` equals
`φ + t g Tr(A H) + 2 t ⟨A∇φ, B⟩ + t ⟨AB, B⟩ φ / g + t² (⟨AB, B⟩ Tr(A H) + 2 ⟨H AB, AB⟩)`. -/
theorem gaussian_shift_secondOrder_expectation (t g : ℝ) (ht : 0 ≤ t) (hg : 0 < g)
    (a : Fin d → ℝ) (ha : ∀ k, 0 ≤ a k) (B p : Fin d → ℝ) (φ : ℝ) (H : Fin d → Fin d → ℝ)
    (hH : ∀ k l, H k l = H l k) :
    ∫ y, (1 + linForm (fun k => B k / g) y + linForm (fun k => B k / g) y ^ 2 / 2)
          * (φ + linForm p y + quadForm H y / 2) ∂(gaussianProduct (covarianceDiag t g a))
      = φ + t * g * (∑ k, a k * H k k) + 2 * t * (∑ k, a k * p k * B k)
        + t * (∑ k, a k * B k ^ 2) * φ / g
        + t ^ 2 * ((∑ k, a k * B k ^ 2) * (∑ k, a k * H k k)
          + 2 * ∑ k, ∑ l, a k * B k * H k l * (a l * B l)) := by
  rw [integral_secondOrderWeight_mul_quadraticTaylor]
  have hv : ∀ k, ((covarianceDiag t g a k : ℝ≥0) : ℝ) = 2 * t * g * a k := fun k =>
    Real.coe_toNNReal _ (mul_nonneg (by positivity) (ha k))
  simp only [hv]
  have hg0 : g ≠ 0 := hg.ne'
  have h1 : ∑ k, H k k * (2 * t * g * a k) = 2 * t * g * ∑ k, a k * H k k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k, B k / g * p k * (2 * t * g * a k) = 2 * t * ∑ k, a k * p k * B k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by field_simp
  have h3 : ∑ k, B k / g * (B k / g) * (2 * t * g * a k) = 2 * t / g * ∑ k, a k * B k ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by field_simp
  have h4 : ∑ k, ∑ l, B k / g * (B l / g) * H k l * (2 * t * g * a k * (2 * t * g * a l))
      = 4 * t ^ 2 * ∑ k, ∑ l, a k * B k * H k l * (a l * B l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by field_simp; ring
  have h5 : ∑ k, ∑ l, B k / g * (B l / g) * H l k * (2 * t * g * a k * (2 * t * g * a l))
      = 4 * t ^ 2 * ∑ k, ∑ l, a k * B k * H k l * (a l * B l) := by
    simp_rw [← hH]; exact h4
  rw [h1, h2, h3, h4, h5]
  field_simp
  ring

end Girsanov


/-! ## The one-dimensional heat-kernel statements with Lebesgue integrals -/

section OneMode

/-- `E[1] = 1`, `E[y] = 0`, `E[y²] = 2 t g a` for the density
`exp(-y²/(4 t g a)) / √(4 π t g a)`, as Lebesgue integrals on `ℝ`. -/
theorem heatKernel_moments {t g a : ℝ} (ht : 0 < t) (hg : 0 < g) (ha : 0 < a) :
    ∫ y, heatKernelDensity t g a y = 1 ∧ ∫ y, heatKernelDensity t g a y * y = 0
      ∧ ∫ y, heatKernelDensity t g a y * y ^ 2 = 2 * t * g * a := by
  have hs : 0 < 2 * t * g * a := by positivity
  simp_rw [heatKernelDensity_eq_gaussDensity]
  exact ⟨gaussDensity_integral_one hs, gaussDensity_integral_mul_id _,
    gaussDensity_integral_mul_sq hs⟩

/-- Integrability of `ρ(y) yⁿ` for the heat-kernel density. -/
theorem heatKernel_integrable_mul_pow {t g a : ℝ} (ht : 0 < t) (hg : 0 < g) (ha : 0 < a)
    (n : ℕ) : Integrable (fun y => heatKernelDensity t g a y * y ^ n) := by
  simp_rw [heatKernelDensity_eq_gaussDensity]
  exact integrable_gaussDensity_mul_pow (by positivity) n

/-- **Gaussian covariance-shift identity, one mode, exact in `t`.** For the heat-kernel density
of variance `2tga` (Lebesgue integral on `ℝ`):
`∫ ρ (1 + βy + β²y²/2)(φ + p y + H y²/2) dy = φ + t g a H + 2 t a p B + t a B² φ / g + 3 t² a² B² H`
with `β = B/g`. -/
theorem heatKernel_secondOrder_expectation {t g a : ℝ} (ht : 0 < t) (hg : 0 < g) (ha : 0 < a)
    (B p H φ : ℝ) :
    ∫ y, heatKernelDensity t g a y
        * ((1 + B / g * y + (B / g * y) ^ 2 / 2) * (φ + p * y + H * y ^ 2 / 2))
      = φ + t * g * a * H + 2 * t * a * p * B + t * a * B ^ 2 * φ / g
        + 3 * t ^ 2 * a ^ 2 * B ^ 2 * H := by
  have hs : 0 < 2 * t * g * a := by positivity
  simp_rw [heatKernelDensity_eq_gaussDensity]
  set s := 2 * t * g * a with hsdef
  set β := B / g with hβ
  have key : ∀ y, gaussDensity s y * ((1 + β * y + (β * y) ^ 2 / 2) * (φ + p * y + H * y ^ 2 / 2))
      = φ * (gaussDensity s y * y ^ 0) + (p + β * φ) * (gaussDensity s y * y ^ 1)
        + (H / 2 + β * p + β ^ 2 * φ / 2) * (gaussDensity s y * y ^ 2)
        + (β * H / 2 + β ^ 2 * p / 2) * (gaussDensity s y * y ^ 3)
        + β ^ 2 * H / 4 * (gaussDensity s y * y ^ 4) := by
    intro y; ring
  simp_rw [key]
  have J : ∀ (n : ℕ) (c : ℝ), Integrable (fun y => c * (gaussDensity s y * y ^ n)) :=
    fun n c => (integrable_gaussDensity_mul_pow hs n).const_mul c
  rw [integral_add ?_ (J 4 _), integral_add ?_ (J 3 _), integral_add ?_ (J 2 _),
    integral_add (J 0 _) (J 1 _)]
  rotate_left
  · exact (J 0 _).add (J 1 _)
  · exact ((J 0 _).add (J 1 _)).add (J 2 _)
  · exact (((J 0 _).add (J 1 _)).add (J 2 _)).add (J 3 _)
  have m0 : ∫ y, gaussDensity s y * y ^ 0 = 1 := by
    simpa using gaussDensity_integral_one hs
  have m1 : ∫ y, gaussDensity s y * y ^ 1 = 0 := by
    simpa using gaussDensity_integral_mul_id s
  simp only [integral_const_mul, m0, m1, gaussDensity_integral_mul_sq hs,
    gaussDensity_integral_mul_cube, gaussDensity_integral_mul_four hs]
  rw [hsdef, hβ]
  field_simp
  ring

end OneMode


/-! ## Cameron–Martin identities on a real inner product space -/

section CameronMartin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic identity behind the Cameron–Martin formula:
`‖z − h‖² − ‖z‖² = −2⟪h, z⟫ + ‖h‖²`. -/
theorem norm_sub_sq_sub_norm_sq (z h : H) :
    ‖z - h‖ ^ 2 - ‖z‖ ^ 2 = -2 * inner ℝ h z + ‖h‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm]
  ring

/-- Expansion along a ray: `‖z − t h‖² = ‖z‖² − 2t⟪h, z⟫ + t²‖h‖²`. -/
theorem norm_sub_smul_sq (z h : H) (t : ℝ) :
    ‖z - t • h‖ ^ 2 = ‖z‖ ^ 2 - 2 * t * inner ℝ h z + t ^ 2 * ‖h‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- **Cameron–Martin density ratio.** The shifted Gaussian density equals the centred one times
the weight `exp(⟪h, z⟫ − ‖h‖²/2)`. -/
theorem cameron_martin_density_ratio (z h : H) :
    Real.exp (-‖z - h‖ ^ 2 / 2)
      = Real.exp (inner ℝ h z - ‖h‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
  rw [← Real.exp_add]
  congr 1
  have := norm_sub_sq_sub_norm_sq z h
  linarith

/-- The `√τ`-scaled shift:
`exp(−‖z − √τ b‖²/2) = exp(√τ⟪b, z⟫ − τ‖b‖²/2) · exp(−‖z‖²/2)` for `τ ≥ 0`. -/
theorem cameron_martin_sqrt_shift (z b : H) {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-‖z - Real.sqrt τ • b‖ ^ 2 / 2)
      = Real.exp (Real.sqrt τ * inner ℝ b z - τ * ‖b‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
  rw [cameron_martin_density_ratio, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg τ), mul_pow, Real.sq_sqrt hτ]

end CameronMartin

/-! ## Measure-free Fréchet drift of a pure shift

The pure shift `f ↦ f(x + τ B(x))` produces the drift `Df(x) B(x)` without any reference to a
Gaussian measure.  In particular no Cameron–Martin condition `B(x) ∈ A^{1/2}(H)` is required:
when `B(x) ∉ A^{1/2}(H)` the shifted Gaussian measure is singular with respect to the centred one
(Feldman–Hájek dichotomy), so no density `exp⟨A^{-1/2}B, ·⟩` exists, yet the shift operator still
has the correct first-order term. -/

section Drift

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Fréchet drift of the shift `f(x + τ • B x)`.** The derivative at `τ = 0` is `Df(x)(B x)`.
No hypothesis relating `B` to any covariance operator is needed. -/
theorem frechet_shift_drift (f : E → F) (B : E → E) {x : E} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun τ : ℝ => f (x + τ • B x)) (fderiv ℝ f x (B x)) 0 := by
  have hline : HasDerivAt (fun τ : ℝ => x + τ • B x) (B x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (B x)).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

/-- Difference-quotient form: `τ⁻¹ (f(x + τ B x) − f x) → Df(x)(B x)` as `τ → 0`, `τ ≠ 0`. -/
theorem frechet_shift_drift_tendsto (f : E → F) (B : E → E) {x : E}
    (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun τ : ℝ => τ⁻¹ • (f (x + τ • B x) - f x)) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ f x (B x))) := by
  have h := (frechet_shift_drift f B hf).tendsto_slope
  refine h.congr (fun τ => ?_)
  simp [slope_def_module]

/-- **Generator of the pure shift with vanishing diffusion.** For the operator
`(T_τ f)(x) = f(x + τ B x)` (diffusion coefficient identically zero) the generator at `x` is the
drift `Df(x)(B x)`; no division by a diffusion coefficient occurs. -/
theorem pure_shift_generator (f : E → ℝ) (B : E → E) (hf : Differentiable ℝ f) (x : E) :
    Tendsto (fun τ : ℝ => (f (x + τ • B x) - f x) / τ) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ f x (B x))) := by
  refine (frechet_shift_drift_tendsto f B (hf x)).congr (fun τ => ?_)
  rw [smul_eq_mul, div_eq_inv_mul]

end Drift

/-! ## Root-free diffusion matrices of arbitrary rank -/

section Matrix

variable {X : Type*} {Q d : ℕ}

/-- The root-free diffusion matrix `A(x)ᵢⱼ = ∑_q w_q v_q(x)ᵢ v_q(x)ⱼ`; no square root `A^{1/2}`
is used. -/
def diffusionMatrix (w : Fin Q → ℝ) (v : Fin Q → X → (Fin d → ℝ)) (x : X) (i j : Fin d) : ℝ :=
  ∑ q, w q * v q x i * v q x j

/-- The root-free matrix is symmetric. -/
theorem diffusionMatrix_symm (w : Fin Q → ℝ) (v : Fin Q → X → (Fin d → ℝ)) (x : X)
    (i j : Fin d) : diffusionMatrix w v x i j = diffusionMatrix w v x j i := by
  unfold diffusionMatrix
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The quadratic form of the root-free matrix is a weighted sum of squares. -/
theorem diffusionMatrix_quadForm (w : Fin Q → ℝ) (v : Fin Q → X → (Fin d → ℝ)) (x : X)
    (ξ : Fin d → ℝ) :
    ∑ i, ∑ j, diffusionMatrix w v x i j * ξ i * ξ j = ∑ q, w q * (∑ i, v q x i * ξ i) ^ 2 := by
  unfold diffusionMatrix
  calc ∑ i, ∑ j, (∑ q, w q * v q x i * v q x j) * ξ i * ξ j
      = ∑ i, ∑ j, ∑ q, w q * (v q x i * ξ i) * (v q x j * ξ j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ = ∑ i, ∑ q, ∑ j, w q * (v q x i * ξ i) * (v q x j * ξ j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ q, ∑ i, ∑ j, w q * (v q x i * ξ i) * (v q x j * ξ j) := Finset.sum_comm
    _ = ∑ q, w q * (∑ i, v q x i * ξ i) ^ 2 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

/-- **Positive semidefiniteness at every rank.** For nonnegative weights the root-free matrix is
positive semidefinite, whatever the rank of `A(x)`. -/
theorem diffusionMatrix_posSemidef (w : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q)
    (v : Fin Q → X → (Fin d → ℝ)) (x : X) (ξ : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, diffusionMatrix w v x i j * ξ i * ξ j := by
  rw [diffusionMatrix_quadForm]
  exact Finset.sum_nonneg fun q _ => mul_nonneg (hw q) (sq_nonneg _)

/-- **Rank-one planar matrices are singular.** With a single field in the plane,
`det A(x) = 0` at every point, for every weight and every field. -/
theorem diffusionMatrix_rankOne_det_zero (w : Fin 1 → ℝ) (v : Fin 1 → X → (Fin 2 → ℝ)) (x : X) :
    diffusionMatrix w v x 0 0 * diffusionMatrix w v x 1 1
      - diffusionMatrix w v x 0 1 * diffusionMatrix w v x 1 0 = 0 := by
  simp [diffusionMatrix]
  ring

/-- A concrete nonzero singular instance: `v = e₀` gives `A = diag(1, 0)`. -/
theorem diffusionMatrix_rank_deficient_example :
    let A := diffusionMatrix (Q := 1) (d := 2) (X := Unit) (fun _ => 1)
      (fun _ _ => ![1, 0]) ()
    A 0 0 = 1 ∧ A 1 1 = 0 ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
  simp [diffusionMatrix]

end Matrix

/-! ## Weighted directional second derivatives and the matrix Hessian -/

section Hessian

variable {d Q : ℕ}

/-- Bilinear expansion in the coordinate basis of `Fin d → ℝ`. -/
theorem bilinear_coord_expansion (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (a b : Fin d → ℝ) :
    L a b = ∑ i, ∑ j, a i * b j * L (Pi.single i 1) (Pi.single j 1) := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin d → ℝ) := by
    ext k; simp [Pi.single_apply]
  have hb : b = ∑ j, b j • (Pi.single j 1 : Fin d → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [ha, hb]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Hessian identity.** For any bilinear form `L` (for instance `L = D²f(x)`):
`∑_q w_q L(v_q, v_q) = ∑ᵢⱼ Aᵢⱼ L(eᵢ, eⱼ)`. -/
theorem weighted_directional_eq_matrix_hessian {X : Type*}
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (w : Fin Q → ℝ)
    (v : Fin Q → X → (Fin d → ℝ)) (x : X) :
    ∑ q, w q * L (v q x) (v q x)
      = ∑ i, ∑ j, diffusionMatrix w v x i j * L (Pi.single i 1) (Pi.single j 1) := by
  have hexp : ∀ q, w q * L (v q x) (v q x)
      = ∑ i, ∑ j, w q * (v q x i * v q x j * L (Pi.single i 1) (Pi.single j 1)) := by
    intro q
    rw [bilinear_coord_expansion L, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun q _ => hexp q]
  simp only [diffusionMatrix, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring

end Hessian

/-! ## Symmetric shifts: second-order defect with explicit `O(τ²)` remainder -/

section Shift

/-- Taylor's theorem with Lagrange remainder in `iteratedDeriv` form. -/
theorem taylor_lagrange_iteratedDeriv {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) {x y : ℝ}
    (hxy : x ≠ y) :
    ∃ ξ ∈ Set.uIoo x y, f y = ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x / k.factorial * (y - x) ^ k
      + iteratedDeriv (n + 1) f ξ * (y - x) ^ (n + 1) / (n + 1).factorial := by
  obtain ⟨ξ, hξ, hEq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hxy hf.contDiffOn
  refine ⟨ξ, hξ, ?_⟩
  have hu : UniqueDiffOn ℝ (Set.uIcc x y) := uniqueDiffOn_uIcc hxy
  have hmem : x ∈ Set.uIcc x y := Set.left_mem_uIcc
  rw [taylor_within_apply] at hEq
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (((k.factorial : ℝ))⁻¹ * (y - x) ^ k) • iteratedDerivWithin k f (Set.uIcc x y) x
      = ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x / k.factorial * (y - x) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := by have := Finset.mem_range.mp hk; omega
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by exact_mod_cast hk')) hmem,
      smul_eq_mul]
    ring
  rw [hsum] at hEq
  linarith

/-- **One-dimensional symmetric Taylor estimate.** For `g ∈ C⁴(ℝ)` with `|g⁽⁴⁾| ≤ M` on
`[−|h|, |h|]`: `|½(g h + g(−h)) − g 0 − g''(0) h²/2| ≤ M h⁴/24`. -/
theorem symmetric_taylor_1d (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g) (h M : ℝ)
    (hM : ∀ s, |s| ≤ |h| → |iteratedDeriv 4 g s| ≤ M) :
    |(g h + g (-h)) / 2 - g 0 - iteratedDeriv 2 g 0 * h ^ 2 / 2| ≤ M * h ^ 4 / 24 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hg' : ContDiff ℝ ((3 : ℕ) + 1) g := by norm_num; exact hg
  have hmem : ∀ {y ξ : ℝ}, ξ ∈ Set.uIoo 0 y → |ξ| ≤ |y| := by
    intro y ξ hξ
    have h' := hξ
    simp only [Set.uIoo, Set.mem_Ioo] at h'
    rcases le_total 0 y with hy | hy
    · rw [inf_of_le_left hy, sup_of_le_right hy] at h'
      rw [abs_of_pos h'.1, abs_of_nonneg hy]; exact h'.2.le
    · rw [inf_of_le_right hy, sup_of_le_left hy] at h'
      rw [abs_of_neg h'.2, abs_of_nonpos hy]; linarith [h'.1]
  obtain ⟨ξ₁, hξ₁, e₁⟩ := taylor_lagrange_iteratedDeriv hg' (x := 0) (y := h) hh.symm
  obtain ⟨ξ₂, hξ₂, e₂⟩ :=
    taylor_lagrange_iteratedDeriv hg' (x := 0) (y := -h) (neg_ne_zero.mpr hh).symm
  have b₁ : |iteratedDeriv 4 g ξ₁| ≤ M := hM ξ₁ (hmem hξ₁)
  have b₂ : |iteratedDeriv 4 g ξ₂| ≤ M := hM ξ₂ (by simpa using hmem hξ₂)
  have key : (g h + g (-h)) / 2 - g 0 - iteratedDeriv 2 g 0 * h ^ 2 / 2
      = (iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) * h ^ 4 / 48 := by
    rw [e₁, e₂]
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [key, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4),
    abs_of_pos (by norm_num : (0 : ℝ) < 48)]
  have hab : |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| ≤ M + M :=
    (abs_add_le _ _).trans (add_le_add b₁ b₂)
  have h4 : 0 ≤ h ^ 4 := by positivity
  calc |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| * h ^ 4 / 48
      ≤ (M + M) * h ^ 4 / 48 := by gcongr
    _ = M * h ^ 4 / 24 := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative of a function restricted to the line `s ↦ x + s • v`. -/
theorem hasDerivAt_line (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + s • v) v) s := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  exact ((hf.differentiable (by norm_num)) (x + s • v)).hasFDerivAt.comp_hasDerivAt s hline

/-- The second derivative along the line is the second Fréchet derivative on `(v, v)`. -/
theorem hasDerivAt_line_deriv (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + s • v) v v) s := by
  have hline : HasDerivAt (fun s : ℝ => x + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hL : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v))
      (fderiv ℝ (fderiv ℝ f) (x + s • v) v) s :=
    (hd (x + s • v)).hasFDerivAt.comp_hasDerivAt s hline
  simpa using hL.clm_apply (hasDerivAt_const s v)

/-- `iteratedDeriv 2` of the line restriction at `0` equals `D²f(x)(v, v)`. -/
theorem iteratedDeriv_two_line (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x v : E) :
    iteratedDeriv 2 (fun s : ℝ => f (x + s • v)) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have h1 : deriv (fun s : ℝ => f (x + s • v)) = fun s => fderiv ℝ f (x + s • v) v :=
    funext fun s => (hasDerivAt_line f hf x v s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, (hasDerivAt_line_deriv f hf x v 0).deriv]
  simp

/-- **Symmetric shift defect along one field.** For `f ∈ C⁴(E)`, `τ ≥ 0`, and `M` bounding the
fourth directional derivative along the segment `x + [−√(2τ), √(2τ)] v`:
`|½(f(x + √(2τ) v) + f(x − √(2τ) v)) − f x − τ D²f(x)(v, v)| ≤ M τ²/6`. -/
theorem symmetric_shift_defect (f : E → ℝ) (hf : ContDiff ℝ 4 f) (x v : E) {τ : ℝ} (hτ : 0 ≤ τ)
    (M : ℝ) (hM : ∀ s, |s| ≤ Real.sqrt (2 * τ) →
      |iteratedDeriv 4 (fun s : ℝ => f (x + s • v)) s| ≤ M) :
    |(f (x + Real.sqrt (2 * τ) • v) + f (x - Real.sqrt (2 * τ) • v)) / 2 - f x
        - τ * fderiv ℝ (fderiv ℝ f) x v v| ≤ M * τ ^ 2 / 6 := by
  set h := Real.sqrt (2 * τ) with hh
  set g : ℝ → ℝ := fun s => f (x + s • v) with hgdef
  have hgc : ContDiff ℝ 4 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hsq : h ^ 2 = 2 * τ := Real.sq_sqrt (by linarith)
  have hM' : ∀ s, |s| ≤ |h| → |iteratedDeriv 4 g s| ≤ M := by
    intro s hs; rw [abs_of_nonneg hh0] at hs; exact hM s hs
  have hT := symmetric_taylor_1d g hgc h M hM'
  have hD2 : iteratedDeriv 2 g 0 = fderiv ℝ (fderiv ℝ f) x v v :=
    iteratedDeriv_two_line f (hf.of_le (by norm_num)) x v
  have hg0 : g 0 = f x := by simp [hgdef]
  have hgh : g h = f (x + h • v) := rfl
  have hgm : g (-h) = f (x - h • v) := by simp [hgdef, sub_eq_add_neg, neg_smul]
  rw [hD2, hg0, hgh, hgm] at hT
  have h4 : h ^ 4 = 4 * τ ^ 2 := by
    have : h ^ 4 = (h ^ 2) ^ 2 := by ring
    rw [this, hsq]; ring
  have e1 : fderiv ℝ (fderiv ℝ f) x v v * h ^ 2 / 2 = τ * fderiv ℝ (fderiv ℝ f) x v v := by
    rw [hsq]; ring
  rw [e1, h4] at hT
  linarith [hT]

/-- **Root-free degenerate-rank diffusion defect.** For nonnegative weights `w_q`, fields `v_q`,
`f ∈ C⁴(E)` and bounds `M_q` on the fourth directional derivatives along the segments, the
root-free shift step `∑_q w_q · ½(f(x + √(2τ) v_q) + f(x − √(2τ) v_q))` reproduces
`f x + τ ∑_q w_q D²f(x)(v_q, v_q)` up to `τ²/6 · ∑_q w_q M_q`. -/
theorem degenerate_rank_rootfree_diffusion_defect {Q : ℕ} (f : E → ℝ) (hf : ContDiff ℝ 4 f)
    (w : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q) (v : Fin Q → E) (x : E) {τ : ℝ} (hτ : 0 ≤ τ)
    (M : Fin Q → ℝ) (hM : ∀ q s, |s| ≤ Real.sqrt (2 * τ) →
      |iteratedDeriv 4 (fun s : ℝ => f (x + s • v q)) s| ≤ M q) :
    |∑ q, w q * ((f (x + Real.sqrt (2 * τ) • v q) + f (x - Real.sqrt (2 * τ) • v q)) / 2 - f x)
        - τ * ∑ q, w q * fderiv ℝ (fderiv ℝ f) x (v q) (v q)|
      ≤ τ ^ 2 / 6 * ∑ q, w q * M q := by
  have hsplit :
      ∑ q, w q * ((f (x + Real.sqrt (2 * τ) • v q) + f (x - Real.sqrt (2 * τ) • v q)) / 2 - f x)
        - τ * ∑ q, w q * fderiv ℝ (fderiv ℝ f) x (v q) (v q)
      = ∑ q, w q * ((f (x + Real.sqrt (2 * τ) • v q) + f (x - Real.sqrt (2 * τ) • v q)) / 2
          - f x - τ * fderiv ℝ (fderiv ℝ f) x (v q) (v q)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  rw [hsplit, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul, abs_of_nonneg (hw q)]
  calc w q * |(f (x + Real.sqrt (2 * τ) • v q) + f (x - Real.sqrt (2 * τ) • v q)) / 2 - f x
          - τ * fderiv ℝ (fderiv ℝ f) x (v q) (v q)|
      ≤ w q * (M q * τ ^ 2 / 6) :=
        mul_le_mul_of_nonneg_left (symmetric_shift_defect f hf x (v q) hτ (M q) (hM q)) (hw q)
    _ = τ ^ 2 / 6 * (w q * M q) := by ring

/-- **Matrix form on `ℝᵈ`.** With `E = Fin d → ℝ` the defect is measured against the root-free
matrix operator `∑ᵢⱼ Aᵢⱼ(x) ∂ᵢ∂ⱼ f(x)`. -/
theorem degenerate_rank_rootfree_matrix_defect {Q d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (hf : ContDiff ℝ 4 f) (w : Fin Q → ℝ) (hw : ∀ q, 0 ≤ w q)
    (v : Fin Q → (Fin d → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (M : Fin Q → ℝ)
    (hM : ∀ q s, |s| ≤ Real.sqrt (2 * τ) →
      |iteratedDeriv 4 (fun s : ℝ => f (x + s • v q x)) s| ≤ M q) :
    |∑ q, w q * ((f (x + Real.sqrt (2 * τ) • v q x) + f (x - Real.sqrt (2 * τ) • v q x)) / 2 - f x)
        - τ * ∑ i, ∑ j, diffusionMatrix w v x i j
            * fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)|
      ≤ τ ^ 2 / 6 * ∑ q, w q * M q := by
  rw [← weighted_directional_eq_matrix_hessian]
  exact degenerate_rank_rootfree_diffusion_defect f hf w hw (fun q => v q x) x hτ M hM

/-- **Singular planar diffusion.** In the plane with one field `v(x)` the root-free matrix
satisfies `det A(x) = 0`, and the root-free shift step still approximates
`f + τ ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ f` with defect at most `w M τ²/6`. -/
theorem singular_planar_diffusion_defect (f : (Fin 2 → ℝ) → ℝ) (hf : ContDiff ℝ 4 f)
    (w : Fin 1 → ℝ) (hw : ∀ q, 0 ≤ w q) (v : Fin 1 → (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (M : Fin 1 → ℝ)
    (hM : ∀ q s, |s| ≤ Real.sqrt (2 * τ) →
      |iteratedDeriv 4 (fun s : ℝ => f (x + s • v q x)) s| ≤ M q) :
    diffusionMatrix w v x 0 0 * diffusionMatrix w v x 1 1
        - diffusionMatrix w v x 0 1 * diffusionMatrix w v x 1 0 = 0
      ∧ |∑ q, w q * ((f (x + Real.sqrt (2 * τ) • v q x) + f (x - Real.sqrt (2 * τ) • v q x)) / 2
            - f x)
          - τ * ∑ i, ∑ j, diffusionMatrix w v x i j
              * fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)|
        ≤ τ ^ 2 / 6 * ∑ q, w q * M q :=
  ⟨diffusionMatrix_rankOne_det_zero w v x,
    degenerate_rank_rootfree_matrix_defect f hf w hw v x hτ M hM⟩

end Shift

end ChernoffProductNotes.GaussianShift
