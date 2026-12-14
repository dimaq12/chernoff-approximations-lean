import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Jacobi–Anger–Chebyshev contractions, mod-four sign periodicity, and quasi-Feynman
# contractions for Schrödinger-type Chernoff functions

This file collects operator-theoretic estimates that underlie quasi-Feynman (Chernoff-type)
approximations of Schrödinger groups `e^{-itA}`. All operator statements are formulated in a
unital C⋆-algebra `A` over `ℂ`; the guiding instance is the algebra of bounded operators on a
complex Hilbert space. The continuous functional calculus (`cfc`) is used only for norm bounds;
the operators themselves are polynomials (or a single inverse in the Cayley case).

## Main results

1. **Mod-four sign periodicity.** For `f(z) = cos z + sin z` and every `m : ℕ`, `r < 4`,
   `f^{(4m+r)}(0) = σ(r)` with `σ = (+1, +1, −1, −1)`
   (`iteratedDeriv_cosAddSin_four_mul_add_zero`), equivalently
   `f^{(n)}(0) = √2 cos(nπ/2 − π/4)` (phase-shift representation
   `iteratedDeriv_cosAddSin_zero_eq_shifted_cos`). The Taylor series of `f` has coefficients
   `σ(n)/n!` (`hasSum_cosAddSin`), and for every degree `4m` its Taylor polynomial is a sum of
   `m` blocks `x^{4j}/(4j)! + x^{4j+1}/(4j+1)! − x^{4j+2}/(4j+2)! − x^{4j+3}/(4j+3)!`
   (`taylor_cosAddSin_four_mul_eq_sum_blocks`), which converge to `f`
   (`tendsto_sum_modFourBlock`). No case distinction on the degree is needed.
2. **Bessel functions and Jacobi–Anger partial sums.** The integral (Bessel) representation
   `J_k(t) = (1/π) ∫₀^π cos(kθ − t sin θ) dθ` satisfies `|J_k(t)| ≤ 1` and
   `J_{−k}(t) = (−1)^k J_k(t)`. For a self-adjoint `S` with spectrum in `[−1, 1]`, every
   Chebyshev polynomial satisfies `‖T_k(S)‖ ≤ 1`, the Jacobi–Anger terms
   `i^k J_k(t) T_{|k|}(S)` are symmetric under `k ↦ −k`, and the partial sums
   `∑_{k=−N}^{N} i^k J_k(t) T_{|k|}(S)` have norm at most `2N + 1`. In contrast, the absolute
   Taylor majorant of `(e^{ia})^n` grows like `e^{n|a|}`.
3. **Smolyanov's fourth-order polynomial.** For `w = x − 1`, the fourth Taylor polynomial
   `P₄(x)` of `e^{iw}` satisfies the exact identity `|P₄(x)|² = 1 − w⁶(8 − w²)/576`
   (`smolyanov_P4_modulus_identity`), whence `‖P₄(S)ⁿ‖ ≤ 1` for self-adjoint contractions `S`
   (`smolyanov_P4_pow_contraction`) and `‖e^{i(S−1)} − P₄(S)‖ ≤ δ⁵/100` when the spectrum lies
   within `δ ≤ 1` of `1`.
4. **Schrödinger propagators.** Exponentials `exp(iD)` of self-adjoint `D` are unitary and act
   isometrically. For any symbol `r` with `r(u) → 1` as `u → ∞` and every `n ≥ 1`, the defect
   `|r(u)ⁿ − e^{−inu}|` comes arbitrarily close to `2` at arbitrarily high frequencies `u`
   (here `u = τλ` is the frequency measured in units of the time step `τ = t/n`, so that the
   exact propagator has phase `e^{−itλ} = e^{−inu}`): Chernoff approximations of Schrödinger
   groups never converge in operator norm on an unbounded spectrum.
5. **Mehler-type operators.** The quadratic and cubic one-integral Mehler operators
   `Φ₂(M) = −i + (2 + i)M − M²` and
   `Φ₃(M) = 1 + i(M − 1) − ½(M − 1)² − (i/6)(M − 1)³` are contractions whenever
   `σ(M) ⊆ [0, 1]`. Since `M_τ − 1 = −τL + O(τ²)`, the higher powers of `M_τ − 1` do not raise
   the order in `τ`: as a Chernoff function, `Φ₃` is tangent to `e^{−iτL}` to first order only;
   the cubic correction serves contractivity, not accuracy.
6. **Second-order contractive Cayley–Schrödinger operator.** The Cayley transform
   (the `(1,1)` Padé approximant of `e^{−ix}`)
   `Φ(τ) = (1 − iτA/2)(1 + iτA/2)⁻¹` of a self-adjoint `A` satisfies `‖Φ(τ)‖ ≤ 1` and
   `‖Φ(τ) − e^{−iτA}‖ ≤ 2(|τ|‖A‖)³`; at the symbol level
   `|(1 − ix/2)/(1 + ix/2)| = 1` and `|(1 − ix/2)/(1 + ix/2) − e^{−ix}| ≤ |x|³/12 + |x|⁴/6` for
   `|x| ≤ 1`, with the sharp leading constant `1/12`. We also include the logarithmic generator
   correction and the multiplicative Richardson combination `2F(τ/2)² − F(τ)`, both second order.

## References

* O. G. Smolyanov, A. G. Tokarev, A. Truman, *Hamiltonian Feynman path integrals via the
  Chernoff formula*, J. Math. Phys. 43 (2002), 5161–5171.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944 (integral representation of `J_k` and the Jacobi–Anger expansion).
* F. G. Mehler, *Ueber die Entwicklung einer Function von beliebig vielen Variablen nach
  Laplaceschen Functionen höherer Ordnung*, J. Reine Angew. Math. 66 (1866), 161–176.
* I. D. Remizov, *Quasi-Feynman formulas — a method of obtaining the evolution operator for the
  Schrödinger equation*, J. Funct. Anal. 270 (2016), 4540–4557.
* I. D. Remizov, *Formulas that represent Cauchy problem solution for momentum and position
  Schrödinger equation*, Potential Anal. 52 (2020), 339–370.
-/

open Polynomial Filter Topology

namespace ChernoffProductNotes.JacobiAnger

/-! ## 1. Mod-four sign periodicity of the Taylor coefficients of `cos z + sin z` -/

/-- The function `x ↦ cos x + sin x`. -/
noncomputable def cosAddSin : ℝ → ℝ := fun x => Real.cos x + Real.sin x

/-- The mod-four sign pattern `(+1, +1, −1, −1)`. -/
def modFourSign (n : ℕ) : ℝ :=
  if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1

theorem modFourSign_add_two (n : ℕ) : modFourSign (n + 2) = -modFourSign n := by
  unfold modFourSign
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h2 : (n + 2) % 4 = (n % 4 + 2) % 4 := by omega
  interval_cases hn : n % 4 <;> simp_all

theorem modFourSign_add_four (n : ℕ) : modFourSign (n + 4) = modFourSign n := by
  rw [show n + 4 = n + 2 + 2 by ring, modFourSign_add_two, modFourSign_add_two, neg_neg]

theorem modFourSign_four_mul_add (m r : ℕ) : modFourSign (4 * m + r) = modFourSign r := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 4 * (m + 1) + r = 4 * m + r + 4 by ring, modFourSign_add_four, ih]

theorem modFourSign_two_mul (k : ℕ) : modFourSign (2 * k) = (-1) ^ k := by
  induction k with
  | zero => simp [modFourSign]
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, modFourSign_add_two, ih, pow_succ]; ring

theorem modFourSign_two_mul_add_one (k : ℕ) : modFourSign (2 * k + 1) = (-1) ^ k := by
  induction k with
  | zero => simp [modFourSign]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, modFourSign_add_two, ih, pow_succ]; ring

theorem deriv_cosAddSin : deriv cosAddSin = fun x => Real.cos x - Real.sin x := by
  funext x
  rw [show Real.cos x - Real.sin x = -Real.sin x + Real.cos x by ring]
  exact ((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).deriv

theorem deriv_cos_sub_sin : deriv (fun x => Real.cos x - Real.sin x) = fun x => -cosAddSin x := by
  funext x
  rw [show -cosAddSin x = -Real.sin x - Real.cos x by unfold cosAddSin; ring]
  exact ((Real.hasDerivAt_cos x).sub (Real.hasDerivAt_sin x)).deriv

theorem deriv_neg_cosAddSin : deriv (fun x => -cosAddSin x) = fun x => -(Real.cos x - Real.sin x) := by
  funext x
  rw [show -(Real.cos x - Real.sin x) = -(-Real.sin x + Real.cos x) by ring]
  exact ((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).neg.deriv

theorem deriv_neg_cos_sub_sin :
    deriv (fun x => -(Real.cos x - Real.sin x)) = cosAddSin := by
  funext x
  rw [show cosAddSin x = -(-Real.sin x - Real.cos x) by unfold cosAddSin; ring]
  exact ((Real.hasDerivAt_cos x).sub (Real.hasDerivAt_sin x)).neg.deriv

theorem iterate_deriv_four_cosAddSin : deriv^[4] cosAddSin = cosAddSin := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [deriv_cosAddSin, deriv_cos_sub_sin, deriv_neg_cosAddSin, deriv_neg_cos_sub_sin]

theorem iteratedDeriv_cosAddSin_four_mul_add (m r : ℕ) :
    iteratedDeriv (4 * m + r) cosAddSin = iteratedDeriv r cosAddSin := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, add_comm, Function.iterate_add_apply,
    Function.iterate_mul, Function.iterate_fixed iterate_deriv_four_cosAddSin]

theorem iteratedDeriv_cosAddSin_zero_lt_four (r : ℕ) (hr : r < 4) :
    iteratedDeriv r cosAddSin 0 = modFourSign r := by
  rw [iteratedDeriv_eq_iterate]
  interval_cases r
  · simp [modFourSign, cosAddSin]
  · simp [modFourSign, deriv_cosAddSin]
  · simp [modFourSign, deriv_cosAddSin]
  · simp [modFourSign, deriv_cosAddSin, deriv_cos_sub_sin]

theorem iteratedDeriv_cosAddSin_zero (n : ℕ) :
    iteratedDeriv n cosAddSin 0 = modFourSign n := by
  have h := Nat.div_add_mod n 4
  rw [← h, iteratedDeriv_cosAddSin_four_mul_add, modFourSign_four_mul_add]
  exact iteratedDeriv_cosAddSin_zero_lt_four _ (Nat.mod_lt _ (by norm_num))

theorem hasSum_cosAddSin (x : ℝ) :
    HasSum (fun n : ℕ => modFourSign n * x ^ n / (n.factorial : ℝ)) (cosAddSin x) := by
  unfold cosAddSin
  refine HasSum.even_add_odd ?_ ?_
  · simpa [modFourSign_two_mul] using Real.hasSum_cos x
  · simpa [modFourSign_two_mul_add_one] using Real.hasSum_sin x

theorem cosAddSin_eq_sqrt_two_mul_cos (x : ℝ) :
    cosAddSin x = Real.sqrt 2 * Real.cos (x - Real.pi / 4) := by
  unfold cosAddSin
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(Real.cos x + Real.sin x) / 2) * h

theorem modFourSign_eq_sqrt_two_mul_cos (n : ℕ) :
    modFourSign n = Real.sqrt 2 * Real.cos (n * Real.pi / 2 - Real.pi / 4) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn : ((4 * q + r : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4
      = (r : ℝ) * Real.pi / 2 - Real.pi / 4 + ((q : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  have hmod : (4 * q + r) % 4 = r := by omega
  rw [hn, Real.cos_add_int_mul_two_pi]
  unfold modFourSign
  rw [hmod]
  interval_cases r
  · simp only [Nat.cast_zero, zero_mul, zero_div, zero_sub, Real.cos_neg, Real.cos_pi_div_four]
    norm_num; linarith
  · simp only [Nat.cast_one, one_mul]
    rw [show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    norm_num; linarith
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4 = Real.pi - Real.pi / 4 by push_cast; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    norm_num; linarith
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 2 - Real.pi / 4 = Real.pi / 4 + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_pi_div_four]
    norm_num; linarith

/-- The coefficient of `z^{4m+r}` in the Taylor series of `cos z + sin z` (up to `1/(4m+r)!`):
`f^{(4m+r)}(0) = σ(r)` for every `m`, with the sign pattern `σ = (+1, +1, −1, −1)`. -/
theorem iteratedDeriv_cosAddSin_four_mul_add_zero (m r : ℕ) (hr : r < 4) :
    iteratedDeriv (4 * m + r) (fun x => Real.cos x + Real.sin x) 0 = modFourSign r := by
  change iteratedDeriv (4 * m + r) cosAddSin 0 = modFourSign r
  rw [iteratedDeriv_cosAddSin_four_mul_add]
  exact iteratedDeriv_cosAddSin_zero_lt_four r hr

/-- Explicit signs: `f^{(4m)}(0) = 1`, `f^{(4m+1)}(0) = 1`, `f^{(4m+2)}(0) = −1`,
`f^{(4m+3)}(0) = −1` for `f = cos + sin` and every `m : ℕ`. -/
theorem iteratedDeriv_cosAddSin_sign_pattern (m : ℕ) :
    iteratedDeriv (4 * m) (fun x => Real.cos x + Real.sin x) 0 = 1 ∧
      iteratedDeriv (4 * m + 1) (fun x => Real.cos x + Real.sin x) 0 = 1 ∧
      iteratedDeriv (4 * m + 2) (fun x => Real.cos x + Real.sin x) 0 = -1 ∧
      iteratedDeriv (4 * m + 3) (fun x => Real.cos x + Real.sin x) 0 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := iteratedDeriv_cosAddSin_four_mul_add_zero m 0 (by norm_num)
    rw [add_zero] at h
    rw [h]; simp [modFourSign]
  · rw [iteratedDeriv_cosAddSin_four_mul_add_zero m 1 (by norm_num)]; simp [modFourSign]
  · rw [iteratedDeriv_cosAddSin_four_mul_add_zero m 2 (by norm_num)]; simp [modFourSign]
  · rw [iteratedDeriv_cosAddSin_four_mul_add_zero m 3 (by norm_num)]; simp [modFourSign]

/-- Phase-shift form of the coefficients: `f^{(n)}(0) = √2 cos(nπ/2 − π/4)`. -/
theorem iteratedDeriv_cosAddSin_zero_eq_shifted_cos (n : ℕ) :
    iteratedDeriv n (fun x => Real.cos x + Real.sin x) 0
      = Real.sqrt 2 * Real.cos (n * Real.pi / 2 - Real.pi / 4) := by
  change iteratedDeriv n cosAddSin 0 = _
  rw [iteratedDeriv_cosAddSin_zero, modFourSign_eq_sqrt_two_mul_cos]

/-- The block of four consecutive Taylor terms of `cos x + sin x` starting at degree `4j`. -/
noncomputable def modFourBlock (x : ℝ) (j : ℕ) : ℝ :=
  x ^ (4 * j) / ((4 * j).factorial : ℝ) + x ^ (4 * j + 1) / ((4 * j + 1).factorial : ℝ)
    - x ^ (4 * j + 2) / ((4 * j + 2).factorial : ℝ) - x ^ (4 * j + 3) / ((4 * j + 3).factorial : ℝ)

/-- **Degree-`4m` representation.** For every `m`, the Taylor polynomial of `cos x + sin x` with
`4m` terms is the sum of `m` sign blocks `(+, +, −, −)`. -/
theorem taylor_cosAddSin_four_mul_eq_sum_blocks (m : ℕ) (x : ℝ) :
    ∑ n ∈ Finset.range (4 * m), modFourSign n * x ^ n / (n.factorial : ℝ)
      = ∑ j ∈ Finset.range m, modFourBlock x j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 3 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      show 4 * m + 3 = 4 * m + 3 by rfl, modFourSign_four_mul_add m 1,
      modFourSign_four_mul_add m 2, modFourSign_four_mul_add m 3]
    have h0 : modFourSign (4 * m) = 1 := by simp [modFourSign]
    rw [h0]
    simp only [modFourBlock, modFourSign]
    norm_num
    ring

/-- The block sums converge to `cos x + sin x`. -/
theorem tendsto_sum_modFourBlock (x : ℝ) :
    Tendsto (fun m => ∑ j ∈ Finset.range m, modFourBlock x j) atTop
      (𝓝 (Real.cos x + Real.sin x)) := by
  have h := (hasSum_cosAddSin x).tendsto_sum_nat
  have h4 : Tendsto (fun m : ℕ => 4 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => show id m ≤ 4 * m by simp only [id]; omega) tendsto_id
  have := h.comp h4
  simp only [Function.comp_def, taylor_cosAddSin_four_mul_eq_sum_blocks] at this
  exact this

/-! ## 2. Taylor majorants, Chebyshev contractions, Bessel functions, Jacobi–Anger sums -/

theorem norm_I_mul_ofReal (a : ℝ) : ‖Complex.I * (a : ℂ)‖ = |a| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The absolute Taylor majorant of `e^{i a}` equals `e^{|a|}`. -/
theorem naive_taylor_majorant (a : ℝ) :
    ∑' k : ℕ, ‖Complex.I * (a : ℂ)‖ ^ k / (k.factorial : ℝ) = Real.exp |a| := by
  rw [norm_I_mul_ofReal, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [div_eq_inv_mul, smul_eq_mul]

/-- The `n`-fold naive majorant is `e^{n|a|}`. -/
theorem naive_taylor_explosion (a : ℝ) (n : ℕ) :
    (∑' k : ℕ, ‖Complex.I * (a : ℂ)‖ ^ k / (k.factorial : ℝ)) ^ n = Real.exp (n * |a|) := by
  rw [naive_taylor_majorant, ← Real.exp_nat_mul]

/-- For `a ≠ 0` the naive majorant of `(e^{i a})ⁿ` explodes. -/
theorem naive_taylor_explosion_tendsto {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => (∑' k : ℕ, ‖Complex.I * (a : ℂ)‖ ^ k / (k.factorial : ℝ)) ^ n)
      atTop atTop := by
  simp_rw [naive_taylor_explosion]
  exact Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr ha))

/-! ### Chebyshev polynomials on `[-1, 1]` -/

theorem abs_chebyshevT_eval_le_one (k : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |(Chebyshev.T ℝ k).eval x| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [← Real.cos_arccos h1 h2, Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

theorem norm_chebyshevT_complex_eval_le_one (k : ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    ‖(Chebyshev.T ℂ k).eval (x : ℂ)‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hx' : (x : ℂ) = Complex.cos (Real.arccos x : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_arccos h1 h2]
  rw [hx', Chebyshev.T_complex_cos]
  have hcast : (k : ℂ) * (Real.arccos x : ℂ) = ((k * Real.arccos x : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- Spectral points of a self-adjoint element with spectral radius `≤ 1` are reals in `[-1, 1]`. -/
theorem spectrum_real_abs_le {S : A} (hS : IsSelfAdjoint S)
    (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) {z : ℂ} (hz : z ∈ spectrum ℂ S) :
    z = (z.re : ℂ) ∧ |z.re| ≤ 1 := by
  refine ⟨hS.mem_spectrum_eq_re hz, ?_⟩
  have h' : ‖(z.re : ℂ)‖ ≤ 1 := by rw [← hS.mem_spectrum_eq_re hz]; exact hspec z hz
  rwa [Complex.norm_real, Real.norm_eq_abs] at h'

/-- `‖T_k(S)‖ ≤ 1` via the continuous functional calculus. -/
theorem norm_cfc_chebyshevT_le_one {S : A} (hS : IsSelfAdjoint S)
    (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) (k : ℤ) :
    ‖cfc (fun z : ℂ => (Chebyshev.T ℂ k).eval z) S‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one (fun z hz => ?_)
  obtain ⟨hz1, hz2⟩ := spectrum_real_abs_le hS hspec hz
  rw [hz1]
  exact norm_chebyshevT_complex_eval_le_one k hz2

/-- The functional-calculus Chebyshev operator is the plain polynomial evaluation. -/
theorem cfc_chebyshevT_eq_aeval {S : A} (hS : IsSelfAdjoint S) (k : ℤ) :
    cfc (fun z : ℂ => (Chebyshev.T ℂ k).eval z) S = aeval S (Chebyshev.T ℂ k) :=
  cfc_polynomial (Chebyshev.T ℂ k) S hS.isStarNormal

/-- **Chebyshev contraction:** `‖T_k(S)‖ ≤ 1` for the polynomial evaluation `T_k(S)` of a
self-adjoint `S` with spectrum in `[−1, 1]`. -/
theorem norm_aeval_chebyshevT_le_one {S : A} (hS : IsSelfAdjoint S)
    (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) (k : ℤ) :
    ‖aeval S (Chebyshev.T ℂ k)‖ ≤ 1 := by
  rw [← cfc_chebyshevT_eq_aeval hS k]
  exact norm_cfc_chebyshevT_le_one hS hspec k

/-- **Taylor majorant explosion versus Chebyshev contraction.** The naive majorant of
`(e^{ia})ⁿ` diverges, while every Chebyshev operator polynomial `T_k(S)` is a contraction. -/
theorem taylor_majorant_explosion_vs_chebyshev_contraction {a : ℝ} (ha : a ≠ 0) {S : A}
    (hS : IsSelfAdjoint S) (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ => (∑' k : ℕ, ‖Complex.I * (a : ℂ)‖ ^ k / (k.factorial : ℝ)) ^ n)
        atTop atTop ∧
      ∀ k : ℤ, ‖aeval S (Chebyshev.T ℂ k)‖ ≤ 1 :=
  ⟨naive_taylor_explosion_tendsto ha, norm_aeval_chebyshevT_le_one hS hspec⟩

end CStar

/-! ### The integral Bessel function -/

/-- Bessel's integral `J_k(t) = (1/π) ∫₀^π cos(kθ − t sin θ) dθ` (Watson, §2.2). -/
noncomputable def besselJ (k : ℤ) (t : ℝ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (k * θ - t * Real.sin θ)

/-- `|J_k(t)| ≤ 1`. -/
theorem abs_besselJ_le_one (k : ℤ) (t : ℝ) : |besselJ k t| ≤ 1 := by
  unfold besselJ
  have hπ := Real.pi_pos
  have hI : ‖∫ θ in (0 : ℝ)..Real.pi, Real.cos (k * θ - t * Real.sin θ)‖ ≤ 1 * |Real.pi - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun θ _ => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hπ, one_mul] at hI
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  calc 1 / Real.pi * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (k * θ - t * Real.sin θ)|
      ≤ 1 / Real.pi * Real.pi := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 1 := by field_simp

/-- `J_{−k}(t) = (−1)^k J_k(t)`, via the substitution `θ ↦ π − θ`. -/
theorem besselJ_neg (k : ℤ) (t : ℝ) : besselJ (-k) t = (-1) ^ k * besselJ k t := by
  unfold besselJ
  have h1 : (∫ θ in (0 : ℝ)..Real.pi, Real.cos (((-k : ℤ) : ℝ) * θ - t * Real.sin θ))
      = ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((-k : ℤ) : ℝ) * (Real.pi - θ)
          - t * Real.sin (Real.pi - θ)) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun θ => Real.cos (((-k : ℤ) : ℝ) * θ - t * Real.sin θ)) Real.pi]
    simp
  have h2 : ∀ θ : ℝ, Real.cos (((-k : ℤ) : ℝ) * (Real.pi - θ) - t * Real.sin (Real.pi - θ))
      = (-1) ^ k * Real.cos (k * θ - t * Real.sin θ) := by
    intro θ
    rw [Real.sin_pi_sub, ← Real.cos_int_mul_pi_sub]
    rw [← Real.cos_neg]
    congr 1
    push_cast; ring
  rw [h1]
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul]
  ring

/-! ### Jacobi–Anger partial sums of Chebyshev operator polynomials -/

section JacobiAnger

variable {A : Type*} [CStarAlgebra A]

/-- The `k`-th Jacobi–Anger term `i^k J_k(t) T_{|k|}(S)`. -/
noncomputable def jacobiAngerTerm (t : ℝ) (S : A) (k : ℤ) : A :=
  (Complex.I ^ k * (besselJ k t : ℂ)) • aeval S (Chebyshev.T ℂ |k|)

/-- The symmetric Jacobi–Anger partial sum `∑_{k=−N}^{N} i^k J_k(t) T_{|k|}(S)`. -/
noncomputable def jacobiAngerPartialSum (N : ℕ) (t : ℝ) (S : A) : A :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, jacobiAngerTerm t S k

/-- Each Jacobi–Anger term is a contraction. -/
theorem norm_jacobiAngerTerm_le {S : A} (hS : IsSelfAdjoint S)
    (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) (t : ℝ) (k : ℤ) :
    ‖jacobiAngerTerm t S k‖ ≤ 1 := by
  unfold jacobiAngerTerm
  rw [norm_smul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  calc |besselJ k t| * ‖aeval S (Chebyshev.T ℂ |k|)‖ ≤ 1 * 1 :=
        mul_le_mul (abs_besselJ_le_one k t) (norm_aeval_chebyshevT_le_one hS hspec _)
          (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `‖∑_{k=−N}^{N} i^k J_k(t) T_{|k|}(S)‖ ≤ 2N + 1`. -/
theorem norm_jacobiAngerPartialSum_le {S : A} (hS : IsSelfAdjoint S)
    (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) (N : ℕ) (t : ℝ) :
    ‖jacobiAngerPartialSum N t S‖ ≤ 2 * N + 1 := by
  unfold jacobiAngerPartialSum
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun k _ => norm_jacobiAngerTerm_le hS hspec t k)).trans ?_
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [this]; push_cast; ring_nf; rfl

/-- Symmetry of the Jacobi–Anger terms: `i^{−k} J_{−k}(t) = i^k J_k(t)`, so the terms for
`k` and `−k` coincide. -/
theorem jacobiAngerTerm_neg (t : ℝ) (S : A) (k : ℤ) :
    jacobiAngerTerm t S (-k) = jacobiAngerTerm t S k := by
  unfold jacobiAngerTerm
  rw [abs_neg, besselJ_neg]
  congr 1
  have hI : Complex.I ^ (-k) * (-1 : ℂ) ^ k = Complex.I ^ k := by
    have h1 : (-1 : ℂ) ^ k = Complex.I ^ (2 * k) := by
      rw [zpow_mul, show Complex.I ^ (2 : ℤ) = -1 by rw [zpow_two, Complex.I_mul_I]]
    rw [h1, ← zpow_add₀ Complex.I_ne_zero]
    ring_nf
  push_cast
  rw [← hI]; ring

end JacobiAnger

/-! ## 3. Smolyanov's fourth-order polynomial `P₄` -/

/-- `P₄` as a function, `w = z − 1`. -/
noncomputable def smolyanovP4Fun (z : ℂ) : ℂ :=
  1 + Complex.I * (z - 1) - (z - 1) ^ 2 / 2 - Complex.I * (z - 1) ^ 3 / 6 + (z - 1) ^ 4 / 24

/-- `P₄` as a polynomial with complex coefficients. -/
noncomputable def smolyanovP4Poly : ℂ[X] :=
  1 + C Complex.I * (X - 1) - C (1 / 2) * (X - 1) ^ 2 - C (Complex.I / 6) * (X - 1) ^ 3
    + C (1 / 24) * (X - 1) ^ 4

theorem eval_smolyanovP4Poly (z : ℂ) : smolyanovP4Poly.eval z = smolyanovP4Fun z := by
  simp only [smolyanovP4Poly, smolyanovP4Fun, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_pow]
  ring

/-- Modulus of the general real-axis Smolyanov polynomial with free `c₄ = c`. -/
theorem smolyanov_quartic_modulus_general (c u : ℝ) :
    (1 - u ^ 2 / 2 + c * u ^ 4) ^ 2 + (-u + u ^ 3 / 6) ^ 2
      = 1 - u ^ 4 * (1 / 12 - 2 * c) - u ^ 6 * (c - 1 / 36) + c ^ 2 * u ^ 8 := by
  ring

/-- **Modulus identity for `P₄`.** With the quartic coefficient `c₄ = 1/24` the quartic term of
the modulus vanishes and `|P₄|² = 1 − u⁶(8 − u²)/576` on the real axis (`u = x − 1`). -/
theorem smolyanov_P4_modulus_identity (u : ℝ) :
    (1 - u ^ 2 / 2 + u ^ 4 / 24) ^ 2 + (-u + u ^ 3 / 6) ^ 2 = 1 - u ^ 6 / 576 * (8 - u ^ 2) := by
  ring

/-- For `c₄ > 1/24` the polynomial is not contractive near `u = 0`: the quartic coefficient of the
modulus is positive. -/
theorem smolyanov_quartic_coeff_pos_of_gt {c : ℝ} (hc : 1 / 24 < c) : 0 < -(1 / 12 - 2 * c) := by
  linarith

theorem smolyanovP4Fun_ofReal (x : ℝ) :
    smolyanovP4Fun (x : ℂ) = ((1 - (x - 1) ^ 2 / 2 + (x - 1) ^ 4 / 24 : ℝ) : ℂ)
      + ((x - 1 - (x - 1) ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
  simp only [smolyanovP4Fun]
  push_cast
  ring

/-- Exact modulus of `P₄` on the real axis: `|P₄(x)|² = 1 − (x−1)⁶ (8 − (x−1)²)/576`. -/
theorem normSq_smolyanovP4Fun_ofReal (x : ℝ) :
    ‖smolyanovP4Fun (x : ℂ)‖ ^ 2 = 1 - (x - 1) ^ 6 * (8 - (x - 1) ^ 2) / 576 := by
  rw [Complex.sq_norm, smolyanovP4Fun_ofReal, Complex.normSq_add_mul_I]
  ring

theorem norm_smolyanovP4Fun_le_one {x : ℝ} (hx : (x - 1) ^ 2 ≤ 8) : ‖smolyanovP4Fun (x : ℂ)‖ ≤ 1 := by
  have h := normSq_smolyanovP4Fun_ofReal x
  have hnn : 0 ≤ (x - 1) ^ 6 * (8 - (x - 1) ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  have hsq : ‖smolyanovP4Fun (x : ℂ)‖ ^ 2 ≤ 1 := by
    rw [h]; linarith [div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 576)]
  nlinarith [norm_nonneg (smolyanovP4Fun (x : ℂ))]

theorem norm_smolyanovP4Fun_le_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : ‖smolyanovP4Fun (x : ℂ)‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  exact norm_smolyanovP4Fun_le_one (by nlinarith)

/-- Strict contraction away from `x = 1`. -/
theorem norm_smolyanovP4Fun_lt_one {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x < 1) : ‖smolyanovP4Fun (x : ℂ)‖ < 1 := by
  have h := normSq_smolyanovP4Fun_ofReal x
  have hw : 0 < (x - 1) ^ 6 := by
    have : x - 1 ≠ 0 := by linarith
    positivity
  have h8 : 0 < 8 - (x - 1) ^ 2 := by nlinarith
  have hsq : ‖smolyanovP4Fun (x : ℂ)‖ ^ 2 < 1 := by
    rw [h]
    have := mul_pos hw h8
    linarith [div_pos this (by norm_num : (0 : ℝ) < 576)]
  nlinarith [norm_nonneg (smolyanovP4Fun (x : ℂ))]

/-- **Fourth-order tangency** of `P₄` to `e^{i w}`. -/
theorem smolyanovP4Fun_taylor_tangency {w : ℝ} (hw : |w| ≤ 1) :
    ‖Complex.exp (Complex.I * w) - smolyanovP4Fun (1 + w)‖ ≤ |w| ^ 5 / 100 := by
  have hx : ‖Complex.I * (w : ℂ)‖ ≤ 1 := by rw [norm_I_mul_ofReal]; exact hw
  have h := Complex.exp_bound hx (n := 5) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 5, (Complex.I * (w : ℂ)) ^ m / (m.factorial : ℂ)
      = smolyanovP4Fun (1 + w) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, smolyanovP4Fun]
    norm_num [Nat.factorial]
    linear_combination ((w : ℂ) ^ 2 / 2 + Complex.I * (w : ℂ) ^ 3 / 6
      + (Complex.I ^ 2 - 1) * (w : ℂ) ^ 4 / 24) * Complex.I_sq
  rw [hsum, norm_I_mul_ofReal] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]
  ring

section SmolyanovP4

variable {A : Type*} [CStarAlgebra A]

/-- The Smolyanov operator `P₄(S)`, a polynomial in `S` (no inversion). -/
noncomputable def smolyanovP4 (S : A) : A := aeval S smolyanovP4Poly

theorem smolyanovP4_explicit (S : A) :
    smolyanovP4 S = 1 + Complex.I • (S - 1) - (1 / 2 : ℂ) • (S - 1) ^ 2
      - (Complex.I / 6) • (S - 1) ^ 3 + (1 / 24 : ℂ) • (S - 1) ^ 4 := by
  simp only [smolyanovP4, smolyanovP4Poly, map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X, map_one,
    Algebra.smul_def]

theorem cfc_smolyanovP4Fun_eq {S : A} (hS : IsSelfAdjoint S) : cfc smolyanovP4Fun S = smolyanovP4 S := by
  have h : smolyanovP4Fun = fun z => smolyanovP4Poly.eval z := funext fun z => (eval_smolyanovP4Poly z).symm
  rw [h]
  exact cfc_polynomial smolyanovP4Poly S hS.isStarNormal

/-- **Smolyanov contraction:** `‖P₄(S)‖ ≤ 1` for self-adjoint `S` with spectrum in `[−1, 1]`. -/
theorem smolyanov_P4_contraction {S : A} (hS : IsSelfAdjoint S)
    (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) : ‖smolyanovP4 S‖ ≤ 1 := by
  rw [← cfc_smolyanovP4Fun_eq hS]
  refine norm_cfc_le zero_le_one (fun z hz => ?_)
  obtain ⟨hz1, hz2⟩ := spectrum_real_abs_le hS hspec hz
  rw [hz1]
  exact norm_smolyanovP4Fun_le_one_of_abs_le hz2

/-- **Power-boundedness:** `‖P₄(S)ⁿ‖ ≤ 1` for all `n`. -/
theorem smolyanov_P4_pow_contraction {S : A} (hS : IsSelfAdjoint S)
    (hspec : ∀ z ∈ spectrum ℂ S, ‖z‖ ≤ 1) (n : ℕ) : ‖smolyanovP4 S ^ n‖ ≤ 1 := by
  have h : smolyanovP4 S ^ n = cfc (fun z => (smolyanovP4Poly ^ n).eval z) S := by
    rw [cfc_polynomial (smolyanovP4Poly ^ n) S hS.isStarNormal, map_pow]
    rfl
  rw [h]
  refine norm_cfc_le zero_le_one (fun z hz => ?_)
  obtain ⟨hz1, hz2⟩ := spectrum_real_abs_le hS hspec hz
  rw [eval_pow, norm_pow, hz1, eval_smolyanovP4Poly]
  exact pow_le_one₀ (norm_nonneg _) (norm_smolyanovP4Fun_le_one_of_abs_le hz2)

/-- **Operator tangency:** if the spectrum lies within `δ ≤ 1` of `1`, then
`‖e^{i(S−1)} − P₄(S)‖ ≤ δ⁵/100` (functional calculus exponential). -/
theorem smolyanov_P4_operator_tangency {S : A} (hS : IsSelfAdjoint S) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1) (hspec : ∀ z ∈ spectrum ℂ S, ‖z - 1‖ ≤ δ) :
    ‖cfc (fun z : ℂ => Complex.exp (Complex.I * (z - 1))) S - smolyanovP4 S‖ ≤ δ ^ 5 / 100 := by
  have hcf : Continuous (fun z : ℂ => Complex.exp (Complex.I * (z - 1))) := by fun_prop
  have hcg : Continuous smolyanovP4Fun := by unfold smolyanovP4Fun; fun_prop
  have hsub : cfc (fun z : ℂ => Complex.exp (Complex.I * (z - 1)) - smolyanovP4Fun z) S
      = cfc (fun z : ℂ => Complex.exp (Complex.I * (z - 1))) S - cfc smolyanovP4Fun S :=
    cfc_sub (fun z : ℂ => Complex.exp (Complex.I * (z - 1))) smolyanovP4Fun S
      hcf.continuousOn hcg.continuousOn
  rw [← cfc_smolyanovP4Fun_eq hS, ← hsub]
  refine norm_cfc_le (by positivity) (fun z hz => ?_)
  have hz1 := hS.mem_spectrum_eq_re hz
  have hzw : z = 1 + ((z.re - 1 : ℝ) : ℂ) := by
    conv_lhs => rw [hz1]
    push_cast; ring
  have hwδ : |z.re - 1| ≤ δ := by
    have h := hspec z hz
    have h' : z - 1 = ((z.re - 1 : ℝ) : ℂ) := by
      conv_lhs => rw [hz1]
      push_cast; ring
    rwa [h', Complex.norm_real, Real.norm_eq_abs] at h
  have hw1 : |z.re - 1| ≤ 1 := hwδ.trans hδ
  have harg : Complex.I * (z - 1) = Complex.I * ((z.re - 1 : ℝ) : ℂ) := by
    conv_lhs => rw [hzw]
    ring
  have hgoal : Complex.exp (Complex.I * (z - 1)) - smolyanovP4Fun z
      = Complex.exp (Complex.I * ((z.re - 1 : ℝ) : ℂ)) - smolyanovP4Fun (1 + ((z.re - 1 : ℝ) : ℂ)) := by
    rw [harg, ← hzw]
  change ‖Complex.exp (Complex.I * (z - 1)) - smolyanovP4Fun z‖ ≤ δ ^ 5 / 100
  rw [hgoal]
  refine (smolyanovP4Fun_taylor_tangency hw1).trans ?_
  have : |z.re - 1| ^ 5 ≤ δ ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hwδ 5
  linarith

end SmolyanovP4

/-! ## 4. Schrödinger propagators: unitarity and the operator-norm obstruction -/

section Schrodinger

variable {A : Type*} [CStarAlgebra A]

/-- **Unitarity of `exp(iD)`.** For a self-adjoint `D` in a unital C⋆-algebra (for instance a
bounded self-adjoint operator on a complex Hilbert space), `U = exp(iD)` satisfies
`star U * U = 1` and `U * star U = 1`. Applied to the exponents of difference schemes, this shows
that such schemes conserve the `L²` norm. -/
theorem exp_selfAdjoint_unitary (D : A) (hD : IsSelfAdjoint D) :
    ∃ U : A, U = (selfAdjoint.expUnitary (⟨D, hD⟩ : selfAdjoint A) : A) ∧
      star U * U = 1 ∧ U * star U = 1 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · exact Unitary.star_mul_self_of_mem (selfAdjoint.expUnitary (⟨D, hD⟩ : selfAdjoint A)).2
  · exact Unitary.mul_star_self_of_mem (selfAdjoint.expUnitary (⟨D, hD⟩ : selfAdjoint A)).2

/-- **Unitaries act isometrically.** Left multiplication by a unitary preserves the norm,
`‖u * x‖ = ‖x‖`. -/
theorem unitary_mul_left_norm (u x : A) (hu : u ∈ unitary A) :
    ‖u * x‖ = ‖x‖ := by
  have hsu : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  have hrewrite : star (u * x) * (u * x) = star x * x := by
    rw [star_mul]
    rw [show star x * star u * (u * x) = star x * (star u * u) * x by noncomm_ring]
    rw [hsu, mul_one]
  have key : ‖u * x‖ * ‖u * x‖ = ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, hrewrite, CStarRing.norm_star_mul_self]
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp key

/-- **Difference operators are self-adjoint.** Any real-coefficient combination
`τ⁻¹ • ∑_{k=0}^d c_k • S_k` of self-adjoint operators is self-adjoint; hence by
`exp_selfAdjoint_unitary` the exponent `exp(i D_d)` is unitary. -/
theorem difference_scheme_selfAdjoint (τ : ℝ) (d : ℕ) (c : ℕ → ℝ) (S : ℕ → A)
    (hS : ∀ k, IsSelfAdjoint (S k)) :
    IsSelfAdjoint (τ⁻¹ • ∑ k ∈ Finset.range (d + 1), c k • S k) := by
  have hsum : IsSelfAdjoint (∑ k ∈ Finset.range (d + 1), c k • S k) := by
    change star (∑ k ∈ Finset.range (d + 1), c k • S k) = _
    rw [star_sum]
    exact Finset.sum_congr rfl (fun k _ => (IsSelfAdjoint.all (c k)).smul (hS k))
  exact (IsSelfAdjoint.all τ⁻¹).smul hsum

/-- **The Liouville kinetic sandwich is self-adjoint.** For self-adjoint multipliers `M_a`
and a self-adjoint midpoint kinetic operator `T_mid`, the sandwich `M_a * T_mid * M_a` is
self-adjoint; hence `exp(i (M_a T_mid M_a))` is unitary. -/
theorem liouville_sandwich_selfAdjoint (Ma Tmid : A) (hMa : IsSelfAdjoint Ma)
    (hT : IsSelfAdjoint Tmid) :
    IsSelfAdjoint (Ma * Tmid * Ma) := by
  change star (Ma * Tmid * Ma) = Ma * Tmid * Ma
  rw [star_mul, star_mul, hMa.star_eq, hT.star_eq, mul_assoc]

/-- **Operator-norm obstruction for Chernoff approximations of Schrödinger groups.**
Let `r : ℝ → ℂ` be a symbol with `r(u) → 1` as `u → ∞`, and let `n ≥ 1`. Writing `u = τλ` for
the frequency `λ` measured in units of the step `τ = t/n`, the exact propagator has phase
`e^{−itλ} = e^{−inu}`. At the antiphase frequencies `u_k = (2k+1)π/n` this phase equals `−1`,
so the defect `|r(u)ⁿ − e^{−inu}|` exceeds `2 − ε` at arbitrarily high frequencies. Hence the
Chernoff approximation of a Schrödinger group on an unbounded spectrum converges at best
strongly (on smooth vectors), never in operator norm. -/
theorem schrodinger_operator_norm_obstruction
    (r : ℝ → ℂ) (hr : Tendsto r atTop (𝓝 1))
    (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) (U : ℝ) :
    ∃ u : ℝ, U ≤ u ∧ 2 - ε ≤ ‖r u ^ n - Complex.exp (-Complex.I * ((n * u : ℝ) : ℂ))‖ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set u : ℕ → ℝ := fun k => (2 * (k : ℝ) + 1) * Real.pi / n with hu_def
  have base : Complex.exp (-(↑Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hval : ∀ k : ℕ, Complex.exp (-Complex.I * ((n * u k : ℝ) : ℂ)) = -1 := by
    intro k
    have hmul : (n : ℝ) * u k = (2 * (k : ℝ) + 1) * Real.pi := by
      rw [hu_def]; field_simp
    rw [hmul]
    have hcast : -Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ)
        = ((2 * k + 1 : ℕ) : ℂ) * (-(↑Real.pi * Complex.I)) := by push_cast; ring
    rw [hcast, Complex.exp_nat_mul, base]
    exact Odd.neg_one_pow ⟨k, by push_cast; ring⟩
  have hu_top : Tendsto u atTop atTop := by
    have haff : u = fun k : ℕ => (2 * Real.pi / n) * (k : ℝ) + Real.pi / n := by
      funext k; rw [hu_def]; ring
    rw [haff]
    apply tendsto_atTop_add_const_right
    exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun k => r (u k) ^ n + 1) atTop (𝓝 (1 + 1)) := by
    have h1 : Tendsto (fun k => r (u k) ^ n) atTop (𝓝 ((1 : ℂ) ^ n)) :=
      (hr.comp hu_top).pow n
    simpa [one_pow] using h1.add_const 1
  have hnorm : Tendsto (fun k => ‖r (u k) ^ n + 1‖) atTop (𝓝 2) := by
    have := hg.norm
    rwa [show ((1 : ℂ) + 1) = 2 by norm_num, Complex.norm_two] at this
  have hev : ∀ᶠ k in atTop, 2 - ε < ‖r (u k) ^ n + 1‖ ∧ U ≤ u k :=
    (hnorm.eventually (eventually_gt_nhds (by linarith : (2 : ℝ) - ε < 2))).and
      (hu_top.eventually_ge_atTop U)
  obtain ⟨k, hk, hkU⟩ := hev.exists
  refine ⟨u k, hkU, ?_⟩
  rw [hval k]
  have : r (u k) ^ n - (-1 : ℂ) = r (u k) ^ n + 1 := by ring
  rw [this]
  linarith

/-! ## 5. One-integral Mehler operators -/

/-- Reconstruct a quadratic function-of-operator from the continuous functional calculus:
`cfc (c₀ + c₁ z + c₂ z²) a = c₀ • 1 + c₁ • a + c₂ • a²`. -/
theorem cfc_quadratic (a : A) [IsStarNormal a] (c0 c1 c2 : ℂ) :
    cfc (fun z : ℂ => c0 + c1 * z + c2 * z ^ 2) a
      = c0 • (1 : A) + c1 • a + c2 • a ^ 2 := by
  have hpoly : (fun z : ℂ => c0 + c1 * z + c2 * z ^ 2)
      = (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X
          + Polynomial.C c2 * Polynomial.X ^ 2).eval := by
    funext z
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [hpoly, cfc_polynomial _ a]
  simp [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, one_mul]

/-- Reconstruct a cubic function-of-operator from the continuous functional calculus:
`cfc (c₀ + c₁ z + c₂ z² + c₃ z³) a = c₀ • 1 + c₁ • a + c₂ • a² + c₃ • a³`. -/
theorem cfc_cubic (a : A) [IsStarNormal a] (c0 c1 c2 c3 : ℂ) :
    cfc (fun z : ℂ => c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3) a
      = c0 • (1 : A) + c1 • a + c2 • a ^ 2 + c3 • a ^ 3 := by
  have hpoly : (fun z : ℂ => c0 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3)
      = (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X
          + Polynomial.C c2 * Polynomial.X ^ 2
          + Polynomial.C c3 * Polynomial.X ^ 3).eval := by
    funext z
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  rw [hpoly, cfc_polynomial _ a]
  simp [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, one_mul]

/-- **Quadratic Mehler operator is a single-integral Gaussian combination.** Using the
semigroup law `M_{2τ} = M_τ²`, the quadratic Mehler operator
`Φ₂ = −i • 1 + (2 + i) • M_τ − M_{2τ}` is a linear combination of the *single* Gaussian
operators `1, M_τ, M_τ²` — no operator products are needed. -/
theorem mehler_Phi2_semigroup_reduction
    (M : ℝ → A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → M s * M t = M (s + t)) :
    (-Complex.I) • (1 : A) + (2 + Complex.I) • M τ - M (2 * τ)
      = (-Complex.I) • (1 : A) + (2 + Complex.I) • M τ + (-1 : ℂ) • (M τ) ^ 2 := by
  have h2 : M (2 * τ) = (M τ) ^ 2 := by
    rw [two_mul, ← hmul τ τ hτ hτ, sq]
  rw [h2, neg_one_smul, sub_eq_add_neg]

/-- **Cubic Mehler operator is a single-integral Gaussian combination.** Using the semigroup
law `M_{2τ} = M_τ²`, `M_{3τ} = M_τ³`, the cubic Mehler operator
`Φ₃ = 1 + i•(M_τ − 1) − ½•(M_{2τ} − 2M_τ + 1) − (i/6)•(M_{3τ} − 3M_{2τ} + 3M_τ − 1)`
collapses to the monomial combination `c₀•1 + c₁•M_τ + c₂•M_τ² + c₃•M_τ³`. -/
theorem mehler_Phi3_semigroup_reduction
    (M : ℝ → A) (τ : ℝ) (hτ : 0 ≤ τ)
    (hmul : ∀ s t, 0 ≤ s → 0 ≤ t → M s * M t = M (s + t)) :
    (1 : A) + Complex.I • (M τ - 1)
        - (1 / 2 : ℂ) • (M (2 * τ) - (2 : ℂ) • M τ + 1)
        - (Complex.I / 6) • (M (3 * τ) - (3 : ℂ) • M (2 * τ) + (3 : ℂ) • M τ - 1)
      = (1 / 2 - 5 / 6 * Complex.I) • (1 : A) + (1 + 1 / 2 * Complex.I) • M τ
          + (-1 / 2 + 1 / 2 * Complex.I) • (M τ) ^ 2 + (-1 / 6 * Complex.I) • (M τ) ^ 3 := by
  have h2 : M (2 * τ) = (M τ) ^ 2 := by
    rw [two_mul, ← hmul τ τ hτ hτ, sq]
  have h3 : M (3 * τ) = (M τ) ^ 3 := by
    rw [show (3 : ℝ) * τ = 2 * τ + τ by ring, ← hmul (2 * τ) τ (by linarith) hτ, h2, ← pow_succ]
  rw [h2, h3]
  module

/-- **The quadratic Mehler operator is a contraction.** If `σ(M) ⊆ [0,1]` (as for the positive
contractive Mehler semigroup), then `‖Φ₂(M)‖ ≤ 1`, since `|g(λ)|² = (2λ − λ²)² + (λ − 1)² = 1 − λ(1−λ)²(2−λ) ≤ 1` on
`[0,1]`. -/
theorem mehler_Phi2_contraction (a : A) (ha : IsSelfAdjoint a)
    (hσ : ∀ z ∈ spectrum ℂ a, ∃ l : ℝ, l ∈ Set.Icc (0 : ℝ) 1 ∧ z = (l : ℂ)) :
    ‖(-Complex.I) • (1 : A) + (2 + Complex.I) • a + (-1 : ℂ) • a ^ 2‖ ≤ 1 := by
  have : IsStarNormal a := ha.isStarNormal
  rw [← cfc_quadratic a (-Complex.I) (2 + Complex.I) (-1)]
  apply norm_cfc_le zero_le_one
  intro z hz
  obtain ⟨l, hl, rfl⟩ := hσ z hz
  obtain ⟨hl0, hl1⟩ := hl
  have hdec : (-Complex.I + (2 + Complex.I) * (l : ℂ) + (-1 : ℂ) * (l : ℂ) ^ 2)
      = ((2 * l - l ^ 2 : ℝ) : ℂ) + ((l - 1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hdec, Complex.norm_add_mul_I]
  refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
  nlinarith [mul_nonneg (mul_nonneg hl0 (sq_nonneg (l - 1))) (show (0 : ℝ) ≤ 2 - l by linarith)]

/-- **The cubic Mehler operator is a contraction.** If `σ(M) ⊆ [0,1]`, the symbol `g₃` of `Φ₃`
obeys `|g₃(λ)|² = 1 − ((1−λ)⁴/36)(3 − (1−λ)²) ≤ 1`, whence `‖Φ₃(M)‖ ≤ 1`. As a Chernoff function
of `M = M_τ` with `M_τ − 1 = −τL + O(τ²)`, the operator `Φ₃(M_τ)` is tangent to `e^{−iτL}` to
first order only: the quadratic and cubic terms in `M_τ − 1` are `O(τ²)` and do not reproduce the
second-order Taylor term `−τ²L²/2` of `e^{−iτL}`. -/
theorem mehler_Phi3_contraction (a : A) (ha : IsSelfAdjoint a)
    (hσ : ∀ z ∈ spectrum ℂ a, ∃ l : ℝ, l ∈ Set.Icc (0 : ℝ) 1 ∧ z = (l : ℂ)) :
    ‖(1 / 2 - 5 / 6 * Complex.I) • (1 : A) + (1 + 1 / 2 * Complex.I) • a
        + (-1 / 2 + 1 / 2 * Complex.I) • a ^ 2 + (-1 / 6 * Complex.I) • a ^ 3‖ ≤ 1 := by
  have : IsStarNormal a := ha.isStarNormal
  rw [← cfc_cubic a (1 / 2 - 5 / 6 * Complex.I) (1 + 1 / 2 * Complex.I)
        (-1 / 2 + 1 / 2 * Complex.I) (-1 / 6 * Complex.I)]
  apply norm_cfc_le zero_le_one
  intro z hz
  obtain ⟨l, hl, rfl⟩ := hσ z hz
  obtain ⟨hl0, hl1⟩ := hl
  have hdec : ((1 / 2 - 5 / 6 * Complex.I) + (1 + 1 / 2 * Complex.I) * (l : ℂ)
        + (-1 / 2 + 1 / 2 * Complex.I) * (l : ℂ) ^ 2 + (-1 / 6 * Complex.I) * (l : ℂ) ^ 3)
      = ((1 / 2 + l - l ^ 2 / 2 : ℝ) : ℂ)
        + ((-5 / 6 + l / 2 + l ^ 2 / 2 - l ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hdec, Complex.norm_add_mul_I]
  refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
  have hkey : (1 / 2 + l - l ^ 2 / 2) ^ 2 + (-5 / 6 + l / 2 + l ^ 2 / 2 - l ^ 3 / 6) ^ 2
      = 1 - ((1 - l) ^ 4 * (3 - (1 - l) ^ 2)) / 36 := by ring
  have hpos : (0 : ℝ) ≤ ((1 - l) ^ 4 * (3 - (1 - l) ^ 2)) / 36 := by
    apply div_nonneg _ (by norm_num)
    apply mul_nonneg (by positivity)
    nlinarith [sq_nonneg (1 - l)]
  rw [hkey]; linarith

/-! ## Non-vacuity: instances on the Hilbert space `H = EuclideanSpace ℂ (Fin 2)` -/

/-- Non-vacuity of unitarity: on a Hilbert space, `exp(i · 1)` is unitary. -/
example : ∃ U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
    star U * U = 1 ∧ U * star U = 1 := by
  obtain ⟨U, _, h1, h2⟩ :=
    exp_selfAdjoint_unitary (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (by exact star_one _)
  exact ⟨U, h1, h2⟩

/-- The Liouville sandwich theorem is non-vacuous (take `M_a = T_mid = 1`). -/
example : IsSelfAdjoint ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) * 1 * 1) :=
  liouville_sandwich_selfAdjoint 1 1 (by exact star_one _) (by exact star_one _)

/-- The Mehler contraction is non-vacuous: `a = 0` has spectrum `{0} ⊆ [0,1]`. -/
example :
    ‖(-Complex.I) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        + (2 + Complex.I) • (0 : _) + (-1 : ℂ) • (0 : _) ^ 2‖ ≤ 1 := by
  apply mehler_Phi2_contraction (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _) (by exact star_zero _)
  intro z hz
  rw [spectrum.zero_eq] at hz
  exact ⟨0, by norm_num, by simpa using hz⟩

end Schrodinger

/-! ## 6. Second order: the contractive Cayley–Schrödinger operator -/

/-- The Cayley symbol `(1 − ix/2)/(1 + ix/2)`, the `(1,1)` Padé approximant of `e^{−ix}`. -/
noncomputable def cayleySymbol (x : ℂ) : ℂ :=
  (1 - Complex.I * x / 2) / (1 + Complex.I * x / 2)

/-- The Cayley denominator does not vanish on the real axis. -/
theorem one_add_I_mul_ne_zero (x : ℝ) : (1 + Complex.I * (x : ℂ) / 2) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- `|1 + ix/2| ≥ 1` for real `x`. -/
theorem norm_one_add_I_mul_ge_one (x : ℝ) : 1 ≤ ‖1 + Complex.I * (x : ℂ) / 2‖ := by
  have h : (1 + Complex.I * (x : ℂ) / 2) = ((1 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_add_mul_I]
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x / 2)])

/-- The Cayley symbol is unimodular on the real axis: `|(1 − ix/2)/(1 + ix/2)| = 1`. -/
theorem norm_cayleySymbol_ofReal (x : ℝ) : ‖cayleySymbol x‖ = 1 := by
  unfold cayleySymbol
  rw [norm_div]
  have h1 : (1 - Complex.I * (x : ℂ) / 2) = ((1 : ℝ) : ℂ) + ((-(x / 2)) : ℝ) * Complex.I := by
    push_cast; ring
  have h2 : (1 + Complex.I * (x : ℂ) / 2) = ((1 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.norm_add_mul_I, Complex.norm_add_mul_I, neg_sq]
  exact div_self (by positivity)

/-- **Second-order tangency (sharp leading constant).** For `|x| ≤ 1`,
`|(1 − ix/2)/(1 + ix/2) − e^{−ix}| ≤ |x|³/12 + |x|⁴/6`. -/
theorem norm_cayleySymbol_sub_exp_le_local {x : ℝ} (hx : |x| ≤ 1) :
    ‖cayleySymbol x - Complex.exp (-(Complex.I * x))‖ ≤ |x| ^ 3 / 12 + |x| ^ 4 / 6 := by
  set z : ℂ := -(Complex.I * x) with hz
  have hzn : ‖z‖ = |x| := by rw [hz, norm_neg, norm_I_mul_ofReal]
  have hb := Complex.exp_bound (x := z) (by rw [hzn]; exact hx) (n := 4) (by norm_num)
  set R := Complex.exp z - ∑ m ∈ Finset.range 4, z ^ m / (m.factorial : ℂ) with hR
  rw [hzn] at hb
  have hRb : ‖R‖ ≤ |x| ^ 4 * (5 / 96) := by
    refine hb.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  have hden := one_add_I_mul_ne_zero x
  have hdn := norm_one_add_I_mul_ge_one x
  have hsum : ∑ m ∈ Finset.range 4, z ^ m / (m.factorial : ℂ)
      = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hexp : Complex.exp z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + R := by
    rw [hR, hsum]; ring
  have key : cayleySymbol x - Complex.exp z
      = (Complex.I * (x : ℂ) ^ 3 / 12 + (x : ℂ) ^ 4 / 12
          - (1 + Complex.I * (x : ℂ) / 2) * R) / (1 + Complex.I * (x : ℂ) / 2) := by
    unfold cayleySymbol
    rw [hexp, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden, hz]
    linear_combination (-(x : ℂ) ^ 3 / 12 * Complex.I + (x : ℂ) ^ 4 / 12 * (Complex.I ^ 2 - 1))
      * Complex.I_sq
  rw [key, norm_div]
  have hdu : ‖1 + Complex.I * (x : ℂ) / 2‖ ≤ 3 / 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_I_mul_ofReal, Complex.norm_two]
    linarith
  have hnum : ‖Complex.I * (x : ℂ) ^ 3 / 12 + (x : ℂ) ^ 4 / 12
      - (1 + Complex.I * (x : ℂ) / 2) * R‖ ≤ |x| ^ 3 / 12 + |x| ^ 4 / 6 := by
    have e1 : ‖Complex.I * (x : ℂ) ^ 3 / 12‖ = |x| ^ 3 / 12 := by
      rw [norm_div, norm_mul, Complex.norm_I, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have e2 : ‖(x : ℂ) ^ 4 / 12‖ = |x| ^ 4 / 12 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    have hs := norm_sub_le (Complex.I * (x : ℂ) ^ 3 / 12 + (x : ℂ) ^ 4 / 12)
      ((1 + Complex.I * (x : ℂ) / 2) * R)
    have ha := norm_add_le (Complex.I * (x : ℂ) ^ 3 / 12) ((x : ℂ) ^ 4 / 12)
    rw [e1, e2] at ha
    rw [norm_mul] at hs
    have h4 : 0 ≤ |x| ^ 4 := by positivity
    have hm := mul_le_mul hdu hRb (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith
  calc ‖Complex.I * (x : ℂ) ^ 3 / 12 + (x : ℂ) ^ 4 / 12 - (1 + Complex.I * (x : ℂ) / 2) * R‖
        / ‖1 + Complex.I * (x : ℂ) / 2‖
      ≤ ‖Complex.I * (x : ℂ) ^ 3 / 12 + (x : ℂ) ^ 4 / 12
          - (1 + Complex.I * (x : ℂ) / 2) * R‖ := div_le_self (norm_nonneg _) hdn
    _ ≤ _ := hnum

/-- **Global second-order tangency:** `|(1 − ix/2)/(1 + ix/2) − e^{−ix}| ≤ 2|x|³` for all real `x`. -/
theorem norm_cayleySymbol_sub_exp_le (x : ℝ) :
    ‖cayleySymbol x - Complex.exp (-(Complex.I * x))‖ ≤ 2 * |x| ^ 3 := by
  rcases le_or_gt |x| 1 with hx | hx
  · refine (norm_cayleySymbol_sub_exp_le_local hx).trans ?_
    have h0 := abs_nonneg x
    have h4 : |x| ^ 4 ≤ |x| ^ 3 := pow_le_pow_of_le_one h0 hx (by norm_num)
    nlinarith [pow_nonneg h0 3]
  · have he : ‖Complex.exp (-(Complex.I * x))‖ = 1 := by
      rw [show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_cayleySymbol_ofReal, he]
    have : 1 ≤ |x| ^ 3 := one_le_pow₀ hx.le
    linarith

section CayleyOperator

variable {A : Type*} [CStarAlgebra A]

/-- The Cayley–Schrödinger operator `Φ(τ) = (1 − iτA/2)(1 + iτA/2)⁻¹`, defined through the
continuous functional calculus (see `cayleySchrodinger_mul_denominator` for the algebraic
identity `Φ(τ)(1 + iτA/2) = 1 − iτA/2`). -/
noncomputable def cayleySchrodinger (τ : ℝ) (a : A) : A :=
  cfc (fun z : ℂ => cayleySymbol ((τ : ℂ) * z)) a

/-- On the spectrum of a self-adjoint element, `τz` is real. -/
theorem ofReal_mul_eq_of_mem_spectrum (τ : ℝ) {a : A} (ha : IsSelfAdjoint a) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    (τ : ℂ) * z = ((τ * z.re : ℝ) : ℂ) := by
  rw [ha.mem_spectrum_eq_re hz]; push_cast; simp

/-- The Cayley symbol is continuous on the spectrum of a self-adjoint element. -/
theorem continuousOn_cayleySymbol {a : A} (ha : IsSelfAdjoint a) (τ : ℝ) :
    ContinuousOn (fun z : ℂ => cayleySymbol ((τ : ℂ) * z)) (spectrum ℂ a) := by
  unfold cayleySymbol
  refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun z hz => ?_)
  rw [ofReal_mul_eq_of_mem_spectrum τ ha hz]
  exact one_add_I_mul_ne_zero _

/-- **Contractivity:** `‖Φ(τ)‖ ≤ 1` for every real `τ`. -/
theorem norm_cayleySchrodinger_le_one {a : A} (ha : IsSelfAdjoint a) (τ : ℝ) :
    ‖cayleySchrodinger τ a‖ ≤ 1 := by
  have : IsStarNormal a := ha.isStarNormal
  refine norm_cfc_le zero_le_one (fun z hz => ?_)
  rw [ofReal_mul_eq_of_mem_spectrum τ ha hz, norm_cayleySymbol_ofReal]

/-- `Φ(τ) (1 + iτA/2) = 1 − iτA/2`: `Φ(τ)` is the Cayley transform. -/
theorem cayleySchrodinger_mul_denominator {a : A} (ha : IsSelfAdjoint a) (τ : ℝ) :
    cayleySchrodinger τ a * (1 + (Complex.I * τ / 2) • a) = 1 - (Complex.I * τ / 2) • a := by
  have : IsStarNormal a := ha.isStarNormal
  have h1 : (1 : A) + (Complex.I * τ / 2) • a
      = cfc (fun z : ℂ => 1 + (Complex.I * τ / 2) * z) a := by
    rw [cfc_add (a := a) (fun _ => (1 : ℂ)) (fun z => (Complex.I * τ / 2) * z), cfc_const_one ℂ a,
      cfc_const_mul_id (Complex.I * τ / 2) a]
  have h2 : (1 : A) - (Complex.I * τ / 2) • a
      = cfc (fun z : ℂ => 1 - (Complex.I * τ / 2) * z) a := by
    rw [cfc_sub (fun _ => (1 : ℂ)) (fun z => (Complex.I * τ / 2) * z) a, cfc_const_one ℂ a,
      cfc_const_mul_id (Complex.I * τ / 2) a]
  rw [h1, h2, cayleySchrodinger, ← cfc_mul _ _ a (continuousOn_cayleySymbol ha τ)]
  refine cfc_congr (fun z hz => ?_)
  have hne : (1 + Complex.I * ((τ : ℂ) * z) / 2) ≠ 0 := by
    rw [ofReal_mul_eq_of_mem_spectrum τ ha hz]; exact one_add_I_mul_ne_zero _
  simp only [cayleySymbol]
  rw [div_mul_eq_mul_div, div_eq_iff hne]
  ring

/-- **Second-order Taylor defect:** if `‖z‖ ≤ M` on the spectrum of `A`, then
`‖Φ(τ) − e^{−iτA}‖ ≤ 2(|τ|M)³`, with `e^{−iτA}` given by the functional calculus. -/
theorem norm_cayleySchrodinger_sub_exp_le_of_spectrum {a : A} (ha : IsSelfAdjoint a) (τ : ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ z ∈ spectrum ℂ a, ‖z‖ ≤ M) :
    ‖cayleySchrodinger τ a - cfc (fun z : ℂ => Complex.exp (-(Complex.I * ((τ : ℂ) * z)))) a‖
      ≤ 2 * (|τ| * M) ^ 3 := by
  have : IsStarNormal a := ha.isStarNormal
  rw [cayleySchrodinger, ← cfc_sub _ _ a (continuousOn_cayleySymbol ha τ) (by fun_prop)]
  refine norm_cfc_le (by positivity) (fun z hz => ?_)
  rw [ofReal_mul_eq_of_mem_spectrum τ ha hz]
  refine (norm_cayleySymbol_sub_exp_le _).trans ?_
  have hz' : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans (hM z hz)
  have : |τ * z.re| ≤ |τ| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz' (abs_nonneg _)
  have h3 : |τ * z.re| ^ 3 ≤ (|τ| * M) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) this 3
  linarith

/-- **Second-order Taylor defect:** `‖Φ(τ) − e^{−iτA}‖ ≤ 2(|τ|‖A‖)³`. -/
theorem norm_cayleySchrodinger_sub_exp_le [Nontrivial A] {a : A} (ha : IsSelfAdjoint a)
    (τ : ℝ) :
    ‖cayleySchrodinger τ a - cfc (fun z : ℂ => Complex.exp (-(Complex.I * ((τ : ℂ) * z)))) a‖
      ≤ 2 * (|τ| * ‖a‖) ^ 3 :=
  norm_cayleySchrodinger_sub_exp_le_of_spectrum ha τ (norm_nonneg a)
    (fun _ hz => spectrum.norm_le_norm_of_mem hz)
end CayleyOperator

/-! ## 7. Second order: logarithmic generator correction and multiplicative Richardson -/

section SecondOrder

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- **Logarithmic generator correction.** If `B = 1 + τ L + (τ²/2) L² + R` with `‖R‖ ≤ C τ³`,
then `W₂(B) = (B − 1) − ½ (B − 1)²` equals `τ L` up to an explicit `O(τ³)` defect. -/
theorem second_order_log_corrected_tangency (L R B : 𝔸) {τ C : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hC : 0 ≤ C) (hB : B = 1 + τ • L + (τ ^ 2 / 2) • (L * L) + R)
    (hR : ‖R‖ ≤ C * τ ^ 3) :
    ‖(B - 1) - (1 / 2 : ℝ) • ((B - 1) * (B - 1)) - τ • L‖
      ≤ (C + ‖L‖ * (‖L‖ ^ 2 / 2 + C) + (‖L‖ ^ 2 / 2 + C) ^ 2 / 2) * τ ^ 3 := by
  set q : ℝ := ‖L‖ ^ 2 / 2 + C with hq
  have hq0 : 0 ≤ q := by positivity
  have hAA : (τ • L) * (τ • L) = τ ^ 2 • (L * L) := by
    rw [smul_mul_smul_comm, ← pow_two]
  have hX : B - 1 = τ • L + ((τ ^ 2 / 2) • (L * L) + R) := by rw [hB]; abel
  have hQ : (τ ^ 2 / 2) • (L * L) + R = (1 / 2 : ℝ) • ((τ • L) * (τ • L)) + R := by
    rw [hAA, smul_smul]; congr 2; ring
  have key : (B - 1) - (1 / 2 : ℝ) • ((B - 1) * (B - 1)) - τ • L
      = R - (1 / 2 : ℝ) • ((τ • L) * ((τ ^ 2 / 2) • (L * L) + R)
        + ((τ ^ 2 / 2) • (L * L) + R) * (τ • L)
        + ((τ ^ 2 / 2) • (L * L) + R) * ((τ ^ 2 / 2) • (L * L) + R)) := by
    rw [hX]
    simp only [add_mul, mul_add]
    rw [hQ] at *
    simp only [smul_add]
    module
  rw [key]
  have hA : ‖τ • L‖ ≤ τ * ‖L‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ0]
  have hτ32 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
  have hτ43 : τ ^ 4 ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
  have hQn : ‖(τ ^ 2 / 2) • (L * L) + R‖ ≤ τ ^ 2 * q := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hLL : ‖L * L‖ ≤ ‖L‖ ^ 2 := by rw [pow_two]; exact norm_mul_le _ _
    have h1 : τ ^ 2 / 2 * ‖L * L‖ ≤ τ ^ 2 / 2 * ‖L‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hLL (by positivity)
    have h2 : C * τ ^ 3 ≤ C * τ ^ 2 := mul_le_mul_of_nonneg_left hτ32 hC
    rw [hq]; nlinarith
  set Q := (τ ^ 2 / 2) • (L * L) + R
  set A := τ • L
  have hAn : 0 ≤ τ * ‖L‖ := mul_nonneg hτ0 (norm_nonneg _)
  have hQn' : 0 ≤ τ ^ 2 * q := by positivity
  have h1 : ‖A * Q‖ ≤ (τ * ‖L‖) * (τ ^ 2 * q) :=
    (norm_mul_le _ _).trans (mul_le_mul hA hQn (norm_nonneg _) hAn)
  have h2 : ‖Q * A‖ ≤ (τ ^ 2 * q) * (τ * ‖L‖) :=
    (norm_mul_le _ _).trans (mul_le_mul hQn hA (norm_nonneg _) hQn')
  have h3 : ‖Q * Q‖ ≤ (τ ^ 2 * q) * (τ ^ 2 * q) :=
    (norm_mul_le _ _).trans (mul_le_mul hQn hQn (norm_nonneg _) hQn')
  have hsum : ‖A * Q + Q * A + Q * Q‖ ≤
      (τ * ‖L‖) * (τ ^ 2 * q) + (τ ^ 2 * q) * (τ * ‖L‖) + (τ ^ 2 * q) * (τ ^ 2 * q) :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have hhalf : ‖(1 / 2 : ℝ) • (A * Q + Q * A + Q * Q)‖ ≤ (1 / 2) *
      ((τ * ‖L‖) * (τ ^ 2 * q) + (τ ^ 2 * q) * (τ * ‖L‖) + (τ ^ 2 * q) * (τ ^ 2 * q)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  refine (norm_sub_le _ _).trans ?_
  have hfin := mul_le_mul_of_nonneg_right hτ43 (sq_nonneg q)
  nlinarith [hR, hhalf, hfin]

/-- **Multiplicative Richardson step.** For a first-order step
`F(τ) = 1 + τ L + τ² M + R(τ)` with `‖R(τ)‖ ≤ C τ³`, the combination `2 F(τ/2)² − F(τ)` agrees with
the second-order Taylor polynomial `1 + τ L + (τ²/2) L²` up to an explicit `O(τ³)` defect. -/
theorem richardson_multiplicative_second_order (L M r R Fh F1 : 𝔸) {τ C : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hC : 0 ≤ C)
    (hFh : Fh = 1 + (τ / 2) • L + (τ / 2) ^ 2 • M + r)
    (hF1 : F1 = 1 + τ • L + τ ^ 2 • M + R)
    (hr : ‖r‖ ≤ C * (τ / 2) ^ 3) (hR : ‖R‖ ≤ C * τ ^ 3) :
    ‖(2 : ℝ) • (Fh * Fh) - F1 - (1 + τ • L + (τ ^ 2 / 2) • (L * L))‖
      ≤ (3 * C / 2 + 2 * ‖L‖ * (‖M‖ / 4 + C) + 2 * (‖M‖ / 4 + C) ^ 2) * τ ^ 3 := by
  set a : 𝔸 := (τ / 2) • L with ha
  set b : 𝔸 := (τ / 2) ^ 2 • M with hb
  have h2a : τ • L = (2 : ℝ) • a := by rw [ha, smul_smul]; congr 1; ring
  have h4b : τ ^ 2 • M = (4 : ℝ) • b := by rw [hb, smul_smul]; congr 1; ring
  have haa : (τ ^ 2 / 2) • (L * L) = (2 : ℝ) • (a * a) := by
    rw [ha, smul_mul_smul_comm, smul_smul]; congr 1; ring
  have key : (2 : ℝ) • (Fh * Fh) - F1 - (1 + τ • L + (τ ^ 2 / 2) • (L * L))
      = (4 : ℝ) • r - R + (2 : ℝ) • (a * (b + r) + (b + r) * a + (b + r) * (b + r)) := by
    rw [hFh, hF1, h2a, h4b, haa]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add]
    module
  rw [key]
  set m : ℝ := ‖M‖ / 4 + C with hm
  have hm0 : 0 ≤ m := by positivity
  have hτ32 : τ ^ 3 ≤ τ ^ 2 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
  have hτ43 : τ ^ 4 ≤ τ ^ 3 := pow_le_pow_of_le_one hτ0 hτ1 (by norm_num)
  have han : ‖a‖ ≤ τ / 2 * ‖L‖ := by
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hPn : ‖b + r‖ ≤ τ ^ 2 * m := by
    refine (norm_add_le _ _).trans ?_
    rw [hb, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : C * (τ / 2) ^ 3 ≤ C * τ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC
      have : (τ / 2) ^ 3 = τ ^ 3 / 8 := by ring
      rw [this]; nlinarith
    rw [hm]; nlinarith
  set P := b + r
  have hA0 : 0 ≤ τ / 2 * ‖L‖ := by positivity
  have hP0 : 0 ≤ τ ^ 2 * m := by positivity
  have h1 : ‖a * P‖ ≤ (τ / 2 * ‖L‖) * (τ ^ 2 * m) :=
    (norm_mul_le _ _).trans (mul_le_mul han hPn (norm_nonneg _) hA0)
  have h2 : ‖P * a‖ ≤ (τ ^ 2 * m) * (τ / 2 * ‖L‖) :=
    (norm_mul_le _ _).trans (mul_le_mul hPn han (norm_nonneg _) hP0)
  have h3 : ‖P * P‖ ≤ (τ ^ 2 * m) * (τ ^ 2 * m) :=
    (norm_mul_le _ _).trans (mul_le_mul hPn hPn (norm_nonneg _) hP0)
  have hsum : ‖a * P + P * a + P * P‖ ≤
      (τ / 2 * ‖L‖) * (τ ^ 2 * m) + (τ ^ 2 * m) * (τ / 2 * ‖L‖) + (τ ^ 2 * m) * (τ ^ 2 * m) :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have htwo : ‖(2 : ℝ) • (a * P + P * a + P * P)‖ ≤ 2 *
      ((τ / 2 * ‖L‖) * (τ ^ 2 * m) + (τ ^ 2 * m) * (τ / 2 * ‖L‖) + (τ ^ 2 * m) * (τ ^ 2 * m)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hfour : ‖(4 : ℝ) • r‖ ≤ 4 * (C * (τ / 2) ^ 3) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)
  have htri : ‖(4 : ℝ) • r - R + (2 : ℝ) • (a * P + P * a + P * P)‖
      ≤ ‖(4 : ℝ) • r‖ + ‖R‖ + ‖(2 : ℝ) • (a * P + P * a + P * P)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hfin := mul_le_mul_of_nonneg_right hτ43 (sq_nonneg m)
  nlinarith [htri, hfour, hR, htwo, hfin]

end SecondOrder

/-- Scalar check: `2 (1 + τ/2)² − (1 + τ) = 1 + τ + τ²/2` (exact second order). -/
theorem richardson_two_one_scalar (τ : ℝ) :
    2 * (1 + τ / 2) ^ 2 - (1 + τ) = 1 + τ + τ ^ 2 / 2 := by
  ring

/-- Scalar identity for the `(4/3, −1/3)` combination. -/
theorem four_thirds_combination_identity (τ : ℝ) :
    (4 / 3) * (1 + τ / 2) ^ 2 - (1 / 3) * (1 + τ) = 1 + τ + τ ^ 2 / 3 := by
  ring

/-- The `(4/3, −1/3)` combination of the exact first-order step `1 + τ` is **not** second order:
its `τ²`-coefficient is `1/3 ≠ 1/2`. -/
theorem four_thirds_combination_not_second_order {τ : ℝ} (hτ : τ ≠ 0) :
    (4 / 3) * (1 + τ / 2) ^ 2 - (1 / 3) * (1 + τ) ≠ 1 + τ + τ ^ 2 / 2 := by
  rw [four_thirds_combination_identity]
  intro h
  have h2 : τ ^ 2 = 0 := by linarith
  exact hτ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)

end ChernoffProductNotes.JacobiAnger
