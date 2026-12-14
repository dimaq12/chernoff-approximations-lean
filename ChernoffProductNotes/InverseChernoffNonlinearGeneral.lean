import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false

/-!
# The general nonlinear inverse Chernoff theorem

Let `E` be a real normed space and `F(τ) : E → E` an arbitrary (nonlinear) family of maps, tangent
along the orbit `{F(τ)^k x}` to a nonlinear vector field `A : E → E`. This module shows that the
Chernoff data `F(t/n)^n x` determine `A x` quantitatively, uniformly in `n`, with no linearity
and no Lipschitz assumption on `F(τ)`; and, for Lipschitz vector fields, that they determine the
nonlinear flow. It also gives the nonlinear `O(1/n)` Chernoff rate (Lady Windermere's fan).

**1. Nonlinear telescoping and stability.** With `y_k = F^k x`,
`F^n x − x − nτ A x = ∑_{k<n} (F y_k − y_k − τ A y_k) + τ ∑_{k<n} (A y_k − A x)`.
* `iterate_sub_eq_sum`, `norm_iterate_sub_sub_smul_le`: under orbit tangency
  `‖F y_k − y_k − τ A y_k‖ ≤ K τ²` and orbit regularity `‖A y_k − A x‖ ≤ K' kτ`,
  `‖F^n x − x − nτ A x‖ ≤ n K τ² + K' (nτ)²/2`.
* `nonlinear_chernoff_expansion`: `‖F(t/n)^n x − x − t A x‖ ≤ K t²/n + K' t²/2`.
* `nonlinear_inverse_chernoff_stability` and `..._uniform`:
  `‖A₁x − A₂x‖ ≤ ‖F₁(t/n)^n x − F₂(t/n)^n x‖ / t + t Q`,
  `Q = (K₁+K₂)/n + (K₁'+K₂')/2 ≤ K₁ + K₂ + (K₁'+K₂')/2`.
* `orbit_regularity_of_lipschitz`: orbit regularity follows from a speed bound `‖A y_k‖ ≤ B`
  and a Lipschitz bound of `A` at `x` along the orbit, with `K' = Λ (B + K τ)`.
* `nonlinear_chernoff_expansion_increments`: a purely data-side variant (tangency only at `x`,
  regularity of the increments `F y_k − y_k`).

**2. Uniqueness.** `OrbitTangent` packages the hypotheses for a family `τ ↦ F(τ)`.
* `nonlinear_inverse_chernoff_uniqueness`: equal data at times accumulating at `0` (any
  `n = n(t)`) force `A₁ x = A₂ x`.
* `nonlinear_inverse_stability_of_limits`: if `F_i(t/n)^n x → S_i`, then
  `‖A₁x − A₂x‖ ≤ ‖S₁ − S₂‖/t + t (K₁'+K₂')/2`; `nonlinear_inverse_uniqueness_of_limits`.
* `IsFlow`, `flow_local_defect`, `flow_semigroup`, `flow_eq_of_field_eq`: for Lipschitz bounded
  vector fields the flow is tangent with `K = ΛB`, satisfies the semigroup law, and is unique.
* `flow_inverse_stability`: `‖A₁x − A₂x‖ ≤ ‖S₁(t)x − S₂(t)x‖/t + t (Λ₁B₁ + Λ₂B₂)`.
* `chernoff_data_determine_flow`: Chernoff data agreeing at every point at times accumulating at
  `0` force `A₁ = A₂` and `S₁ = S₂`.

**3. Explicit and implicit Euler; rate.**
* `eulerStep_orbitTangent`: explicit Euler `y + τ A y` is tangent with `K = 0`, `K' = ΛB`.
* `implicitEuler_orbitTangent`: any resolvent `J y = y + τ A (J y)` is tangent with
  `K = K' = ΛB` (the Crandall–Liggett scheme in the Lipschitz case).
* `lady_windermere`, `nonlinear_chernoff_rate`: if `F(τ)` is `(1 + Lτ)`-Lipschitz and
  `‖F(τ) y − S(τ) y‖ ≤ K τ²`, then `‖F(t/n)^n x − S(t) x‖ ≤ K t² e^{Lt} / n`.
* `explicit_euler_rate`: `‖(I + (t/n)A)^n x − S(t) x‖ ≤ Λ B t² e^{Λt} / n`.

**4. Sharpness.** `orbit_regularity_necessary`: on `ℝ` the nonexpansive family
`F(τ) y = τ a − y` has exact tangency (`K = 0`) along every orbit of `0` to the field
`A(0) = a`, `A(y) = −a` (`y ≠ 0`), and its Chernoff data along even `n` coincide with those of
`F = id`, `A = 0`, at every time `t`. So orbit regularity cannot be dropped, even for
nonexpansive families with exact tangency.

References: H. Brezis, A. Pazy, J. Funct. Anal. 9 (1972); M. G. Crandall, T. M. Liggett,
Amer. J. Math. 93 (1971); Y. Kobayashi, J. Math. Soc. Japan 27 (1975);
P. R. Chernoff, J. Funct. Anal. 2 (1968); E. Hairer, S. P. Nørsett, G. Wanner,
*Solving Ordinary Differential Equations I* (Lady Windermere's fan).
-/

open Filter Topology Set
open scoped NNReal

namespace ChernoffProductNotes.InverseChernoffNonlinearGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Nonlinear telescoping -/

section Telescoping

/-- **Nonlinear telescoping**: `F^n x − x = ∑_{k<n} (F(F^k x) − F^k x)`. -/
theorem iterate_sub_eq_sum (F : E → E) (x : E) (n : ℕ) :
    F^[n] x - x = ∑ k ∈ Finset.range n, (F (F^[k] x) - F^[k] x) := by
  have h := Finset.sum_range_sub (fun k => F^[k] x) n
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at h
  exact h.symm

/-- **Core estimate.** Orbit tangency `‖F y_k − y_k − τ A y_k‖ ≤ K τ²` and orbit regularity
`‖A y_k − A x‖ ≤ K' kτ` give `‖F^n x − x − nτ A x‖ ≤ n K τ² + K' (nτ)²/2`. -/
theorem norm_iterate_sub_sub_smul_le (F A : E → E) (x : E) {τ K K' : ℝ} (hτ : 0 ≤ τ)
    (hK' : 0 ≤ K') : ∀ n : ℕ,
    (∀ k < n, ‖F (F^[k] x) - F^[k] x - τ • A (F^[k] x)‖ ≤ K * τ ^ 2) →
    (∀ k < n, ‖A (F^[k] x) - A x‖ ≤ K' * (k * τ)) →
    ‖F^[n] x - x - ((n : ℝ) * τ) • A x‖ ≤ n * K * τ ^ 2 + K' * ((n : ℝ) * τ) ^ 2 / 2
  | 0, _, _ => by simp
  | n + 1, htan, horb => by
    have ih := norm_iterate_sub_sub_smul_le F A x hτ hK' n
      (fun k hk => htan k (Nat.lt_succ_of_lt hk)) (fun k hk => horb k (Nat.lt_succ_of_lt hk))
    have h1 := htan n (Nat.lt_succ_self n)
    have h2 := horb n (Nat.lt_succ_self n)
    have hdec : F^[n + 1] x - x - (((n + 1 : ℕ) : ℝ) * τ) • A x =
        (F (F^[n] x) - F^[n] x - τ • A (F^[n] x)) + τ • (A (F^[n] x) - A x)
          + (F^[n] x - x - ((n : ℝ) * τ) • A x) := by
      rw [Function.iterate_succ_apply']
      push_cast
      rw [add_mul, one_mul, add_smul, smul_sub]
      abel
    have h3 : ‖τ • (A (F^[n] x) - A x)‖ ≤ τ * (K' * (n * τ)) := by
      rw [norm_smul, Real.norm_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left h2 hτ
    rw [hdec]
    calc _ ≤ ‖F (F^[n] x) - F^[n] x - τ • A (F^[n] x)‖ + ‖τ • (A (F^[n] x) - A x)‖
          + ‖F^[n] x - x - ((n : ℝ) * τ) • A x‖ := norm_add₃_le
      _ ≤ K * τ ^ 2 + τ * (K' * (n * τ))
          + (n * K * τ ^ 2 + K' * ((n : ℝ) * τ) ^ 2 / 2) := by gcongr
      _ ≤ _ := by
        push_cast
        have : 0 ≤ K' * τ ^ 2 := by positivity
        nlinarith

/-- **Nonlinear Chernoff expansion** at step `τ = t/n`:
`‖F(t/n)^n x − x − t A x‖ ≤ K t²/n + K' t²/2`. -/
theorem nonlinear_chernoff_expansion (F A : E → E) (x : E) {n : ℕ} (hn : 0 < n) {t K K' : ℝ}
    (ht : 0 ≤ t) (hK' : 0 ≤ K')
    (htan : ∀ k < n, ‖F (F^[k] x) - F^[k] x - (t / n) • A (F^[k] x)‖ ≤ K * (t / n) ^ 2)
    (horb : ∀ k < n, ‖A (F^[k] x) - A x‖ ≤ K' * (k * (t / n))) :
    ‖F^[n] x - x - t • A x‖ ≤ K * t ^ 2 / n + K' * t ^ 2 / 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := norm_iterate_sub_sub_smul_le F A x (div_nonneg ht hn'.le) hK' n htan horb
  have e1 : (n : ℝ) * (t / n) = t := by field_simp
  have e2 : (n : ℝ) * K * (t / n) ^ 2 = K * t ^ 2 / n := by field_simp
  rw [e1, e2] at h
  exact h

/-- **Nonlinear inverse Chernoff stability**, uniform in `n`:
`‖A₁x − A₂x‖ ≤ ‖F₁(t/n)^n x − F₂(t/n)^n x‖/t + t ((K₁+K₂)/n + (K₁'+K₂')/2)`.
No linearity and no Lipschitz property of `F_i` is used. -/
theorem nonlinear_inverse_chernoff_stability (F₁ F₂ A₁ A₂ : E → E) (x : E) {n : ℕ} (hn : 0 < n)
    {t K₁ K₂ K₁' K₂' : ℝ} (ht : 0 < t) (hK₁' : 0 ≤ K₁') (hK₂' : 0 ≤ K₂')
    (htan₁ : ∀ k < n, ‖F₁ (F₁^[k] x) - F₁^[k] x - (t / n) • A₁ (F₁^[k] x)‖ ≤ K₁ * (t / n) ^ 2)
    (horb₁ : ∀ k < n, ‖A₁ (F₁^[k] x) - A₁ x‖ ≤ K₁' * (k * (t / n)))
    (htan₂ : ∀ k < n, ‖F₂ (F₂^[k] x) - F₂^[k] x - (t / n) • A₂ (F₂^[k] x)‖ ≤ K₂ * (t / n) ^ 2)
    (horb₂ : ∀ k < n, ‖A₂ (F₂^[k] x) - A₂ x‖ ≤ K₂' * (k * (t / n))) :
    ‖A₁ x - A₂ x‖ ≤ ‖F₁^[n] x - F₂^[n] x‖ / t + t * ((K₁ + K₂) / n + (K₁' + K₂') / 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e₁ := nonlinear_chernoff_expansion F₁ A₁ x hn ht.le hK₁' htan₁ horb₁
  have e₂ := nonlinear_chernoff_expansion F₂ A₂ x hn ht.le hK₂' htan₂ horb₂
  have hdec : t • (A₁ x - A₂ x) = (F₁^[n] x - F₂^[n] x) - (F₁^[n] x - x - t • A₁ x)
      + (F₂^[n] x - x - t • A₂ x) := by
    rw [smul_sub]; abel
  have hnorm : t * ‖A₁ x - A₂ x‖ ≤ ‖F₁^[n] x - F₂^[n] x‖ + (K₁ * t ^ 2 / n + K₁' * t ^ 2 / 2)
      + (K₂ * t ^ 2 / n + K₂' * t ^ 2 / 2) := by
    have h0 : ‖t • (A₁ x - A₂ x)‖ = t * ‖A₁ x - A₂ x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [← h0, hdec]
    calc _ ≤ ‖(F₁^[n] x - F₂^[n] x) - (F₁^[n] x - x - t • A₁ x)‖
          + ‖F₂^[n] x - x - t • A₂ x‖ := norm_add_le _ _
      _ ≤ ‖F₁^[n] x - F₂^[n] x‖ + ‖F₁^[n] x - x - t • A₁ x‖
          + ‖F₂^[n] x - x - t • A₂ x‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by gcongr
  have key : ‖F₁^[n] x - F₂^[n] x‖ / t + t * ((K₁ + K₂) / n + (K₁' + K₂') / 2)
      = (‖F₁^[n] x - F₂^[n] x‖ + (K₁ * t ^ 2 / n + K₁' * t ^ 2 / 2)
        + (K₂ * t ^ 2 / n + K₂' * t ^ 2 / 2)) / t := by
    field_simp; ring
  rw [key, le_div_iff₀ ht]
  linarith

/-- Uniform form of the stability estimate: `Q = K₁ + K₂ + (K₁'+K₂')/2` for every `n ≥ 1`. -/
theorem nonlinear_inverse_chernoff_stability_uniform (F₁ F₂ A₁ A₂ : E → E) (x : E) {n : ℕ}
    (hn : 0 < n) {t K₁ K₂ K₁' K₂' : ℝ} (ht : 0 < t) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hK₁' : 0 ≤ K₁') (hK₂' : 0 ≤ K₂')
    (htan₁ : ∀ k < n, ‖F₁ (F₁^[k] x) - F₁^[k] x - (t / n) • A₁ (F₁^[k] x)‖ ≤ K₁ * (t / n) ^ 2)
    (horb₁ : ∀ k < n, ‖A₁ (F₁^[k] x) - A₁ x‖ ≤ K₁' * (k * (t / n)))
    (htan₂ : ∀ k < n, ‖F₂ (F₂^[k] x) - F₂^[k] x - (t / n) • A₂ (F₂^[k] x)‖ ≤ K₂ * (t / n) ^ 2)
    (horb₂ : ∀ k < n, ‖A₂ (F₂^[k] x) - A₂ x‖ ≤ K₂' * (k * (t / n))) :
    ‖A₁ x - A₂ x‖ ≤ ‖F₁^[n] x - F₂^[n] x‖ / t + t * (K₁ + K₂ + (K₁' + K₂') / 2) := by
  have h := nonlinear_inverse_chernoff_stability F₁ F₂ A₁ A₂ x hn ht hK₁' hK₂' htan₁ horb₁
    htan₂ horb₂
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (K₁ + K₂) / n ≤ K₁ + K₂ := div_le_self (by positivity) hn1
  have : t * ((K₁ + K₂) / n + (K₁' + K₂') / 2) ≤ t * (K₁ + K₂ + (K₁' + K₂') / 2) := by gcongr
  linarith

/-- Displacement along the orbit: tangency and a speed bound `‖A y_k‖ ≤ B` give
`‖F^n x − x‖ ≤ nτ (B + Kτ)`. -/
theorem orbit_displacement_le (F A : E → E) (x : E) {τ K B : ℝ} (hτ : 0 ≤ τ) : ∀ n : ℕ,
    (∀ k < n, ‖F (F^[k] x) - F^[k] x - τ • A (F^[k] x)‖ ≤ K * τ ^ 2) →
    (∀ k < n, ‖A (F^[k] x)‖ ≤ B) →
    ‖F^[n] x - x‖ ≤ n * τ * (B + K * τ)
  | 0, _, _ => by simp
  | n + 1, htan, hB => by
    have ih := orbit_displacement_le F A x hτ n
      (fun k hk => htan k (Nat.lt_succ_of_lt hk)) (fun k hk => hB k (Nat.lt_succ_of_lt hk))
    have h1 := htan n (Nat.lt_succ_self n)
    have h2 := hB n (Nat.lt_succ_self n)
    have hdec : F^[n + 1] x - x = (F (F^[n] x) - F^[n] x - τ • A (F^[n] x))
        + τ • A (F^[n] x) + (F^[n] x - x) := by
      rw [Function.iterate_succ_apply']; abel
    have h3 : ‖τ • A (F^[n] x)‖ ≤ τ * B := by
      rw [norm_smul, Real.norm_of_nonneg hτ]; exact mul_le_mul_of_nonneg_left h2 hτ
    rw [hdec]
    calc _ ≤ ‖F (F^[n] x) - F^[n] x - τ • A (F^[n] x)‖ + ‖τ • A (F^[n] x)‖
          + ‖F^[n] x - x‖ := norm_add₃_le
      _ ≤ K * τ ^ 2 + τ * B + n * τ * (B + K * τ) := by gcongr
      _ = _ := by push_cast; ring

/-- **Orbit regularity from a Lipschitz bound.** If `‖A y_k‖ ≤ B` and
`‖A y_k − A x‖ ≤ Λ ‖y_k − x‖` along the orbit, then `‖A y_k − A x‖ ≤ Λ (B + Kτ) · kτ`. -/
theorem orbit_regularity_of_lipschitz (F A : E → E) (x : E) {τ K B Λ : ℝ} (hτ : 0 ≤ τ)
    (hΛ : 0 ≤ Λ) (n : ℕ)
    (htan : ∀ k < n, ‖F (F^[k] x) - F^[k] x - τ • A (F^[k] x)‖ ≤ K * τ ^ 2)
    (hB : ∀ k < n, ‖A (F^[k] x)‖ ≤ B)
    (hLip : ∀ k < n, ‖A (F^[k] x) - A x‖ ≤ Λ * ‖F^[k] x - x‖) :
    ∀ k < n, ‖A (F^[k] x) - A x‖ ≤ Λ * (B + K * τ) * (k * τ) := by
  intro k hk
  have hd := orbit_displacement_le F A x hτ k (fun j hj => htan j (hj.trans hk))
    (fun j hj => hB j (hj.trans hk))
  calc _ ≤ Λ * ‖F^[k] x - x‖ := hLip k hk
    _ ≤ Λ * (k * τ * (B + K * τ)) := mul_le_mul_of_nonneg_left hd hΛ
    _ = _ := by ring

/-- **Data-side variant.** Tangency only at `x`, `‖F x − x − τ A x‖ ≤ K τ²`, together with the
regularity of the increments `‖(F y_k − y_k) − (F x − x)‖ ≤ K'' k τ²`, gives
`‖F^n x − x − nτ A x‖ ≤ n K τ² + K'' (nτ)²/2`. -/
theorem nonlinear_chernoff_expansion_increments (F A : E → E) (x : E) {τ K K'' : ℝ} (hτ : 0 < τ)
    (hK'' : 0 ≤ K'') (n : ℕ) (htan : ‖F x - x - τ • A x‖ ≤ K * τ ^ 2)
    (hinc : ∀ k < n, ‖(F (F^[k] x) - F^[k] x) - (F x - x)‖ ≤ K'' * (k * τ ^ 2)) :
    ‖F^[n] x - x - ((n : ℝ) * τ) • A x‖ ≤ n * K * τ ^ 2 + K'' * ((n : ℝ) * τ) ^ 2 / 2 := by
  set D : E → E := fun y => τ⁻¹ • (F y - y) with hD
  have hτ0 : τ ≠ 0 := hτ.ne'
  have htanD : ∀ k < n, ‖F (F^[k] x) - F^[k] x - τ • D (F^[k] x)‖ ≤ 0 * τ ^ 2 := by
    intro k _
    simp [hD, smul_smul, mul_inv_cancel₀ hτ0]
  have horbD : ∀ k < n, ‖D (F^[k] x) - D x‖ ≤ K'' * (k * τ) := by
    intro k hk
    have : D (F^[k] x) - D x = τ⁻¹ • ((F (F^[k] x) - F^[k] x) - (F x - x)) := by
      simp only [hD, smul_sub]
    rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)]
    calc τ⁻¹ * ‖(F (F^[k] x) - F^[k] x) - (F x - x)‖ ≤ τ⁻¹ * (K'' * (k * τ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hinc k hk) (inv_nonneg.mpr hτ.le)
      _ = K'' * (k * τ) := by field_simp
  have h := norm_iterate_sub_sub_smul_le F D x hτ.le hK'' n htanD horbD
  have hDx : ((n : ℝ) * τ) • D x = (n : ℝ) • (F x - x) := by
    simp only [hD, smul_smul]; congr 1; field_simp
  have hsplit : F^[n] x - x - ((n : ℝ) * τ) • A x = (F^[n] x - x - ((n : ℝ) * τ) • D x)
      + (n : ℝ) • (F x - x - τ • A x) := by
    rw [hDx, smul_sub, smul_sub, smul_sub, mul_smul]; abel
  rw [hsplit]
  calc _ ≤ ‖F^[n] x - x - ((n : ℝ) * τ) • D x‖ + ‖(n : ℝ) • (F x - x - τ • A x)‖ :=
        norm_add_le _ _
    _ ≤ (n * 0 * τ ^ 2 + K'' * ((n : ℝ) * τ) ^ 2 / 2) + n * (K * τ ^ 2) := by
        gcongr
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left htan (Nat.cast_nonneg n)
    _ = _ := by ring

end Telescoping

/-! ## 2. Uniqueness -/

section Uniqueness

/-- `F(τ)` is tangent to `A` along the orbit of `x` up to the time horizon `δ`, with tangency
constant `K` and orbit-regularity constant `K'`. -/
def OrbitTangent (F : ℝ → E → E) (A : E → E) (x : E) (δ K K' : ℝ) : Prop :=
  (∀ τ, 0 < τ → ∀ k : ℕ, ((k : ℝ) + 1) * τ ≤ δ →
      ‖F τ ((F τ)^[k] x) - (F τ)^[k] x - τ • A ((F τ)^[k] x)‖ ≤ K * τ ^ 2) ∧
  (∀ τ, 0 < τ → ∀ k : ℕ, ((k : ℝ) + 1) * τ ≤ δ → ‖A ((F τ)^[k] x) - A x‖ ≤ K' * (k * τ))

lemma step_le_horizon {t δ : ℝ} (ht : 0 < t) (htδ : t ≤ δ) {n k : ℕ} (hk : k < n) :
    ((k : ℝ) + 1) * (t / n) ≤ δ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
  calc ((k : ℝ) + 1) * (t / n) ≤ n * (t / n) :=
        mul_le_mul_of_nonneg_right hk1 (div_nonneg ht.le hn.le)
    _ = t := by field_simp
    _ ≤ δ := htδ

/-- Stability for families satisfying `OrbitTangent`, for every `t ∈ (0, δ]` and `n ≥ 1`. -/
theorem OrbitTangent.stability {F₁ F₂ : ℝ → E → E} {A₁ A₂ : E → E} {x : E}
    {δ K₁ K₂ K₁' K₂' : ℝ} (h₁ : OrbitTangent F₁ A₁ x δ K₁ K₁')
    (h₂ : OrbitTangent F₂ A₂ x δ K₂ K₂') (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₁' : 0 ≤ K₁')
    (hK₂' : 0 ≤ K₂') {t : ℝ} (ht : 0 < t) (htδ : t ≤ δ) {n : ℕ} (hn : 0 < n) :
    ‖A₁ x - A₂ x‖ ≤ ‖(F₁ (t / n))^[n] x - (F₂ (t / n))^[n] x‖ / t
      + t * (K₁ + K₂ + (K₁' + K₂') / 2) := by
  have hτ : 0 < t / n := div_pos ht (by exact_mod_cast hn)
  exact nonlinear_inverse_chernoff_stability_uniform (F₁ (t / n)) (F₂ (t / n)) A₁ A₂ x hn ht
    hK₁ hK₂ hK₁' hK₂'
    (fun k hk => h₁.1 _ hτ k (step_le_horizon ht htδ hk))
    (fun k hk => h₁.2 _ hτ k (step_le_horizon ht htδ hk))
    (fun k hk => h₂.1 _ hτ k (step_le_horizon ht htδ hk))
    (fun k hk => h₂.2 _ hτ k (step_le_horizon ht htδ hk))

/-- Stability with the sharper `n`-dependent constant `Q = (K₁+K₂)/n + (K₁'+K₂')/2`. -/
theorem OrbitTangent.stability_n {F₁ F₂ : ℝ → E → E} {A₁ A₂ : E → E} {x : E}
    {δ K₁ K₂ K₁' K₂' : ℝ} (h₁ : OrbitTangent F₁ A₁ x δ K₁ K₁')
    (h₂ : OrbitTangent F₂ A₂ x δ K₂ K₂') (hK₁' : 0 ≤ K₁') (hK₂' : 0 ≤ K₂')
    {t : ℝ} (ht : 0 < t) (htδ : t ≤ δ) {n : ℕ} (hn : 0 < n) :
    ‖A₁ x - A₂ x‖ ≤ ‖(F₁ (t / n))^[n] x - (F₂ (t / n))^[n] x‖ / t
      + t * ((K₁ + K₂) / n + (K₁' + K₂') / 2) := by
  have hτ : 0 < t / n := div_pos ht (by exact_mod_cast hn)
  exact nonlinear_inverse_chernoff_stability (F₁ (t / n)) (F₂ (t / n)) A₁ A₂ x hn ht
    hK₁' hK₂'
    (fun k hk => h₁.1 _ hτ k (step_le_horizon ht htδ hk))
    (fun k hk => h₁.2 _ hτ k (step_le_horizon ht htδ hk))
    (fun k hk => h₂.1 _ hτ k (step_le_horizon ht htδ hk))
    (fun k hk => h₂.2 _ hτ k (step_le_horizon ht htδ hk))

/-- If `d ≤ t Q` for arbitrarily small `t > 0`, then `d ≤ 0`. -/
lemma le_zero_of_le_mul_small {d Q : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ d ≤ t * Q) : d ≤ 0 := by
  by_contra hd'
  have hd : 0 < d := not_le.mp hd'
  obtain ⟨t, ht, htε, hdt⟩ := h (d / (Q + 1)) (by positivity)
  have : t * Q < d := by
    calc t * Q ≤ t * (Q + 1) := by nlinarith
      _ < d / (Q + 1) * (Q + 1) := mul_lt_mul_of_pos_right htε (by linarith)
      _ = d := by field_simp
  linarith

/-- **Nonlinear inverse Chernoff uniqueness.** If the Chernoff data `F_i(t/n)^n x` coincide for
some `n = n(t) ≥ 1` at times `t` accumulating at `0`, then `A₁ x = A₂ x`. -/
theorem nonlinear_inverse_chernoff_uniqueness {F₁ F₂ : ℝ → E → E} {A₁ A₂ : E → E} {x : E}
    {δ K₁ K₂ K₁' K₂' : ℝ} (hδ : 0 < δ) (h₁ : OrbitTangent F₁ A₁ x δ K₁ K₁')
    (h₂ : OrbitTangent F₂ A₂ x δ K₂ K₂') (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₁' : 0 ≤ K₁')
    (hK₂' : 0 ≤ K₂')
    (hdata : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧
      ∃ n : ℕ, 0 < n ∧ (F₁ (t / n))^[n] x = (F₂ (t / n))^[n] x) :
    A₁ x = A₂ x := by
  have hle : ‖A₁ x - A₂ x‖ ≤ 0 := by
    refine le_zero_of_le_mul_small (Q := K₁ + K₂ + (K₁' + K₂') / 2) (by positivity) ?_
    intro ε hε
    obtain ⟨t, ht, htε, n, hn, heq⟩ := hdata (min ε δ) (lt_min hε hδ)
    refine ⟨t, ht, htε.trans_le (min_le_left _ _), ?_⟩
    have := h₁.stability h₂ hK₁ hK₂ hK₁' hK₂' ht (htε.le.trans (min_le_right _ _)) hn
    rw [heq, sub_self, norm_zero, zero_div, zero_add] at this
    exact this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- **Stability of limits.** If `F_i(t/n)^n x → S_i` as `n → ∞`, then
`‖A₁x − A₂x‖ ≤ ‖S₁ − S₂‖/t + t (K₁'+K₂')/2`: the tangency constants disappear. -/
theorem nonlinear_inverse_stability_of_limits {F₁ F₂ : ℝ → E → E} {A₁ A₂ : E → E} {x : E}
    {δ K₁ K₂ K₁' K₂' : ℝ} (h₁ : OrbitTangent F₁ A₁ x δ K₁ K₁')
    (h₂ : OrbitTangent F₂ A₂ x δ K₂ K₂') (hK₁' : 0 ≤ K₁') (hK₂' : 0 ≤ K₂')
    {t : ℝ} (ht : 0 < t) (htδ : t ≤ δ) {S₁ S₂ : E}
    (hS₁ : Tendsto (fun n : ℕ => (F₁ (t / n))^[n] x) atTop (𝓝 S₁))
    (hS₂ : Tendsto (fun n : ℕ => (F₂ (t / n))^[n] x) atTop (𝓝 S₂)) :
    ‖A₁ x - A₂ x‖ ≤ ‖S₁ - S₂‖ / t + t * ((K₁' + K₂') / 2) := by
  have hlim : Tendsto (fun n : ℕ => ‖(F₁ (t / n))^[n] x - (F₂ (t / n))^[n] x‖ / t
      + t * ((K₁ + K₂) / n + (K₁' + K₂') / 2)) atTop
      (𝓝 (‖S₁ - S₂‖ / t + t * (0 + (K₁' + K₂') / 2))) := by
    refine ((hS₁.sub hS₂).norm.div_const t).add (tendsto_const_nhds.mul ?_)
    exact (tendsto_const_div_atTop_nhds_zero_nat (K₁ + K₂)).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  exact h₁.stability_n h₂ hK₁' hK₂' ht htδ hn

/-- **Uniqueness from limits.** If the limits `S_i(t) = lim_n F_i(t/n)^n x` coincide at times
accumulating at `0`, then `A₁ x = A₂ x`. -/
theorem nonlinear_inverse_uniqueness_of_limits {F₁ F₂ : ℝ → E → E} {A₁ A₂ : E → E} {x : E}
    {δ K₁ K₂ K₁' K₂' : ℝ} (hδ : 0 < δ) (h₁ : OrbitTangent F₁ A₁ x δ K₁ K₁')
    (h₂ : OrbitTangent F₂ A₂ x δ K₂ K₂') (hK₁' : 0 ≤ K₁') (hK₂' : 0 ≤ K₂')
    (S₁ S₂ : ℝ → E)
    (hS₁ : ∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => (F₁ (t / n))^[n] x) atTop (𝓝 (S₁ t)))
    (hS₂ : ∀ t, 0 < t → t ≤ δ → Tendsto (fun n : ℕ => (F₂ (t / n))^[n] x) atTop (𝓝 (S₂ t)))
    (hagree : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ S₁ t = S₂ t) :
    A₁ x = A₂ x := by
  have hle : ‖A₁ x - A₂ x‖ ≤ 0 := by
    refine le_zero_of_le_mul_small (Q := (K₁' + K₂') / 2) (by positivity) ?_
    intro ε hε
    obtain ⟨t, ht, htε, heq⟩ := hagree (min ε δ) (lt_min hε hδ)
    have htδ : t ≤ δ := htε.le.trans (min_le_right _ _)
    refine ⟨t, ht, htε.trans_le (min_le_left _ _), ?_⟩
    have := nonlinear_inverse_stability_of_limits h₁ h₂ hK₁' hK₂' ht htδ (hS₁ t ht htδ)
      (hS₂ t ht htδ)
    rw [heq, sub_self, norm_zero, zero_div, zero_add] at this
    exact this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end Uniqueness

/-! ## 3. Flows of Lipschitz vector fields -/

section Flow

/-- `S` is a global flow of the vector field `A`: `S(0) y = y` and `∂ₛ S(s) y = A(S(s) y)`. -/
def IsFlow (A : E → E) (S : ℝ → E → E) : Prop :=
  ∀ y, S 0 y = y ∧ ∀ s, HasDerivAt (fun r => S r y) (A (S s y)) s

/-- Speed bound: `‖S(s) y − y‖ ≤ B s` if `‖A‖ ≤ B`. -/
theorem flow_displacement_le {A : E → E} {S : ℝ → E → E} (hS : IsFlow A S) {B : ℝ}
    (hB : ∀ z, ‖A z‖ ≤ B) (y : E) {s : ℝ} (hs : 0 ≤ s) : ‖S s y - y‖ ≤ B * s := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => S r y)
    (f' := fun r => A (S r y)) (a := 0) (b := s) (C := B)
    (fun r _ => ((hS y).2 r).hasDerivWithinAt) (fun r _ => hB _) s ⟨hs, le_rfl⟩
  simpa [(hS y).1] using h

/-- **Local defect of the flow**: `‖S(τ) y − y − τ A y‖ ≤ Λ B τ²` for a `Λ`-Lipschitz field
with `‖A‖ ≤ B`. -/
theorem flow_local_defect {A : E → E} {S : ℝ → E → E} (hS : IsFlow A S) {Λ : ℝ≥0}
    (hA : LipschitzWith Λ A) {B : ℝ} (hB : ∀ z, ‖A z‖ ≤ B) (y : E) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖S τ y - y - τ • A y‖ ≤ Λ * B * τ ^ 2 := by
  have hderiv : ∀ r ∈ Icc (0 : ℝ) τ, HasDerivWithinAt (fun r => S r y - y - r • A y)
      (A (S r y) - A y) (Icc 0 τ) r := by
    intro r _
    have := (((hS y).2 r).sub_const y).sub ((hasDerivAt_id r).smul_const (A y))
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have hbound : ∀ r ∈ Ico (0 : ℝ) τ, ‖A (S r y) - A y‖ ≤ Λ * B * τ := by
    intro r hr
    calc ‖A (S r y) - A y‖ ≤ Λ * ‖S r y - y‖ := hA.norm_sub_le _ _
      _ ≤ Λ * (B * r) := mul_le_mul_of_nonneg_left (flow_displacement_le hS hB y hr.1)
          Λ.coe_nonneg
      _ ≤ Λ * (B * τ) := by
          have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y)
          gcongr; exact hr.2.le
      _ = _ := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound τ ⟨hτ, le_rfl⟩
  simp only [(hS y).1, sub_self, zero_smul, sub_zero] at h
  calc _ ≤ _ := h
    _ = _ := by ring

/-- **Semigroup law** for the flow of a Lipschitz field: `S(s + r) y = S(s)(S(r) y)`. -/
theorem flow_semigroup {A : E → E} {S : ℝ → E → E} (hS : IsFlow A S) {Λ : ℝ≥0}
    (hA : LipschitzWith Λ A) (s r : ℝ) (y : E) : S (s + r) y = S s (S r y) := by
  have h := ODE_solution_unique_univ (v := fun _ => A) (s := fun _ => univ) (K := Λ) (t₀ := 0)
    (f := fun s => S (s + r) y) (g := fun s => S s (S r y))
    (fun _ => hA.lipschitzOnWith)
    (fun t => ⟨HasDerivAt.comp_add_const t r ((hS y).2 (t + r)), trivial⟩)
    (fun t => ⟨(hS (S r y)).2 t, trivial⟩)
    (by simp [(hS (S r y)).1])
  exact congrFun h s

/-- Iterates of the time-`τ` map: `S(τ)^k y = S(kτ) y`. -/
theorem flow_iterate {A : E → E} {S : ℝ → E → E} (hS : IsFlow A S) {Λ : ℝ≥0}
    (hA : LipschitzWith Λ A) (τ : ℝ) (y : E) : ∀ k : ℕ, (S τ)^[k] y = S (k * τ) y
  | 0 => by simp [(hS y).1]
  | k + 1 => by
    rw [Function.iterate_succ_apply', flow_iterate hS hA τ y k, ← flow_semigroup hS hA]
    congr 1; push_cast; ring

/-- **Uniqueness of the flow**: a Lipschitz field has at most one global flow. -/
theorem flow_unique {A : E → E} {S₁ S₂ : ℝ → E → E} (hS₁ : IsFlow A S₁) (hS₂ : IsFlow A S₂)
    {Λ : ℝ≥0} (hA : LipschitzWith Λ A) : S₁ = S₂ := by
  funext t y
  have h := ODE_solution_unique_univ (v := fun _ => A) (s := fun _ => univ) (K := Λ) (t₀ := 0)
    (f := fun s => S₁ s y) (g := fun s => S₂ s y)
    (fun _ => hA.lipschitzOnWith) (fun t => ⟨(hS₁ y).2 t, trivial⟩)
    (fun t => ⟨(hS₂ y).2 t, trivial⟩) (by simp [(hS₁ y).1, (hS₂ y).1])
  exact congrFun h t

/-- The flow is tangent to its field along every orbit: `OrbitTangent S A x δ (ΛB) (Λ B)`. -/
theorem flow_orbitTangent {A : E → E} {S : ℝ → E → E} (hS : IsFlow A S) {Λ : ℝ≥0}
    (hA : LipschitzWith Λ A) {B : ℝ} (hB : ∀ z, ‖A z‖ ≤ B) (x : E) (δ : ℝ) :
    OrbitTangent S A x δ (Λ * B) (Λ * B) := by
  refine ⟨fun τ hτ k _ => flow_local_defect hS hA hB _ hτ.le, fun τ hτ k _ => ?_⟩
  rw [flow_iterate hS hA]
  calc ‖A (S (k * τ) x) - A x‖ ≤ Λ * ‖S (k * τ) x - x‖ := hA.norm_sub_le _ _
    _ ≤ Λ * (B * (k * τ)) := mul_le_mul_of_nonneg_left
        (flow_displacement_le hS hB x (by positivity)) Λ.coe_nonneg
    _ = _ := by ring

/-- **Semigroup-level inverse stability** for flows of Lipschitz bounded fields:
`‖A₁x − A₂x‖ ≤ ‖S₁(t)x − S₂(t)x‖/t + t (Λ₁B₁ + Λ₂B₂)`. -/
theorem flow_inverse_stability {A₁ A₂ : E → E} {S₁ S₂ : ℝ → E → E} (hS₁ : IsFlow A₁ S₁)
    (hS₂ : IsFlow A₂ S₂) {Λ₁ Λ₂ : ℝ≥0} (hA₁ : LipschitzWith Λ₁ A₁) (hA₂ : LipschitzWith Λ₂ A₂)
    {B₁ B₂ : ℝ} (hB₁ : ∀ z, ‖A₁ z‖ ≤ B₁) (hB₂ : ∀ z, ‖A₂ z‖ ≤ B₂) (x : E) {t : ℝ} (ht : 0 < t) :
    ‖A₁ x - A₂ x‖ ≤ ‖S₁ t x - S₂ t x‖ / t + t * (Λ₁ * B₁ + Λ₂ * B₂) := by
  have e₁ := flow_local_defect hS₁ hA₁ hB₁ x ht.le
  have e₂ := flow_local_defect hS₂ hA₂ hB₂ x ht.le
  have hdec : t • (A₁ x - A₂ x) = (S₁ t x - S₂ t x) - (S₁ t x - x - t • A₁ x)
      + (S₂ t x - x - t • A₂ x) := by
    rw [smul_sub]; abel
  have hnorm : t * ‖A₁ x - A₂ x‖ ≤ ‖S₁ t x - S₂ t x‖ + Λ₁ * B₁ * t ^ 2 + Λ₂ * B₂ * t ^ 2 := by
    have h0 : ‖t • (A₁ x - A₂ x)‖ = t * ‖A₁ x - A₂ x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [← h0, hdec]
    calc _ ≤ ‖(S₁ t x - S₂ t x) - (S₁ t x - x - t • A₁ x)‖ + ‖S₂ t x - x - t • A₂ x‖ :=
          norm_add_le _ _
      _ ≤ ‖S₁ t x - S₂ t x‖ + ‖S₁ t x - x - t • A₁ x‖ + ‖S₂ t x - x - t • A₂ x‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by gcongr
  have key : ‖S₁ t x - S₂ t x‖ / t + t * (Λ₁ * B₁ + Λ₂ * B₂)
      = (‖S₁ t x - S₂ t x‖ + Λ₁ * B₁ * t ^ 2 + Λ₂ * B₂ * t ^ 2) / t := by
    field_simp; ring
  rw [key, le_div_iff₀ ht]
  linarith

/-- **Chernoff data determine the nonlinear flow.** Let `A₁, A₂` be Lipschitz with global flows
`S₁, S₂`. If at every point `x` the families `F_i` are tangent to `A_i` along the orbit of `x`
(constants and horizon may depend on `x`) and their Chernoff data at `x` coincide at times
accumulating at `0`, then `A₁ = A₂` and `S₁ = S₂`. -/
theorem chernoff_data_determine_flow {F₁ F₂ : ℝ → E → E} {A₁ A₂ : E → E}
    {S₁ S₂ : ℝ → E → E} (hS₁ : IsFlow A₁ S₁) (hS₂ : IsFlow A₂ S₂) {Λ : ℝ≥0}
    (hA₁ : LipschitzWith Λ A₁)
    (htan : ∀ x, ∃ δ K₁ K₂ K₁' K₂' : ℝ, 0 < δ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₁' ∧ 0 ≤ K₂' ∧
      OrbitTangent F₁ A₁ x δ K₁ K₁' ∧ OrbitTangent F₂ A₂ x δ K₂ K₂')
    (hdata : ∀ x, ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧
      ∃ n : ℕ, 0 < n ∧ (F₁ (t / n))^[n] x = (F₂ (t / n))^[n] x) :
    A₁ = A₂ ∧ S₁ = S₂ := by
  have hA : A₁ = A₂ := by
    funext x
    obtain ⟨δ, K₁, K₂, K₁', K₂', hδ, hK₁, hK₂, hK₁', hK₂', h₁, h₂⟩ := htan x
    exact nonlinear_inverse_chernoff_uniqueness hδ h₁ h₂ hK₁ hK₂ hK₁' hK₂' (hdata x)
  subst hA
  exact ⟨rfl, flow_unique hS₁ hS₂ hA₁⟩

end Flow

/-! ## 4. Explicit and implicit Euler; the nonlinear Chernoff rate -/

section Euler

/-- Explicit Euler step `y ↦ y + τ A y`. -/
def eulerStep (A : E → E) (τ : ℝ) (y : E) : E := y + τ • A y

/-- Orbit displacement for any one-step map with `‖F y − y‖ ≤ τ B`: `‖F^k x − x‖ ≤ kτB`. -/
theorem iterate_displacement_le (F : E → E) (x : E) {τ B : ℝ}
    (hF : ∀ y, ‖F y - y‖ ≤ τ * B) : ∀ k : ℕ, ‖F^[k] x - x‖ ≤ k * τ * B
  | 0 => by simp
  | k + 1 => by
    have ih := iterate_displacement_le F x hF k
    rw [Function.iterate_succ_apply']
    calc ‖F (F^[k] x) - x‖ = ‖(F (F^[k] x) - F^[k] x) + (F^[k] x - x)‖ := by
          congr 1; abel
      _ ≤ ‖F (F^[k] x) - F^[k] x‖ + ‖F^[k] x - x‖ := norm_add_le _ _
      _ ≤ τ * B + k * τ * B := add_le_add (hF _) ih
      _ = _ := by push_cast; ring

/-- Orbit regularity from a displacement bound and a Lipschitz field. -/
theorem orbit_regularity_of_displacement (F : E → E) (A : E → E) (x : E) {τ B : ℝ} {Λ : ℝ≥0}
    (hA : LipschitzWith Λ A) (hF : ∀ y, ‖F y - y‖ ≤ τ * B) (k : ℕ) :
    ‖A (F^[k] x) - A x‖ ≤ Λ * B * (k * τ) := by
  calc _ ≤ Λ * ‖F^[k] x - x‖ := hA.norm_sub_le _ _
    _ ≤ Λ * (k * τ * B) :=
        mul_le_mul_of_nonneg_left (iterate_displacement_le F x hF k) Λ.coe_nonneg
    _ = _ := by ring

/-- **Explicit Euler is tangent with `K = 0`, `K' = ΛB`.** -/
theorem eulerStep_orbitTangent {A : E → E} {Λ : ℝ≥0} (hA : LipschitzWith Λ A) {B : ℝ}
    (hB : ∀ z, ‖A z‖ ≤ B) (x : E) (δ : ℝ) :
    OrbitTangent (eulerStep A) A x δ 0 (Λ * B) := by
  refine ⟨fun τ _ k _ => by simp [eulerStep], fun τ hτ k _ => ?_⟩
  refine orbit_regularity_of_displacement _ A x hA (fun y => ?_) k
  simp only [eulerStep, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le]
  exact mul_le_mul_of_nonneg_left (hB y) hτ.le

/-- **Implicit Euler (resolvent) is tangent with `K = K' = ΛB`.** Any family `J` with
`J(τ) y = y + τ A(J(τ) y)` (the Crandall–Liggett resolvent `(I − τA)⁻¹`) qualifies. -/
theorem implicitEuler_orbitTangent {A : E → E} {Λ : ℝ≥0} (hA : LipschitzWith Λ A) {B : ℝ}
    (hB : ∀ z, ‖A z‖ ≤ B) (J : ℝ → E → E) (hJ : ∀ τ, 0 < τ → ∀ y, J τ y = y + τ • A (J τ y))
    (x : E) (δ : ℝ) : OrbitTangent J A x δ (Λ * B) (Λ * B) := by
  have hdisp : ∀ τ, 0 < τ → ∀ y, ‖J τ y - y‖ ≤ τ * B := by
    intro τ hτ y
    rw [hJ τ hτ y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.le]
    exact mul_le_mul_of_nonneg_left (hB _) hτ.le
  refine ⟨fun τ hτ k _ => ?_, fun τ hτ k _ =>
    orbit_regularity_of_displacement _ A x hA (hdisp τ hτ) k⟩
  set y := (J τ)^[k] x
  have hdec : J τ y - y - τ • A y = τ • (A (J τ y) - A y) := by
    conv_lhs => rw [hJ τ hτ y]
    rw [smul_sub]; abel
  rw [hdec, norm_smul, Real.norm_of_nonneg hτ.le]
  calc τ * ‖A (J τ y) - A y‖ ≤ τ * (Λ * ‖J τ y - y‖) :=
        mul_le_mul_of_nonneg_left (hA.norm_sub_le _ _) hτ.le
    _ ≤ τ * (Λ * (τ * B)) := by
        gcongr
        exact hdisp τ hτ y
    _ = _ := by ring

/-- **Lady Windermere's fan.** If `F` is `(1 + Lτ)`-Lipschitz and the local defect along the exact
orbit is `‖F(Φ^k x) − Φ(Φ^k x)‖ ≤ K τ²`, then `‖F^n x − Φ^n x‖ ≤ n K τ² e^{L nτ}`. -/
theorem lady_windermere (F Φ : E → E) (x : E) {L τ K : ℝ} (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hK : 0 ≤ K) (hF : ∀ y z, ‖F y - F z‖ ≤ (1 + L * τ) * ‖y - z‖) : ∀ n : ℕ,
    (∀ k < n, ‖F (Φ^[k] x) - Φ (Φ^[k] x)‖ ≤ K * τ ^ 2) →
    ‖F^[n] x - Φ^[n] x‖ ≤ n * K * τ ^ 2 * Real.exp (L * (n * τ))
  | 0, _ => by simp
  | n + 1, h => by
    have ih := lady_windermere F Φ x hL hτ hK hF n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hloc := h n (Nat.lt_succ_self n)
    have hexp : Real.exp (L * (((n + 1 : ℕ) : ℝ) * τ))
        = Real.exp (L * τ) * Real.exp (L * (n * τ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h1 : 1 + L * τ ≤ Real.exp (L * τ) := by linarith [Real.add_one_le_exp (L * τ)]
    have h2 : 1 ≤ Real.exp (L * (n * τ)) := Real.one_le_exp (by positivity)
    have hE : 0 ≤ (n : ℝ) * K * τ ^ 2 * Real.exp (L * (n * τ)) := by positivity
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hexp]
    calc ‖F (F^[n] x) - Φ (Φ^[n] x)‖
        = ‖(F (F^[n] x) - F (Φ^[n] x)) + (F (Φ^[n] x) - Φ (Φ^[n] x))‖ := by congr 1; abel
      _ ≤ ‖F (F^[n] x) - F (Φ^[n] x)‖ + ‖F (Φ^[n] x) - Φ (Φ^[n] x)‖ := norm_add_le _ _
      _ ≤ (1 + L * τ) * ‖F^[n] x - Φ^[n] x‖ + K * τ ^ 2 := add_le_add (hF _ _) hloc
      _ ≤ Real.exp (L * τ) * ((n : ℝ) * K * τ ^ 2 * Real.exp (L * (n * τ)))
          + K * τ ^ 2 * (Real.exp (L * τ) * Real.exp (L * (n * τ))) := by
          refine add_le_add (mul_le_mul h1 ih (norm_nonneg _) (Real.exp_pos _).le) ?_
          have : 1 ≤ Real.exp (L * τ) * Real.exp (L * (n * τ)) :=
            one_le_mul_of_one_le_of_one_le (by linarith [h1, mul_nonneg hL hτ]) h2
          have hKt : 0 ≤ K * τ ^ 2 := by positivity
          nlinarith
      _ = _ := by push_cast; ring

/-- **Nonlinear Chernoff rate `O(1/n)`.** Let `S` be a family of maps with
`S(τ)^n x = S(nτ) x`. If `F(τ)` is `(1 + Lτ)`-Lipschitz and consistent of order one,
`‖F(τ) y − S(τ) y‖ ≤ K τ²`, then `‖F(t/n)^n x − S(t) x‖ ≤ K t² e^{Lt} / n`. -/
theorem nonlinear_chernoff_rate (F S : ℝ → E → E) (x : E) {L K t : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n)
    (hF : ∀ y z, ‖F (t / n) y - F (t / n) z‖ ≤ (1 + L * (t / n)) * ‖y - z‖)
    (hcons : ∀ y, ‖F (t / n) y - S (t / n) y‖ ≤ K * (t / n) ^ 2)
    (hsemi : (S (t / n))^[n] x = S t x) :
    ‖(F (t / n))^[n] x - S t x‖ ≤ K * t ^ 2 * Real.exp (L * t) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := lady_windermere (F (t / n)) (S (t / n)) x hL (div_nonneg ht hn'.le) hK hF n
    (fun k _ => hcons _)
  rw [hsemi] at h
  have e1 : (n : ℝ) * (t / n) = t := by field_simp
  have e2 : (n : ℝ) * K * (t / n) ^ 2 = K * t ^ 2 / n := by field_simp
  rw [e1, e2] at h
  calc _ ≤ K * t ^ 2 / n * Real.exp (L * t) := h
    _ = _ := by ring

/-- **Explicit Euler rate** for a `Λ`-Lipschitz field with `‖A‖ ≤ B`:
`‖(I + (t/n) A)^n x − S(t) x‖ ≤ Λ B t² e^{Λt} / n`. -/
theorem explicit_euler_rate {A : E → E} {S : ℝ → E → E} (hS : IsFlow A S) {Λ : ℝ≥0}
    (hA : LipschitzWith Λ A) {B : ℝ} (hB : ∀ z, ‖A z‖ ≤ B) (x : E) {t : ℝ} (ht : 0 ≤ t)
    {n : ℕ} (hn : 0 < n) :
    ‖(eulerStep A (t / n))^[n] x - S t x‖ ≤ Λ * B * t ^ 2 * Real.exp (Λ * t) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hτ : 0 ≤ t / n := div_nonneg ht hn'.le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  refine nonlinear_chernoff_rate (eulerStep A) S x Λ.coe_nonneg (by positivity) ht hn
    (fun y z => ?_) (fun y => ?_) ?_
  · have hdec : eulerStep A (t / n) y - eulerStep A (t / n) z
        = (y - z) + (t / n) • (A y - A z) := by
      simp only [eulerStep, smul_sub]; abel
    rw [hdec]
    calc _ ≤ ‖y - z‖ + ‖(t / n) • (A y - A z)‖ := norm_add_le _ _
      _ ≤ ‖y - z‖ + (t / n) * (Λ * ‖y - z‖) := by
          rw [norm_smul, Real.norm_of_nonneg hτ]
          gcongr
          exact hA.norm_sub_le _ _
      _ = _ := by ring
  · have h := flow_local_defect hS hA hB y hτ
    rw [← norm_neg]
    calc ‖-(eulerStep A (t / n) y - S (t / n) y)‖ = ‖S (t / n) y - y - (t / n) • A y‖ := by
          congr 1; simp only [eulerStep]; abel
      _ ≤ _ := h
  · rw [flow_iterate hS hA]
    congr 1; field_simp

end Euler

/-! ## 5. Sharpness: orbit regularity cannot be dropped -/

section Sharpness

/-- The nonexpansive reflection family `F(τ) y = τ a − y` on `ℝ`. -/
def flipFamily (a τ y : ℝ) : ℝ := τ * a - y

/-- The discontinuous field `A(0) = a`, `A(y) = −a` for `y ≠ 0`. -/
noncomputable def flipField (a y : ℝ) : ℝ := if y = 0 then a else -a

lemma flipFamily_involutive (a τ : ℝ) : ∀ y, flipFamily a τ (flipFamily a τ y) = y := by
  intro y; simp [flipFamily]

lemma flipFamily_iterate_even (a τ : ℝ) (m : ℕ) (y : ℝ) : (flipFamily a τ)^[2 * m] y = y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, Function.iterate_add_apply, ih]
    simp [flipFamily_involutive]

lemma flipFamily_orbit (a τ : ℝ) : ∀ k : ℕ,
    (flipFamily a τ)^[k] 0 = 0 ∨ (flipFamily a τ)^[k] 0 = τ * a
  | 0 => Or.inl rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    rcases flipFamily_orbit a τ k with h | h <;> rw [h] <;> simp [flipFamily]

/-- **Orbit regularity is necessary.** For `a ≠ 0` the nonexpansive family `F₂(τ) y = τa − y`
on `ℝ` is exactly tangent (`K = 0`) along every orbit of `0` to the field `A₂ = flipField a`,
and `F₁ = id` is exactly tangent to `A₁ = 0`; their Chernoff data at `0` coincide at every
time `t` along every even `n`; nevertheless `A₁ 0 = 0 ≠ a = A₂ 0`. Orbit regularity fails for
`A₂`: `|A₂(F₂(τ) 0) − A₂ 0| = 2|a|` for every `τ > 0`. -/
theorem orbit_regularity_necessary {a : ℝ} (ha : a ≠ 0) :
    (∀ τ y z, ‖flipFamily a τ y - flipFamily a τ z‖ = ‖y - z‖) ∧
    (∀ τ k, ‖flipFamily a τ ((flipFamily a τ)^[k] 0) - (flipFamily a τ)^[k] 0
        - τ • flipField a ((flipFamily a τ)^[k] 0)‖ = 0) ∧
    (∀ τ y : ℝ, ‖id y - y - τ • (0 : ℝ)‖ = 0) ∧
    (∀ t : ℝ, ∀ m : ℕ, (flipFamily a (t / (2 * m)))^[2 * m] 0 = (id : ℝ → ℝ)^[2 * m] 0) ∧
    flipField a 0 ≠ 0 ∧
    (∀ τ, 0 < τ → ‖flipField a (flipFamily a τ 0) - flipField a 0‖ = 2 * ‖a‖) := by
  refine ⟨fun τ y z => ?_, fun τ k => ?_, fun τ y => by simp, fun t m => ?_, ?_, fun τ hτ => ?_⟩
  · simp only [flipFamily]
    rw [show τ * a - y - (τ * a - z) = -(y - z) by ring, norm_neg]
  · rcases flipFamily_orbit a τ k with h | h <;> rw [h]
    · simp [flipFamily, flipField]
    · by_cases h0 : τ * a = 0
      · simp [flipFamily, flipField, h0]
      · simp [flipFamily, flipField, h0]
  · rw [flipFamily_iterate_even, Function.iterate_id, id]
  · simp [flipField, ha]
  · have h0 : flipFamily a τ 0 ≠ 0 := by
      simp only [flipFamily, sub_zero]; exact mul_ne_zero hτ.ne' ha
    rw [flipField, flipField, if_neg h0, if_pos rfl]
    rw [show -a - a = -(2 * a) by ring, norm_neg, norm_mul, Real.norm_two]

end Sharpness

end ChernoffProductNotes.InverseChernoffNonlinearGeneral
