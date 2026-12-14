import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Fréchet calculus of Chernoff powers, the discrete adjoint, d'Alembert's cosine shift and the
# Cole–Hopf semigroup

* **Fréchet derivative of `G ↦ Gⁿ`** on a Banach algebra: `chernoffFrechet F n H =
  ∑_{j<n} F^{n−1−j} H F^j`, `‖chernoffFrechet F n‖ ≤ n‖F‖^{n−1}`, `hasFDerivAt_chernoff_pow`;
  the exact non-commutative recursion of the quadratic remainder (`chernoffRemainder_succ`), a
  formal counterexample to the naive recursion (`chernoffRemainder_succ_naive_false`), and the
  sharp bound `‖R_n‖ ≤ n(n−1)/2 · max(‖F‖, ‖F+H‖)^{n−2} ‖H‖²`.
* **Back-in-time adjoint** on a Hilbert space (`chernoff_back_in_time_adjoint`), the derivative of
  the final-time misfit `½‖Gⁿu₀ − u_obs‖²`, the Duhamel limit of the discrete sensitivity
  (`inverse_chernoff_duhamel_convergence`) and identifiability of the perturbation.
* **d'Alembert's cosine shift** `S_h f = ½(f(·+h) + f(·−h))` on `ℝ →ᵇ ℝ`: the wave recurrence
  `u(t+τ) + u(t−τ) = 2S_{cτ}u(t)`, the product law, the Chebyshev identity `S_{nh} = T_n(S_h)`,
  exactness of the leapfrog scheme and finite propagation speed.
* **Cole–Hopf semigroup** on `X →ᵇ ℝ`: for a Markov operator `P`,
  `CH_P u = −ν log P(e^{−u/ν})` is monotone, translation-equivariant, `1`-Lipschitz, satisfies
  `CH_P ∘ CH_Q = CH_{PQ}`, and Chernoff convergence of `P` transfers to `CH_P`.

References: P. R. Chernoff, J. Funct. Anal. 2 (1968); E. Hopf, Comm. Pure Appl. Math. 3 (1950);
J. D. Cole, Quart. Appl. Math. 9 (1951).
-/

open Filter Topology Set Asymptotics BoundedContinuousFunction
open scoped ComplexConjugate

namespace ChernoffProductNotes.FrechetColeHopf

/-! ## Part I. The Fréchet derivative of the Chernoff power on a Banach space -/

section Frechet

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The Chernoff differential `H ↦ ∑_{j<n} F^(n-1-j) * H * F^j`. -/
noncomputable def chernoffFrechet (F : E →L[𝕜] E) (n : ℕ) :
    (E →L[𝕜] E) →L[𝕜] (E →L[𝕜] E) :=
  ∑ j ∈ Finset.range n, ContinuousLinearMap.mulLeftRight 𝕜 (E →L[𝕜] E) (F ^ (n - 1 - j)) (F ^ j)

theorem chernoffFrechet_apply (F H : E →L[𝕜] E) (n : ℕ) :
    chernoffFrechet F n H = ∑ j ∈ Finset.range n, F ^ (n - 1 - j) * H * F ^ j := by
  simp [chernoffFrechet, ContinuousLinearMap.sum_apply]

theorem norm_opPow_le (F : E →L[𝕜] E) : ∀ k : ℕ, ‖F ^ k‖ ≤ ‖F‖ ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_opPow_le F k) (norm_nonneg _))

/-- Operator-norm bound `‖chernoffFrechet F n‖ ≤ n ‖F‖^(n-1)`. -/
theorem norm_chernoffFrechet_le (F : E →L[𝕜] E) (n : ℕ) :
    ‖chernoffFrechet F n‖ ≤ (n : ℝ) * ‖F‖ ^ (n - 1) := by
  unfold chernoffFrechet
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range n,
      ‖ContinuousLinearMap.mulLeftRight 𝕜 (E →L[𝕜] E) (F ^ (n - 1 - j)) (F ^ j)‖
        ≤ ‖F‖ ^ (n - 1) := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    calc _ ≤ ‖F ^ (n - 1 - j)‖ * ‖F ^ j‖ :=
          ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le 𝕜 _ _ _
      _ ≤ ‖F‖ ^ (n - 1 - j) * ‖F‖ ^ j :=
          mul_le_mul (norm_opPow_le F _) (norm_opPow_le F _) (norm_nonneg _) (by positivity)
      _ = ‖F‖ ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  calc _ ≤ ∑ _j ∈ Finset.range n, ‖F‖ ^ (n - 1) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * ‖F‖ ^ (n - 1) := by simp

theorem chernoffFrechet_zero (F : E →L[𝕜] E) : chernoffFrechet F 0 = 0 := by
  simp [chernoffFrechet]

theorem chernoffFrechet_succ (F H : E →L[𝕜] E) (n : ℕ) :
    chernoffFrechet F (n + 1) H = F * chernoffFrechet F n H + H * F ^ n := by
  rw [chernoffFrechet_apply, chernoffFrechet_apply, Finset.sum_range_succ, Finset.mul_sum]
  have hlast : n + 1 - 1 - n = 0 := by omega
  rw [hlast, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ']
  simp only [mul_assoc]

/-- The second-order remainder `R_n(F,H) = (F+H)^n - F^n - chernoffFrechet F n H`. -/
noncomputable def chernoffRemainder (F H : E →L[𝕜] E) (n : ℕ) : E →L[𝕜] E :=
  (F + H) ^ n - F ^ n - chernoffFrechet F n H

/-- **Exact non-commutative recursion of the remainder.** -/
theorem chernoffRemainder_succ (F H : E →L[𝕜] E) (n : ℕ) :
    chernoffRemainder F H (n + 1)
      = F * chernoffRemainder F H n + H * ((F + H) ^ n - F ^ n) := by
  unfold chernoffRemainder
  rw [chernoffFrechet_succ, pow_succ' (F + H), pow_succ' F]
  simp only [add_mul, mul_sub]
  abel

theorem chernoffRemainder_zero (F H : E →L[𝕜] E) : chernoffRemainder F H 0 = 0 := by
  simp [chernoffRemainder, chernoffFrechet_zero]

theorem chernoffRemainder_one (F H : E →L[𝕜] E) : chernoffRemainder F H 1 = 0 := by
  rw [chernoffRemainder_succ, chernoffRemainder_zero]; simp

theorem chernoffRemainder_two (F H : E →L[𝕜] E) : chernoffRemainder F H 2 = H * H := by
  rw [chernoffRemainder_succ, chernoffRemainder_one]; simp

/-- Telescoping bound `‖(F+H)^(n+1) - F^(n+1)‖ ≤ (n+1) M^n ‖H‖`. -/
theorem norm_pow_sub_pow_le (F H : E →L[𝕜] E) {M : ℝ} (hF : ‖F‖ ≤ M) (hFH : ‖F + H‖ ≤ M) :
    ∀ n : ℕ, ‖(F + H) ^ (n + 1) - F ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * M ^ n * ‖H‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hF
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
      have hid : (F + H) ^ (k + 1 + 1) - F ^ (k + 1 + 1)
          = (F + H) * ((F + H) ^ (k + 1) - F ^ (k + 1)) + H * F ^ (k + 1) := by
        rw [pow_succ' (F + H), pow_succ' F]
        simp only [add_mul, mul_sub]
        abel
      have hFk : ‖F ^ (k + 1)‖ ≤ M ^ (k + 1) :=
        (norm_opPow_le F _).trans (pow_le_pow_left₀ (norm_nonneg _) hF _)
      rw [hid]
      calc ‖(F + H) * ((F + H) ^ (k + 1) - F ^ (k + 1)) + H * F ^ (k + 1)‖
          ≤ ‖F + H‖ * ‖(F + H) ^ (k + 1) - F ^ (k + 1)‖ + ‖H‖ * ‖F ^ (k + 1)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ M * (((k : ℝ) + 1) * M ^ k * ‖H‖) + ‖H‖ * M ^ (k + 1) := by
            gcongr
        _ = (((k + 1 : ℕ) : ℝ) + 1) * M ^ (k + 1) * ‖H‖ := by push_cast; ring

theorem norm_remainder_succ_succ_le (F H : E →L[𝕜] E) {M : ℝ} (hF : ‖F‖ ≤ M)
    (hFH : ‖F + H‖ ≤ M) : ∀ n : ℕ,
    ‖chernoffRemainder F H (n + 2)‖ ≤ (((n : ℝ) + 2) * ((n : ℝ) + 1) / 2) * M ^ n * ‖H‖ ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hF
  intro n
  induction n with
  | zero =>
      rw [chernoffRemainder_two]
      simpa [sq] using norm_mul_le H H
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, chernoffRemainder_succ]
      have htel := norm_pow_sub_pow_le F H hF hFH (k + 1)
      calc ‖F * chernoffRemainder F H (k + 2) + H * ((F + H) ^ (k + 2) - F ^ (k + 2))‖
          ≤ ‖F‖ * ‖chernoffRemainder F H (k + 2)‖ + ‖H‖ * ‖(F + H) ^ (k + 2) - F ^ (k + 2)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ M * ((((k : ℝ) + 2) * ((k : ℝ) + 1) / 2) * M ^ k * ‖H‖ ^ 2)
            + ‖H‖ * ((((k + 1 : ℕ) : ℝ) + 1) * M ^ (k + 1) * ‖H‖) := by
            gcongr
        _ = ((((k + 1 : ℕ) : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 1) / 2) * M ^ (k + 1) * ‖H‖ ^ 2 := by
            push_cast; ring

theorem half_mul_pred_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | k
  · simp
  · push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

/-- **Quadratic remainder estimate** for the Chernoff power. -/
theorem chernoff_pow_quadratic_remainder (F H : E →L[𝕜] E) (n : ℕ) :
    ‖(F + H) ^ n - F ^ n - chernoffFrechet F n H‖
      ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * (max ‖F‖ ‖F + H‖) ^ (n - 2) * ‖H‖ ^ 2 := by
  change ‖chernoffRemainder F H n‖ ≤ _
  rcases n with _ | _ | k
  · simp [chernoffRemainder_zero]
  · simp [chernoffRemainder_one]
  · have h := norm_remainder_succ_succ_le F H (le_max_left ‖F‖ ‖F + H‖)
      (le_max_right ‖F‖ ‖F + H‖) k
    have hk : k + 1 + 1 - 2 = k := by omega
    rw [hk]
    calc _ ≤ (((k : ℝ) + 2) * ((k : ℝ) + 1) / 2) * (max ‖F‖ ‖F + H‖) ^ k * ‖H‖ ^ 2 := h
      _ = _ := by push_cast; ring

/-- For two contractions the remainder has no exponential growth: `≤ n(n-1)/2 · ‖H‖²`. -/
theorem chernoff_pow_quadratic_remainder_contraction (F H : E →L[𝕜] E) (hF : ‖F‖ ≤ 1)
    (hFH : ‖F + H‖ ≤ 1) (n : ℕ) :
    ‖(F + H) ^ n - F ^ n - chernoffFrechet F n H‖ ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * ‖H‖ ^ 2 := by
  refine (chernoff_pow_quadratic_remainder F H n).trans ?_
  have hmax : max ‖F‖ ‖F + H‖ ≤ 1 := max_le hF hFH
  have hp : (max ‖F‖ ‖F + H‖) ^ (n - 2) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) hmax
  have h0 := half_mul_pred_nonneg n
  calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * (max ‖F‖ ‖F + H‖) ^ (n - 2) * ‖H‖ ^ 2
      ≤ ((n : ℝ) * ((n : ℝ) - 1) / 2) * 1 * ‖H‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **The Fréchet derivative of `G ↦ Gⁿ`.** -/
theorem hasFDerivAt_chernoff_pow (F : E →L[𝕜] E) (n : ℕ) :
    HasFDerivAt (fun G : E →L[𝕜] E => G ^ n) (chernoffFrechet F n) F := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [isLittleO_iff]
  intro c hc
  set a : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 2 with ha
  have ha0 : 0 ≤ a := half_mul_pred_nonneg n
  set K : ℝ := a * (‖F‖ + 1) ^ (n - 2) + 1 with hK
  have hK0 : 0 < K := by positivity
  have hball : Metric.ball (0 : E →L[𝕜] E) (min 1 (c / K)) ∈ 𝓝 (0 : E →L[𝕜] E) :=
    Metric.ball_mem_nhds _ (lt_min one_pos (div_pos hc hK0))
  filter_upwards [hball] with H hH
  rw [Metric.mem_ball, dist_zero_right] at hH
  have hH1 : ‖H‖ < 1 := lt_of_lt_of_le hH (min_le_left _ _)
  have hHc : ‖H‖ < c / K := lt_of_lt_of_le hH (min_le_right _ _)
  have hmax : max ‖F‖ ‖F + H‖ ≤ ‖F‖ + 1 := by
    refine max_le (by linarith) ?_
    calc ‖F + H‖ ≤ ‖F‖ + ‖H‖ := norm_add_le _ _
      _ ≤ ‖F‖ + 1 := by linarith
  have hrem := chernoff_pow_quadratic_remainder F H n
  have hpow : (max ‖F‖ ‖F + H‖) ^ (n - 2) ≤ (‖F‖ + 1) ^ (n - 2) :=
    pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) hmax _
  calc ‖(F + H) ^ n - F ^ n - chernoffFrechet F n H‖
      ≤ a * (max ‖F‖ ‖F + H‖) ^ (n - 2) * ‖H‖ ^ 2 := hrem
    _ ≤ a * (‖F‖ + 1) ^ (n - 2) * ‖H‖ ^ 2 := by gcongr
    _ ≤ K * ‖H‖ * ‖H‖ := by
        rw [hK]; nlinarith [norm_nonneg H, sq_nonneg ‖H‖]
    _ ≤ K * (c / K) * ‖H‖ := by
        gcongr
    _ = c * ‖H‖ := by field_simp

/-- **Formal counterexample** to the variant recursion
`R_{n+1} = (F+H) * R_n + H * ((F+H)^n - F^n)`: on `E = ℝ` with `F = 0`, `H = 1`, `n = 2`. -/
theorem chernoffRemainder_succ_naive_false :
    ¬ (∀ (F H : ℝ →L[ℝ] ℝ) (n : ℕ),
        chernoffRemainder F H (n + 1)
          = (F + H) * chernoffRemainder F H n + H * ((F + H) ^ n - F ^ n)) := by
  intro h
  have h2 := h 0 1 2
  rw [chernoffRemainder_succ, chernoffRemainder_two] at h2
  have hR3 : (0 : ℝ →L[ℝ] ℝ) * (1 * 1) + 1 * ((0 + 1) ^ 2 - 0 ^ 2)
      = (0 + 1) * (1 * 1) + 1 * ((0 + 1) ^ 2 - 0 ^ 2) := h2
  have h1 := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) hR3
  norm_num at h1

end Frechet

/-! ## Part II. The back-in-time adjoint identity on a Hilbert space -/

section Adjoint

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Forward Chernoff orbit `j ↦ Fʲ u₀`. -/
noncomputable def forwardOrbit (F : 𝓗 →L[ℂ] 𝓗) (u₀ : 𝓗) (j : ℕ) : 𝓗 := (F ^ j) u₀

/-- Backward (adjoint) orbit `j ↦ (F*)^(n-1-j) ψ`. -/
noncomputable def adjointOrbit (F : 𝓗 →L[ℂ] 𝓗) (ψ : 𝓗) (n j : ℕ) : 𝓗 :=
  ((star F) ^ (n - 1 - j)) ψ

/-- Backward recursion of the adjoint orbit (valid for `j + 1 < n`). -/
theorem adjointOrbit_succ (F : 𝓗 →L[ℂ] 𝓗) (ψ : 𝓗) {n j : ℕ} (hj : j + 1 < n) :
    adjointOrbit F ψ n j = star F (adjointOrbit F ψ n (j + 1)) := by
  unfold adjointOrbit
  rw [show n - 1 - j = (n - 1 - (j + 1)) + 1 by omega, pow_succ']
  rfl

theorem adjointOrbit_last (F : 𝓗 →L[ℂ] 𝓗) (ψ : 𝓗) {n : ℕ} (hn : 1 ≤ n) :
    adjointOrbit F ψ n (n - 1) = ψ := by
  unfold adjointOrbit
  rw [show n - 1 - (n - 1) = 0 by omega, pow_zero]
  rfl

theorem inner_opPow_apply (F : 𝓗 →L[ℂ] 𝓗) (k : ℕ) (v ψ : 𝓗) :
    inner ℂ ((F ^ k) v) ψ = inner ℂ v (((star F) ^ k) ψ) := by
  rw [← star_pow, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **Exact discrete adjoint-state identity** (no discretisation error). -/
theorem chernoff_back_in_time_adjoint (F H : 𝓗 →L[ℂ] 𝓗) (n : ℕ) (u₀ ψ : 𝓗) :
    inner ℂ ((chernoffFrechet F n H) u₀) ψ
      = ∑ j ∈ Finset.range n, inner ℂ (H (forwardOrbit F u₀ j)) (adjointOrbit F ψ n j) := by
  rw [chernoffFrechet_apply, ContinuousLinearMap.sum_apply, sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, inner_opPow_apply]
  rfl

/-- **Gradient of the final-time misfit** `J(G) = ½ ‖Gⁿ u₀ − u_obs‖²` along `H` at `F`:
its derivative is `Re ⟪(chernoffFrechet F n H) u₀, ψ⟫` with `ψ = Fⁿ u₀ − u_obs`. -/
theorem hasDerivAt_chernoff_misfit (F H : 𝓗 →L[ℂ] 𝓗) (n : ℕ) (u₀ u_obs : 𝓗) :
    HasDerivAt (fun ε : ℝ => (1 / 2 : ℝ) * ‖((F + ε • H) ^ n) u₀ - u_obs‖ ^ 2)
      (Complex.re (inner ℂ ((chernoffFrechet F n H) u₀) ((F ^ n) u₀ - u_obs))) 0 := by
  set ev : (𝓗 →L[ℂ] 𝓗) →L[ℝ] 𝓗 :=
    (ContinuousLinearMap.apply ℂ 𝓗 u₀).restrictScalars ℝ with hev
  have hline : HasDerivAt (fun ε : ℝ => F + ε • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const H).const_add F
  have hpow : HasFDerivAt (fun G : 𝓗 →L[ℂ] 𝓗 => G ^ n)
      ((chernoffFrechet F n).restrictScalars ℝ) (F + (0 : ℝ) • H) := by
    simpa using (hasFDerivAt_chernoff_pow F n).restrictScalars ℝ
  have hcomp := hpow.comp_hasDerivAt (0 : ℝ) hline
  have hg : HasDerivAt (fun ε : ℝ => ((F + ε • H) ^ n) u₀ - u_obs)
      ((chernoffFrechet F n H) u₀) 0 := by
    have h := (ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp).sub_const u_obs
    simpa [hev] using h
  have hinner := hg.inner ℂ hg
  have hre := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hinner
  have hfun : (fun ε : ℝ => (1 / 2 : ℝ) * ‖((F + ε • H) ^ n) u₀ - u_obs‖ ^ 2)
      = fun ε : ℝ => (1 / 2 : ℝ) * Complex.reCLM
          (inner ℂ (((F + ε • H) ^ n) u₀ - u_obs) (((F + ε • H) ^ n) u₀ - u_obs)) := by
    funext ε
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hfun]
  refine (hre.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  simp only [Function.comp_apply, Complex.reCLM_apply, zero_smul, add_zero, Complex.add_re]
  rw [← inner_conj_symm ((chernoffFrechet F n H) u₀), Complex.conj_re]
  ring

/-- Directional derivative of the misfit as a limit of difference quotients, expressed through
the back-in-time adjoint series. -/
theorem tendsto_chernoff_misfit_slope (F H : 𝓗 →L[ℂ] 𝓗) (n : ℕ) (u₀ u_obs : 𝓗) :
    Tendsto (fun ε : ℝ => ε⁻¹ * ((1 / 2 : ℝ) * ‖((F + ε • H) ^ n) u₀ - u_obs‖ ^ 2
        - (1 / 2 : ℝ) * ‖(F ^ n) u₀ - u_obs‖ ^ 2)) (𝓝[≠] 0)
      (𝓝 (Complex.re (∑ j ∈ Finset.range n,
        inner ℂ (H (forwardOrbit F u₀ j)) (adjointOrbit F ((F ^ n) u₀ - u_obs) n j)))) := by
  have h := (hasDerivAt_chernoff_misfit F H n u₀ u_obs).tendsto_slope_zero
  rw [chernoff_back_in_time_adjoint] at h
  simpa [smul_eq_mul] using h

end Adjoint

/-! ## Part III. Riemann sums, the Duhamel limit and identifiability -/

section Duhamel

/-- Left Riemann sums along the anti-diagonal `s ↦ (s, t − s)` of a function continuous on the
square `[0,t]²` converge to the integral. -/
theorem riemann_antidiagonal_tendsto (g : ℝ × ℝ → ℂ) {t : ℝ} (ht : 0 < t)
    (hg : ContinuousOn g (Icc 0 t ×ˢ Icc 0 t)) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        ((t / n : ℝ) : ℂ) * g ((j : ℝ) * (t / n), t - ((j : ℝ) + 1) * (t / n)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, g (s, t - s))) := by
  set K : Set (ℝ × ℝ) := Icc 0 t ×ˢ Icc 0 t with hKdef
  set f : ℝ → ℂ := fun s => g (s, t - s) with hfdef
  have hmaps : MapsTo (fun s : ℝ => (s, t - s)) (Icc 0 t) K := by
    intro s hs
    exact ⟨hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have hfc : ContinuousOn f (Icc 0 t) :=
    hg.comp (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn hmaps
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (t + 1) := by positivity
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg) _ hε'
  obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  set τ : ℝ := t / n with hτdef
  have hτ : 0 < τ := div_pos ht hnR
  have hτδ : τ < δ := by
    rw [hτdef, div_lt_iff₀ hnR]
    have h1 : t < δ * N := by rw [div_lt_iff₀ hδ] at hN; linarith
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hnN
    nlinarith
  have hnτ : (n : ℝ) * τ = t := by rw [hτdef]; field_simp
  set a : ℕ → ℝ := fun k => (k : ℝ) * τ with hadef
  have ha_succ : ∀ k : ℕ, a (k + 1) = (k : ℝ) * τ + τ := by intro k; simp [hadef]; ring
  have hsub : ∀ k < n, Icc (a k) (a (k + 1)) ⊆ Icc 0 t := by
    intro k hk s hs
    have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    refine ⟨le_trans (by positivity) hs.1, le_trans hs.2 ?_⟩
    rw [ha_succ]; nlinarith
  have hint : ∀ k < n, IntervalIntegrable f MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k hk
    refine (hfc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by rw [ha_succ]; simp only [hadef]; linarith)]
    exact hsub k hk
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [hadef]
  have han : a n = t := by simp only [hadef]; exact hnτ
  rw [ha0, han] at hsplit
  rw [dist_eq_norm, ← hsplit, ← Finset.sum_sub_distrib]
  have hpiece : ∀ k ∈ Finset.range n,
      ‖((t / n : ℝ) : ℂ) * g ((k : ℝ) * (t / n), t - ((k : ℝ) + 1) * (t / n))
        - ∫ s in a k..a (k + 1), f s‖ ≤ ε / (t + 1) * τ := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    set c : ℂ := g ((k : ℝ) * τ, t - ((k : ℝ) + 1) * τ) with hc
    have hconst : ((t / n : ℝ) : ℂ) * c = ∫ _s in a k..a (k + 1), c := by
      rw [intervalIntegral.integral_const, ha_succ, Complex.real_smul]
      simp only [hadef]
      congr 2; ring
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint k hk')]
    have hlen : |a (k + 1) - a k| = τ := by
      rw [ha_succ]; simp only [hadef]; rw [show (k : ℝ) * τ + τ - (k : ℝ) * τ = τ by ring]
      exact abs_of_pos hτ
    rw [← hlen]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => ?_)
    rw [uIoc_of_le (by rw [ha_succ]; simp only [hadef]; linarith)] at hs
    have hs' : s ∈ Icc (a k) (a (k + 1)) := ⟨hs.1.le, hs.2⟩
    have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk'
    have hp : ((k : ℝ) * τ, t - ((k : ℝ) + 1) * τ) ∈ K := by
      refine ⟨⟨by positivity, ?_⟩, ⟨?_, ?_⟩⟩
      · nlinarith
      · nlinarith
      · nlinarith
    have hq : (s, t - s) ∈ K := hmaps (hsub k hk' hs')
    have hdist : dist ((k : ℝ) * τ, t - ((k : ℝ) + 1) * τ) (s, t - s) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : (k : ℝ) * τ < s := by simpa [hadef] using hs.1
      have h2 : s ≤ (k : ℝ) * τ + τ := by rw [← ha_succ]; exact hs.2
      refine max_lt ?_ ?_
      · rw [abs_lt]; constructor <;> linarith
      · rw [abs_lt]; constructor <;> linarith
    have := hU _ hp _ hq hdist
    rw [dist_eq_norm] at this
    exact this.le
  calc ‖∑ k ∈ Finset.range n, (((t / n : ℝ) : ℂ) * g ((k : ℝ) * (t / n), t - ((k : ℝ) + 1) * (t / n))
        - ∫ s in a k..a (k + 1), f s)‖
      ≤ ∑ k ∈ Finset.range n, ‖((t / n : ℝ) : ℂ) * g ((k : ℝ) * (t / n), t - ((k : ℝ) + 1) * (t / n))
        - ∫ s in a k..a (k + 1), f s‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, ε / (t + 1) * τ := Finset.sum_le_sum hpiece
    _ = ε / (t + 1) * t := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hnτ]; ring
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

theorem semigroup_pow_eq (S : ℝ → 𝓗 →L[ℂ] 𝓗) (hS0 : S 0 = 1)
    (hSmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → S (s + r) = S s * S r) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ j : ℕ, S τ ^ j = S ((j : ℝ) * τ)
  | 0 => by simp [hS0]
  | j + 1 => by
      rw [pow_succ, semigroup_pow_eq S hS0 hSmul hτ j, ← hSmul _ _ (by positivity) hτ]
      congr 1; push_cast; ring

/-- **Convergence of the discrete Chernoff sensitivity to the Duhamel integral.**
For a contraction semigroup `S` with continuous forward orbit `s ↦ S s u₀` and continuous adjoint
orbit `s ↦ S(s)* ψ` on `[0,t]`, and perturbed steps `H_n = (t/n) ΔL + Err n` with
`‖Err n‖ ≤ C/n²`, `⟪(chernoffFrechet (S(t/n)) n H_n) u₀, ψ⟫ → ∫₀ᵗ ⟪ΔL S(s) u₀, S(t−s)* ψ⟫ ds`. -/
theorem inverse_chernoff_duhamel_convergence (S : ℝ → 𝓗 →L[ℂ] 𝓗) (hS0 : S 0 = 1)
    (hSmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → S (s + r) = S s * S r)
    (hSnorm : ∀ s : ℝ, 0 ≤ s → ‖S s‖ ≤ 1) {t : ℝ} (ht : 0 < t) (u₀ ψ : 𝓗)
    (hcu : ContinuousOn (fun s => S s u₀) (Icc 0 t))
    (hcψ : ContinuousOn (fun s => star (S s) ψ) (Icc 0 t))
    (ΔL : 𝓗 →L[ℂ] 𝓗) (Err : ℕ → 𝓗 →L[ℂ] 𝓗) (C : ℝ)
    (hErr : ∀ n : ℕ, ‖Err n‖ ≤ C / (n : ℝ) ^ 2) :
    Tendsto (fun n : ℕ => inner ℂ
        ((chernoffFrechet (S (t / n)) n (((t / n : ℝ) : ℂ) • ΔL + Err n)) u₀) ψ)
      atTop (𝓝 (∫ s in (0 : ℝ)..t, inner ℂ (ΔL (S s u₀)) (star (S (t - s)) ψ))) := by
  set g : ℝ × ℝ → ℂ := fun p => inner ℂ (ΔL (S p.1 u₀)) (star (S p.2) ψ) with hgdef
  have hgc : ContinuousOn g (Icc 0 t ×ˢ Icc 0 t) := by
    refine ContinuousOn.inner ?_ ?_
    · exact ΔL.continuous.comp_continuousOn
        (hcu.comp continuous_fst.continuousOn (fun p hp => hp.1))
    · exact hcψ.comp continuous_snd.continuousOn (fun p hp => hp.2)
  have hR := riemann_antidiagonal_tendsto g ht hgc
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hErr 1)
    simpa using this
  -- the error term
  have hB : Tendsto (fun n : ℕ => inner ℂ ((chernoffFrechet (S (t / n)) n (Err n)) u₀) ψ)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (C * ‖u₀‖ * ‖ψ‖) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hSn : ‖S (t / n)‖ ≤ 1 := hSnorm _ (by positivity)
    have hD : ‖chernoffFrechet (S (t / n)) n‖ ≤ n := by
      refine (norm_chernoffFrechet_le _ n).trans ?_
      have : ‖S (t / n)‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hSn
      nlinarith
    calc ‖inner ℂ ((chernoffFrechet (S (t / n)) n (Err n)) u₀) ψ‖
        ≤ ‖(chernoffFrechet (S (t / n)) n (Err n)) u₀‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ ≤ (‖chernoffFrechet (S (t / n)) n‖ * ‖Err n‖ * ‖u₀‖) * ‖ψ‖ := by
          gcongr
          exact ((chernoffFrechet (S (t / n)) n (Err n)).le_opNorm u₀).trans
            (by gcongr; exact (chernoffFrechet (S (t / n)) n).le_opNorm _)
      _ ≤ ((n : ℝ) * (C / (n : ℝ) ^ 2) * ‖u₀‖) * ‖ψ‖ := by
          gcongr
          · exact hErr n
      _ = (C * ‖u₀‖ * ‖ψ‖) / (n : ℝ) := by field_simp
  -- the main term equals the Riemann sum
  have hmain : ∀ n : ℕ, 1 ≤ n →
      inner ℂ ((chernoffFrechet (S (t / n)) n (((t / n : ℝ) : ℂ) • ΔL + Err n)) u₀) ψ
        = (∑ j ∈ Finset.range n,
            ((t / n : ℝ) : ℂ) * g ((j : ℝ) * (t / n), t - ((j : ℝ) + 1) * (t / n)))
          + inner ℂ ((chernoffFrechet (S (t / n)) n (Err n)) u₀) ψ := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hτ : (0 : ℝ) ≤ t / n := by positivity
    rw [map_add, ContinuousLinearMap.add_apply, inner_add_left, map_smul,
      ContinuousLinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal,
      chernoff_back_in_time_adjoint, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j < n := Finset.mem_range.mp hj
    congr 1
    simp only [hgdef, forwardOrbit, adjointOrbit]
    rw [semigroup_pow_eq S hS0 hSmul hτ j, ← star_pow, semigroup_pow_eq S hS0 hSmul hτ]
    congr 3
    have hcast : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; ring
    rw [hcast]
    field_simp
    ring
  have hsum := hR.add hB
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (hmain n hn).symm

/-- **Identifiability of the generator perturbation** from the continuous (Duhamel)
linearised responses at all small times. -/
theorem inverse_chernoff_unique_identifiability (S : ℝ → 𝓗 →L[ℂ] 𝓗) (hS0 : S 0 = 1)
    {T : ℝ} (hT : 0 < T)
    (hcu : ∀ u : 𝓗, ContinuousOn (fun s => S s u) (Icc 0 T))
    (hcψ : ∀ ψ : 𝓗, ContinuousOn (fun s => star (S s) ψ) (Icc 0 T))
    (ΔL₁ ΔL₂ : 𝓗 →L[ℂ] 𝓗)
    (hresp : ∀ t : ℝ, 0 < t → t ≤ T → ∀ u₀ ψ : 𝓗,
      ∫ s in (0 : ℝ)..t, inner ℂ (ΔL₁ (S s u₀)) (star (S (t - s)) ψ)
        = ∫ s in (0 : ℝ)..t, inner ℂ (ΔL₂ (S s u₀)) (star (S (t - s)) ψ)) :
    ΔL₁ = ΔL₂ := by
  set D := ΔL₁ - ΔL₂ with hDdef
  have hinner : ∀ u₀ ψ : 𝓗, inner ℂ (D u₀) ψ = 0 := by
    intro u₀ ψ
    set g : ℝ × ℝ → ℂ := fun p => inner ℂ (D (S p.1 u₀)) (star (S p.2) ψ) with hgdef
    have hgc : ContinuousOn g (Icc 0 T ×ˢ Icc 0 T) := by
      refine ContinuousOn.inner ?_ ?_
      · exact D.continuous.comp_continuousOn
          ((hcu u₀).comp continuous_fst.continuousOn (fun p hp => hp.1))
      · exact (hcψ ψ).comp continuous_snd.continuousOn (fun p hp => hp.2)
    have hmaps : ∀ {t : ℝ}, t ≤ T → MapsTo (fun s : ℝ => (s, t - s)) (Icc 0 t) (Icc 0 T ×ˢ Icc 0 T) := by
      intro t htT s hs
      exact ⟨⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
    have hfc : ∀ {t : ℝ}, t ≤ T → ContinuousOn (fun s => g (s, t - s)) (Icc 0 t) := by
      intro t htT
      exact hgc.comp (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn
        (hmaps htT)
    have hzero : ∀ t : ℝ, 0 < t → t ≤ T → ∫ s in (0 : ℝ)..t, g (s, t - s) = 0 := by
      intro t ht htT
      have h1 : ContinuousOn (fun s => inner ℂ (ΔL₁ (S s u₀)) (star (S (t - s)) ψ)) (Icc 0 t) := by
        refine ContinuousOn.inner ?_ ?_
        · exact ΔL₁.continuous.comp_continuousOn ((hcu u₀).mono (Icc_subset_Icc le_rfl htT))
        · exact (hcψ ψ).comp (continuous_const.sub continuous_id).continuousOn
            (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have h2 : ContinuousOn (fun s => inner ℂ (ΔL₂ (S s u₀)) (star (S (t - s)) ψ)) (Icc 0 t) := by
        refine ContinuousOn.inner ?_ ?_
        · exact ΔL₂.continuous.comp_continuousOn ((hcu u₀).mono (Icc_subset_Icc le_rfl htT))
        · exact (hcψ ψ).comp (continuous_const.sub continuous_id).continuousOn
            (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      have hI1 := h1.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.le
      have hI2 := h2.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.le
      have heq : (fun s => g (s, t - s)) = fun s =>
          inner ℂ (ΔL₁ (S s u₀)) (star (S (t - s)) ψ)
            - inner ℂ (ΔL₂ (S s u₀)) (star (S (t - s)) ψ) := by
        funext s
        simp only [hgdef, hDdef, ContinuousLinearMap.sub_apply, inner_sub_left]
      rw [heq, intervalIntegral.integral_sub hI1 hI2, hresp t ht htT u₀ ψ, sub_self]
    have hg00 : g (0, 0) = inner ℂ (D u₀) ψ := by
      simp [hgdef, hS0]
    have hcont : ContinuousWithinAt g (Icc 0 T ×ˢ Icc 0 T) (0, 0) :=
      hgc _ ⟨⟨le_rfl, hT.le⟩, ⟨le_rfl, hT.le⟩⟩
    rw [← hg00]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
    set t : ℝ := min (δ / 2) T with htdef
    have ht0 : 0 < t := lt_min (by positivity) hT
    have htT : t ≤ T := min_le_right _ _
    have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hbound : ∀ s ∈ uIoc 0 t, ‖g (s, t - s) - g (0, 0)‖ ≤ ε := by
      intro s hs
      rw [uIoc_of_le ht0.le] at hs
      have hmem := hmaps htT ⟨hs.1.le, hs.2⟩
      have hd : dist (s, t - s) (0, 0) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
        refine max_lt ?_ ?_
        · rw [abs_of_pos hs.1]; linarith [hs.2]
        · rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
      have := hball hmem hd
      rw [dist_eq_norm] at this
      exact this.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [intervalIntegral.integral_sub ((hfc htT).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht0.le)
      intervalIntegrable_const, hzero t ht0 htT, intervalIntegral.integral_const, zero_sub,
      norm_neg, norm_smul, Real.norm_eq_abs, sub_zero, abs_of_pos ht0] at hint
    have := le_of_mul_le_mul_left (by linarith : t * ‖g (0, 0)‖ ≤ t * ε) ht0
    linarith
  ext u
  have h := hinner u (D u)
  rw [inner_self_eq_zero] at h
  have : ΔL₁ u - ΔL₂ u = 0 := by simpa [hDdef] using h
  exact sub_eq_zero.mp this

/-- **Identifiability from the discrete Chernoff sensitivities.** If the discrete linearised
Chernoff responses `⟪(chernoffFrechet (S(t/n)) n ((t/n) ΔLᵢ)) u₀, ψ⟫` coincide for all `n`, all
`t ∈ (0, T]` and all `u₀, ψ`, then `ΔL₁ = ΔL₂`. -/
theorem inverse_chernoff_unique_from_discrete (S : ℝ → 𝓗 →L[ℂ] 𝓗) (hS0 : S 0 = 1)
    (hSmul : ∀ s r : ℝ, 0 ≤ s → 0 ≤ r → S (s + r) = S s * S r)
    (hSnorm : ∀ s : ℝ, 0 ≤ s → ‖S s‖ ≤ 1) {T : ℝ} (hT : 0 < T)
    (hcu : ∀ u : 𝓗, ContinuousOn (fun s => S s u) (Icc 0 T))
    (hcψ : ∀ ψ : 𝓗, ContinuousOn (fun s => star (S s) ψ) (Icc 0 T))
    (ΔL₁ ΔL₂ : 𝓗 →L[ℂ] 𝓗)
    (hresp : ∀ t : ℝ, 0 < t → t ≤ T → ∀ u₀ ψ : 𝓗, ∀ n : ℕ,
      inner ℂ ((chernoffFrechet (S (t / n)) n (((t / n : ℝ) : ℂ) • ΔL₁)) u₀) ψ
        = inner ℂ ((chernoffFrechet (S (t / n)) n (((t / n : ℝ) : ℂ) • ΔL₂)) u₀) ψ) :
    ΔL₁ = ΔL₂ := by
  refine inverse_chernoff_unique_identifiability S hS0 hT hcu hcψ ΔL₁ ΔL₂ ?_
  intro t ht htT u₀ ψ
  have hcu' := (hcu u₀).mono (Icc_subset_Icc le_rfl htT)
  have hcψ' := (hcψ ψ).mono (Icc_subset_Icc le_rfl htT)
  have h1 := inverse_chernoff_duhamel_convergence S hS0 hSmul hSnorm ht u₀ ψ hcu' hcψ' ΔL₁
    (fun _ => 0) 0 (fun n => by simp)
  have h2 := inverse_chernoff_duhamel_convergence S hS0 hSmul hSnorm ht u₀ ψ hcu' hcψ' ΔL₂
    (fun _ => 0) 0 (fun n => by simp)
  simp only [add_zero] at h1 h2
  refine tendsto_nhds_unique h1 (h2.congr (fun n => ?_))
  exact (hresp t ht htT u₀ ψ n).symm

end Duhamel

/-! ## Part IV. The d'Alembert cosine shift on `ℝ →ᵇ ℝ` -/

/-- Translation `f ↦ f(· + h)` on bounded continuous functions. -/
noncomputable def transl (h : ℝ) (f : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  f.compContinuous ⟨fun x => x + h, by fun_prop⟩

@[simp] theorem transl_apply (h : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) : transl h f x = f (x + h) := rfl

/-- The symmetric (cosine) shift `S_h f = (f(· + h) + f(· − h)) / 2` as a bounded operator. -/
noncomputable def symShiftL (h : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => (1 / 2 : ℝ) • (transl h f + transl (-h) f)
      map_add' := fun f g => by ext x; simp; ring
      map_smul' := fun c f => by ext x; simp; ring }
    1 (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BoundedContinuousFunction.coe_smul,
        BoundedContinuousFunction.coe_add, Pi.smul_apply, Pi.add_apply, transl_apply,
        smul_eq_mul, Real.norm_eq_abs]
      have h1 : |f (x + h)| ≤ ‖f‖ := by simpa using f.norm_coe_le_norm (x + h)
      have h2 : |f (x + -h)| ≤ ‖f‖ := by simpa using f.norm_coe_le_norm (x + -h)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := abs_add_le (f (x + h)) (f (x + -h))
      linarith)

@[simp] theorem symShiftL_apply (h : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    symShiftL h f x = (f (x + h) + f (x - h)) / 2 := by
  simp [symShiftL, sub_eq_add_neg]; ring

theorem norm_symShiftL_le (h : ℝ) : ‖symShiftL h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem symShiftL_neg (h : ℝ) : symShiftL (-h) = symShiftL h := by
  ext f x; simp; ring

theorem symShiftL_zero : symShiftL 0 = 1 := by
  ext f x; simp

/-- **d'Alembert two-step recurrence, exact for every step `τ`.** For the solution
`u(t) = (f(· + ct) + f(· − ct))/2` of `u_tt = c² u_xx`, `u_t(0) = 0`:
`u(t + τ) + u(t − τ) = 2 • S_{cτ} (u t)`. -/
theorem dalembert_chebyshev_wave_recurrence (c t τ : ℝ) (f : ℝ →ᵇ ℝ) :
    symShiftL (c * (t + τ)) f + symShiftL (c * (t - τ)) f
      = (2 : ℝ) • symShiftL (c * τ) (symShiftL (c * t) f) := by
  ext x
  simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, symShiftL_apply,
    BoundedContinuousFunction.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [show x + c * τ + c * t = x + c * (t + τ) by ring, show x + c * τ - c * t = x - c * (t - τ) by ring,
    show x - c * τ + c * t = x + c * (t - τ) by ring, show x - c * τ - c * t = x - c * (t + τ) by ring]
  ring

/-- Product law of cosine shifts: `S_a S_b = ½ (S_{a+b} + S_{a−b})`. -/
theorem symShiftL_mul_symShiftL (a b : ℝ) :
    symShiftL a * symShiftL b = (1 / 2 : ℝ) • (symShiftL (a + b) + symShiftL (a - b)) := by
  ext f x
  simp only [ContinuousLinearMap.mul_apply, symShiftL_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, BoundedContinuousFunction.coe_smul,
    BoundedContinuousFunction.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [show x + a + b = x + (a + b) by ring, show x + a - b = x + (a - b) by ring,
    show x - a + b = x - (a - b) by ring, show x - a - b = x - (a + b) by ring]
  ring

/-- **Operator Chebyshev law**: `S_{n h} = T_n(S_h)` for the Chebyshev polynomials of the first
kind; the operator form of `cos((n+1)θ) + cos((n−1)θ) = 2 cos θ cos(nθ)`. -/
theorem symShiftL_chebyshev (h : ℝ) (n : ℕ) :
    symShiftL ((n : ℝ) * h) = Polynomial.aeval (symShiftL h) (Polynomial.Chebyshev.T ℝ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [symShiftL_zero]
    | 1 => simp
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have hT : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)
          = 2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)
            - Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        have := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
        push_cast
        rw [show (k : ℤ) + 2 = (k : ℤ) + 2 from rfl] at this
        simpa [add_assoc] using this
      rw [hT, map_sub, map_mul, map_mul, Polynomial.aeval_X, ← h1, ← h0]
      have hprod := symShiftL_mul_symShiftL h (((k + 1 : ℕ) : ℝ) * h)
      rw [show (Polynomial.aeval (symShiftL h)) (2 : Polynomial ℝ) = 2 from map_ofNat _ 2,
        mul_assoc, hprod, show h - ((k + 1 : ℕ) : ℝ) * h = -((k : ℝ) * h) by push_cast; ring,
        symShiftL_neg, show h + ((k + 1 : ℕ) : ℝ) * h = ((k + 2 : ℕ) : ℝ) * h by push_cast; ring,
        two_mul, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
      abel

/-- The two-step leapfrog scheme `u_{n+2} = 2 S_{cτ} u_{n+1} − u_n`, `u_0 = f`, `u_1 = S_{cτ} f`. -/
noncomputable def leapfrog (c τ : ℝ) (f : ℝ →ᵇ ℝ) : ℕ → (ℝ →ᵇ ℝ)
  | 0 => f
  | 1 => symShiftL (c * τ) f
  | n + 2 => (2 : ℝ) • symShiftL (c * τ) (leapfrog c τ f (n + 1)) - leapfrog c τ f n

/-- **Dispersionless leapfrog**: the scheme reproduces the d'Alembert solution exactly,
`u_n = u(nτ)`, for every `τ`. -/
theorem leapfrog_eq_dalembert (c τ : ℝ) (f : ℝ →ᵇ ℝ) (n : ℕ) :
    leapfrog c τ f n = symShiftL (c * ((n : ℝ) * τ)) f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [leapfrog, symShiftL_zero]
    | 1 => simp [leapfrog]
    | k + 2 =>
      rw [leapfrog, ih (k + 1) (by omega), ih k (by omega)]
      have hrec := dalembert_chebyshev_wave_recurrence c (((k + 1 : ℕ) : ℝ) * τ) τ f
      rw [← hrec, show ((k + 1 : ℕ) : ℝ) * τ - τ = (k : ℝ) * τ by push_cast; ring,
        show ((k + 1 : ℕ) : ℝ) * τ + τ = ((k + 2 : ℕ) : ℝ) * τ by push_cast; ring]
      abel

/-- **Finite propagation speed** of the leapfrog scheme: `u_n(x)` depends only on the data on
`[x − |c n τ|, x + |c n τ|]`. -/
theorem leapfrog_finite_speed (c τ : ℝ) (f g : ℝ →ᵇ ℝ) (n : ℕ) (x : ℝ)
    (hfg : ∀ y, |y - x| ≤ |c * ((n : ℝ) * τ)| → f y = g y) :
    leapfrog c τ f n x = leapfrog c τ g n x := by
  rw [leapfrog_eq_dalembert, leapfrog_eq_dalembert, symShiftL_apply, symShiftL_apply,
    hfg (x + c * ((n : ℝ) * τ)) (by simp), hfg (x - c * ((n : ℝ) * τ)) (by simp)]

/-! ## Part V. The nonlinear Chernoff–Cole–Hopf semigroup for HJB on `X →ᵇ ℝ` -/

section ColeHopf

variable {X : Type*} [TopologicalSpace X]

/-- A Markov (Chernoff) operator on `X →ᵇ ℝ`: linear, positivity preserving, `P 1 = 1`. -/
structure MarkovOperator (X : Type*) [TopologicalSpace X] where
  toCLM : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)
  map_one : toCLM 1 = 1
  nonneg : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ toCLM f x

namespace MarkovOperator

variable (P Q : MarkovOperator X)

theorem mono {f g : X →ᵇ ℝ} (h : ∀ x, f x ≤ g x) (x : X) : P.toCLM f x ≤ P.toCLM g x := by
  have := P.nonneg (g - f) (fun y => by simp [h y]) x
  rw [map_sub, BoundedContinuousFunction.coe_sub, Pi.sub_apply, sub_nonneg] at this
  exact this

theorem map_const (c : ℝ) : P.toCLM (BoundedContinuousFunction.const X c) = BoundedContinuousFunction.const X c := by
  have : BoundedContinuousFunction.const X c = c • (1 : X →ᵇ ℝ) := by ext; simp
  rw [this, map_smul, P.map_one]

theorem bounds {f : X →ᵇ ℝ} {m M : ℝ} (hm : ∀ x, m ≤ f x) (hM : ∀ x, f x ≤ M) (x : X) :
    m ≤ P.toCLM f x ∧ P.toCLM f x ≤ M := by
  have h1 := P.mono (f := BoundedContinuousFunction.const X m) (g := f) (by simpa using hm) x
  have h2 := P.mono (f := f) (g := BoundedContinuousFunction.const X M) (by simpa using hM) x
  rw [map_const] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- Composition of Markov operators. -/
noncomputable def comp : MarkovOperator X where
  toCLM := P.toCLM.comp Q.toCLM
  map_one := by simp [Q.map_one, P.map_one]
  nonneg f hf x := P.nonneg _ (Q.nonneg f hf) x

/-- The identity Markov operator. -/
noncomputable def id : MarkovOperator X where
  toCLM := ContinuousLinearMap.id ℝ _
  map_one := rfl
  nonneg _ hf := hf

/-- Powers of a Markov operator. -/
noncomputable def pow : ℕ → MarkovOperator X
  | 0 => MarkovOperator.id
  | n + 1 => P.comp (pow n)

theorem pow_toCLM (n : ℕ) : (P.pow n).toCLM = P.toCLM ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change P.toCLM.comp (P.pow n).toCLM = P.toCLM ^ (n + 1)
    rw [ih, pow_succ']; rfl

end MarkovOperator

/-- `x ↦ exp(−u x / ν)` as a bounded continuous function. -/
noncomputable def expNeg (ν : ℝ) (u : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.exp (-u x / ν), by fun_prop⟩
    (2 * Real.exp (‖u‖ / |ν|)) (fun x y => by
      have hb : ∀ z, |Real.exp (-u z / ν)| ≤ Real.exp (‖u‖ / |ν|) := by
        intro z
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        calc -u z / ν ≤ |-u z / ν| := le_abs_self _
          _ = |u z| / |ν| := by rw [abs_div, abs_neg]
          _ ≤ ‖u‖ / |ν| := by
              gcongr
              simpa using u.norm_coe_le_norm z
      simp only [Real.dist_eq]
      calc |Real.exp (-u x / ν) - Real.exp (-u y / ν)|
          ≤ |Real.exp (-u x / ν)| + |Real.exp (-u y / ν)| := abs_sub _ _
        _ ≤ Real.exp (‖u‖ / |ν|) + Real.exp (‖u‖ / |ν|) := add_le_add (hb x) (hb y)
        _ = 2 * Real.exp (‖u‖ / |ν|) := by ring)

@[simp] theorem expNeg_apply (ν : ℝ) (u : X →ᵇ ℝ) (x : X) : expNeg ν u x = Real.exp (-u x / ν) := rfl

theorem expNeg_bounds {ν : ℝ} (hν : 0 < ν) (u : X →ᵇ ℝ) (x : X) :
    Real.exp (-‖u‖ / ν) ≤ expNeg ν u x ∧ expNeg ν u x ≤ Real.exp (‖u‖ / ν) := by
  have hux : |u x| ≤ ‖u‖ := by simpa using u.norm_coe_le_norm x
  rw [abs_le] at hux
  rw [expNeg_apply]
  constructor
  · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hν.le)
  · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hν.le)

/-- **Two-sided positivity**: `exp(−‖u‖/ν) ≤ P(e^{−u/ν}) x ≤ exp(‖u‖/ν)`. -/
theorem markov_expNeg_bounds (P : MarkovOperator X) {ν : ℝ} (hν : 0 < ν) (u : X →ᵇ ℝ) (x : X) :
    Real.exp (-‖u‖ / ν) ≤ P.toCLM (expNeg ν u) x ∧ P.toCLM (expNeg ν u) x ≤ Real.exp (‖u‖ / ν) :=
  P.bounds (fun y => (expNeg_bounds hν u y).1) (fun y => (expNeg_bounds hν u y).2) x

theorem markov_expNeg_pos (P : MarkovOperator X) {ν : ℝ} (hν : 0 < ν) (u : X →ᵇ ℝ) (x : X) :
    0 < P.toCLM (expNeg ν u) x :=
  lt_of_lt_of_le (Real.exp_pos _) (markov_expNeg_bounds P hν u x).1

theorem log_markov_expNeg_bounds (P : MarkovOperator X) {ν : ℝ} (hν : 0 < ν) (u : X →ᵇ ℝ) (x : X) :
    -‖u‖ / ν ≤ Real.log (P.toCLM (expNeg ν u) x) ∧ Real.log (P.toCLM (expNeg ν u) x) ≤ ‖u‖ / ν := by
  have hpos := markov_expNeg_pos P hν u x
  obtain ⟨h1, h2⟩ := markov_expNeg_bounds P hν u x
  constructor
  · rw [← Real.log_exp (-‖u‖ / ν)]; exact Real.log_le_log (Real.exp_pos _) h1
  · rw [← Real.log_exp (‖u‖ / ν)]; exact Real.log_le_log hpos h2

/-- **The Cole–Hopf (Bellman) nonlinear Chernoff operator** `u ↦ −ν log P(e^{−u/ν})`. -/
noncomputable def coleHopf {ν : ℝ} (hν : 0 < ν) (P : MarkovOperator X) (u : X →ᵇ ℝ) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => -ν * Real.log (P.toCLM (expNeg ν u) x),
      continuous_const.mul ((P.toCLM (expNeg ν u)).continuous.log
        (fun x => (markov_expNeg_pos P hν u x).ne'))⟩
    (2 * ‖u‖) (fun x y => by
      have hb : ∀ z, |-ν * Real.log (P.toCLM (expNeg ν u) z)| ≤ ‖u‖ := by
        intro z
        obtain ⟨h1, h2⟩ := log_markov_expNeg_bounds P hν u z
        rw [abs_mul, abs_neg, abs_of_pos hν]
        have : |Real.log (P.toCLM (expNeg ν u) z)| ≤ ‖u‖ / ν := by
          rw [abs_le]; constructor <;> [linarith [show -‖u‖ / ν = -(‖u‖ / ν) by ring]; exact h2]
        calc ν * |Real.log (P.toCLM (expNeg ν u) z)| ≤ ν * (‖u‖ / ν) := by gcongr
          _ = ‖u‖ := by field_simp
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      calc _ ≤ |-ν * Real.log (P.toCLM (expNeg ν u) x)| + |-ν * Real.log (P.toCLM (expNeg ν u) y)| :=
            abs_sub _ _
        _ ≤ ‖u‖ + ‖u‖ := add_le_add (hb x) (hb y)
        _ = 2 * ‖u‖ := by ring)

@[simp] theorem coleHopf_apply {ν : ℝ} (hν : 0 < ν) (P : MarkovOperator X) (u : X →ᵇ ℝ) (x : X) :
    coleHopf hν P u x = -ν * Real.log (P.toCLM (expNeg ν u) x) := rfl

/-- `e^{−CH(u)/ν} = P(e^{−u/ν})`: the Cole–Hopf transform linearises the nonlinear operator. -/
theorem expNeg_coleHopf {ν : ℝ} (hν : 0 < ν) (P : MarkovOperator X) (u : X →ᵇ ℝ) :
    expNeg ν (coleHopf hν P u) = P.toCLM (expNeg ν u) := by
  ext x
  rw [expNeg_apply, coleHopf_apply,
    show -(-ν * Real.log (P.toCLM (expNeg ν u) x)) / ν = Real.log (P.toCLM (expNeg ν u) x) by
      field_simp,
    Real.exp_log (markov_expNeg_pos P hν u x)]

/-- **Nonlinear semigroup law**: `CH_{P∘Q} = CH_P ∘ CH_Q`. -/
theorem coleHopf_comp {ν : ℝ} (hν : 0 < ν) (P Q : MarkovOperator X) (u : X →ᵇ ℝ) :
    coleHopf hν (P.comp Q) u = coleHopf hν P (coleHopf hν Q u) := by
  ext x
  rw [coleHopf_apply, coleHopf_apply, expNeg_coleHopf]
  rfl

theorem coleHopf_id {ν : ℝ} (hν : 0 < ν) (u : X →ᵇ ℝ) : coleHopf hν MarkovOperator.id u = u := by
  ext x
  rw [coleHopf_apply]
  change -ν * Real.log (expNeg ν u x) = u x
  rw [expNeg_apply, Real.log_exp]
  field_simp

/-- **Iterated nonlinear Chernoff = linear Chernoff power**: `(CH_P)^[n] = CH_{Pⁿ}`. -/
theorem coleHopf_iterate {ν : ℝ} (hν : 0 < ν) (P : MarkovOperator X) (n : ℕ) (u : X →ᵇ ℝ) :
    (coleHopf hν P)^[n] u = coleHopf hν (P.pow n) u := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, MarkovOperator.pow, coleHopf_id]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, MarkovOperator.pow, coleHopf_comp]

/-- **Comparison principle** (monotonicity). -/
theorem coleHopf_mono {ν : ℝ} (hν : 0 < ν) (P : MarkovOperator X) {u v : X →ᵇ ℝ}
    (huv : ∀ x, u x ≤ v x) (x : X) : coleHopf hν P u x ≤ coleHopf hν P v x := by
  have hev : ∀ y, expNeg ν v y ≤ expNeg ν u y := by
    intro y
    rw [expNeg_apply, expNeg_apply]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [huv y]) hν.le)
  have hP := P.mono hev x
  rw [coleHopf_apply, coleHopf_apply]
  have hlog := Real.log_le_log (markov_expNeg_pos P hν v x) hP
  nlinarith

/-- **Constants commute** with the Cole–Hopf operator. -/
theorem coleHopf_add_const {ν : ℝ} (hν : 0 < ν) (P : MarkovOperator X) (u : X →ᵇ ℝ) (c : ℝ) :
    coleHopf hν P (u + BoundedContinuousFunction.const X c)
      = coleHopf hν P u + BoundedContinuousFunction.const X c := by
  have hexp : expNeg ν (u + BoundedContinuousFunction.const X c) = Real.exp (-c / ν) • expNeg ν u := by
    ext y
    simp only [expNeg_apply, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.const_apply, BoundedContinuousFunction.coe_smul, Pi.smul_apply,
      smul_eq_mul, ← Real.exp_add]
    congr 1; ring
  ext x
  rw [coleHopf_apply, hexp, map_smul, BoundedContinuousFunction.coe_add, Pi.add_apply,
    coleHopf_apply, BoundedContinuousFunction.const_apply, BoundedContinuousFunction.coe_smul,
    Pi.smul_apply, smul_eq_mul, Real.log_mul (Real.exp_pos _).ne' (markov_expNeg_pos P hν u x).ne',
    Real.log_exp]
  field_simp
  ring

/-- **Sup-norm nonexpansiveness**: `‖CH u − CH v‖ ≤ ‖u − v‖`. -/
theorem coleHopf_lipschitz {ν : ℝ} (hν : 0 < ν) (P : MarkovOperator X) (u v : X →ᵇ ℝ) :
    ‖coleHopf hν P u - coleHopf hν P v‖ ≤ ‖u - v‖ := by
  set d := ‖u - v‖
  have hpt : ∀ x, |u x - v x| ≤ d := fun x => by
    simpa using (u - v).norm_coe_le_norm x
  have h1 : ∀ x, coleHopf hν P u x ≤ coleHopf hν P v x + d := by
    intro x
    have := coleHopf_mono hν P (u := u) (v := v + BoundedContinuousFunction.const X d)
      (fun y => by simp; linarith [(abs_le.mp (hpt y)).2]) x
    rw [coleHopf_add_const] at this
    simpa using this
  have h2 : ∀ x, coleHopf hν P v x ≤ coleHopf hν P u x + d := by
    intro x
    have := coleHopf_mono hν P (u := v) (v := u + BoundedContinuousFunction.const X d)
      (fun y => by simp; linarith [(abs_le.mp (hpt y)).1]) x
    rw [coleHopf_add_const] at this
    simpa using this
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h1 x, h2 x]

/-- Elementary logarithm estimate: `|log a − log b| ≤ |a − b| / m` for `a, b ≥ m > 0`. -/
theorem abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have ha0 : 0 < a := lt_of_lt_of_le hm ha
  have hb0 : 0 < b := lt_of_lt_of_le hm hb
  have k1 : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha0.ne' hb0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [sub_div, div_self hb0.ne'] at *
    linarith
  have k2 : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [sub_div, div_self ha0.ne'] at *
    linarith
  have e1 : (a - b) / b ≤ |a - b| / m := by
    calc (a - b) / b ≤ |a - b| / b := by gcongr; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  have e2 : (b - a) / a ≤ |a - b| / m := by
    calc (b - a) / a ≤ |a - b| / a := by gcongr; rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |a - b| / m := by gcongr
  rw [abs_le]; constructor <;> linarith

/-- **Nonlinear error transfer**: for Markov `A, B`,
`‖CH_A u − CH_B u‖ ≤ ν e^{‖u‖/ν} ‖(A − B)(e^{−u/ν})‖`. -/
theorem coleHopf_sub_le {ν : ℝ} (hν : 0 < ν) (A B : MarkovOperator X) (u : X →ᵇ ℝ) :
    ‖coleHopf hν A u - coleHopf hν B u‖
      ≤ ν * Real.exp (‖u‖ / ν) * ‖(A.toCLM - B.toCLM) (expNeg ν u)‖ := by
  have hm : 0 < Real.exp (-‖u‖ / ν) := Real.exp_pos _
  have hinv : (Real.exp (-‖u‖ / ν))⁻¹ = Real.exp (‖u‖ / ν) := by
    rw [← Real.exp_neg]; congr 1; ring
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, coleHopf_apply, coleHopf_apply,
    Real.norm_eq_abs, show -ν * Real.log (A.toCLM (expNeg ν u) x) - -ν * Real.log (B.toCLM (expNeg ν u) x)
      = -ν * (Real.log (A.toCLM (expNeg ν u) x) - Real.log (B.toCLM (expNeg ν u) x)) by ring,
    abs_mul, abs_neg, abs_of_pos hν]
  have hl := abs_log_sub_log_le hm (markov_expNeg_bounds A hν u x).1 (markov_expNeg_bounds B hν u x).1
  have hd : |A.toCLM (expNeg ν u) x - B.toCLM (expNeg ν u) x| ≤ ‖(A.toCLM - B.toCLM) (expNeg ν u)‖ := by
    have := ((A.toCLM - B.toCLM) (expNeg ν u)).norm_coe_le_norm x
    simpa using this
  calc ν * |Real.log (A.toCLM (expNeg ν u) x) - Real.log (B.toCLM (expNeg ν u) x)|
      ≤ ν * (|A.toCLM (expNeg ν u) x - B.toCLM (expNeg ν u) x| / Real.exp (-‖u‖ / ν)) := by gcongr
    _ ≤ ν * (‖(A.toCLM - B.toCLM) (expNeg ν u)‖ / Real.exp (-‖u‖ / ν)) := by gcongr
    _ = ν * Real.exp (‖u‖ / ν) * ‖(A.toCLM - B.toCLM) (expNeg ν u)‖ := by
        rw [div_eq_mul_inv, hinv]; ring

/-- **Convergence of nonlinear Cole–Hopf operators** from linear convergence on `e^{−u/ν}`. -/
theorem coleHopf_tendsto {ν : ℝ} (hν : 0 < ν) (A : ℕ → MarkovOperator X) (B : MarkovOperator X)
    (u : X →ᵇ ℝ) (h : Tendsto (fun n => (A n).toCLM (expNeg ν u)) atTop (𝓝 (B.toCLM (expNeg ν u)))) :
    Tendsto (fun n => coleHopf hν (A n) u) atTop (𝓝 (coleHopf hν B u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n => ν * Real.exp (‖u‖ / ν) * ‖(A n).toCLM (expNeg ν u) - B.toCLM (expNeg ν u)‖)
      atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul (ν * Real.exp (‖u‖ / ν))
    simpa using this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  have := coleHopf_sub_le hν (A n) B u
  simpa using this

/-- **Nonlinear Chernoff–Cole–Hopf convergence to the HJB solution**: if the linear Chernoff
powers `F_nⁿ (e^{−u/ν})` converge to `S (e^{−u/ν})`, the nonlinear iterates `(CH_{F_n})^[n] u`
converge to `CH_S u` in sup norm. -/
theorem coleHopf_chernoff_tendsto {ν : ℝ} (hν : 0 < ν) (F : ℕ → MarkovOperator X) (S : MarkovOperator X)
    (u : X →ᵇ ℝ)
    (h : Tendsto (fun n => ((F n).toCLM ^ n) (expNeg ν u)) atTop (𝓝 (S.toCLM (expNeg ν u)))) :
    Tendsto (fun n => (coleHopf hν (F n))^[n] u) atTop (𝓝 (coleHopf hν S u)) := by
  have h' : Tendsto (fun n => ((F n).pow n).toCLM (expNeg ν u)) atTop (𝓝 (S.toCLM (expNeg ν u))) := by
    simpa [MarkovOperator.pow_toCLM] using h
  have := coleHopf_tendsto hν (fun n => (F n).pow n) S u h'
  simpa [coleHopf_iterate] using this

end ColeHopf

end ChernoffProductNotes.FrechetColeHopf
