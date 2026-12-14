import Mathlib

set_option linter.style.header false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# Richardson combinations for an arbitrary set of exponents, the surviving term, shared noise

Estimates `x_j` computed at resolutions `ν_j` (for a Chernoff forward model, `ν_j = r_j n`)
satisfy an expansion `x_j = θ + ∑_{k ∈ T} ν_j^{-p_k} c_k + ν_j^{-q} d + O(ν_j^{-q'})`, where the
exponent set `{p_k}` need not consist of consecutive integers (an order-2 scheme has no `n^{-1}`
term; a symmetric scheme has only even powers). A weight vector `w` with `∑ w_j = 1` and
`∑ w_j ν_j^{-p_k} = 0` for `k ∈ T` cancels the listed terms. This module records:

* `richardson_surviving_term`: the combined estimate equals `θ + γ_q d` up to
  `K ∑ |w_j| ν_j^{-q'}`, where `γ_q = ∑ w_j ν_j^{-q}` (the first exponent that was not listed);
* `general_richardson_error`: with no unlisted term (`d = 0`) the error is at most
  `K ∑ |w_j| ν_j^{-q}`;
* `richardson_surviving_term_lower`: the lower bound `|γ_q| ‖d‖ − K ∑ |w_j| ν_j^{-q'}`, so a term
  that is present but not listed is never removed when `γ_q ≠ 0`;
* `evenRomberg_*`: the weights `(1, −20, 64)/45` at `n, 2n, 4n` cancel `n^{-2}` and `n^{-4}`
  and leave `γ_3 = −1/(90 n³)`, `γ_6 = 1/(64 n⁶)`; `fullRomberg23_*`: the weights
  `(1, −12, 32)/21` cancel `n^{-2}` and `n^{-3}` and leave `γ_4 = 1/(56 n⁴)`;
* `shared_noise_richardson`: if every estimate is perturbed by a common vector `η` plus an
  individual `ζ_j`, the combined perturbation is at most `‖η‖ + ∑ |w_j| ‖ζ_j‖` (the common
  part is not amplified, because `∑ w_j = 1`); `independent_noise_richardson`: for unrelated
  perturbations of size `δ` the bound is `(∑ |w_j|) δ`.
-/

open Finset

namespace ChernoffProductNotes.InverseChernoffGeneralRichardson

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι κ : Type*}

/-- The algebraic identity behind every Richardson combination. -/
lemma richardson_split (s : Finset ι) (T : Finset κ) (w ν : ι → ℝ) (p : κ → ℕ) (q : ℕ)
    (θ d : V) (c : κ → V) (x : ι → V) (hw1 : ∑ j ∈ s, w j = 1)
    (hwp : ∀ k ∈ T, ∑ j ∈ s, w j * (ν j ^ p k)⁻¹ = 0) :
    ∑ j ∈ s, w j • x j - θ - (∑ j ∈ s, w j * (ν j ^ q)⁻¹) • d
      = ∑ j ∈ s, w j • (x j - θ - ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k - (ν j ^ q)⁻¹ • d) := by
  have hθ : θ = ∑ j ∈ s, w j • θ := by rw [← Finset.sum_smul, hw1, one_smul]
  have hc : ∑ j ∈ s, w j • ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [← Finset.sum_smul, hwp k hk, zero_smul]
  have hd : (∑ j ∈ s, w j * (ν j ^ q)⁻¹) • d = ∑ j ∈ s, w j • (ν j ^ q)⁻¹ • d := by
    rw [Finset.sum_smul]; simp only [smul_smul]
  calc ∑ j ∈ s, w j • x j - θ - (∑ j ∈ s, w j * (ν j ^ q)⁻¹) • d
      = ∑ j ∈ s, w j • x j - ∑ j ∈ s, w j • θ - ∑ j ∈ s, w j • (ν j ^ q)⁻¹ • d
          - ∑ j ∈ s, w j • ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k := by
        rw [hc, sub_zero, hd, ← hθ]
    _ = ∑ j ∈ s, w j • (x j - θ - ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k - (ν j ^ q)⁻¹ • d) := by
        simp only [← Finset.sum_sub_distrib, smul_sub]
        refine Finset.sum_congr rfl fun j _ => ?_
        abel

/-- **Surviving term.** Listed exponents are cancelled; the first unlisted term `ν^{-q} d`
survives with the factor `γ_q = ∑ w_j ν_j^{-q}`. -/
theorem richardson_surviving_term (s : Finset ι) (T : Finset κ) (w ν : ι → ℝ) (p : κ → ℕ)
    (q q' : ℕ) (θ d : V) (c : κ → V) (x : ι → V) (K : ℝ) (hw1 : ∑ j ∈ s, w j = 1)
    (hwp : ∀ k ∈ T, ∑ j ∈ s, w j * (ν j ^ p k)⁻¹ = 0)
    (hx : ∀ j ∈ s, ‖x j - θ - ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k - (ν j ^ q)⁻¹ • d‖
      ≤ K * (ν j ^ q')⁻¹) :
    ‖∑ j ∈ s, w j • x j - θ - (∑ j ∈ s, w j * (ν j ^ q)⁻¹) • d‖
      ≤ K * ∑ j ∈ s, |w j| * (ν j ^ q')⁻¹ := by
  rw [richardson_split s T w ν p q θ d c x hw1 hwp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |w j| * ‖x j - θ - ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k - (ν j ^ q)⁻¹ • d‖
      ≤ |w j| * (K * (ν j ^ q')⁻¹) := mul_le_mul_of_nonneg_left (hx j hj) (abs_nonneg _)
    _ = K * (|w j| * (ν j ^ q')⁻¹) := by ring

/-- **Generalised Richardson error.** If the expansion contains only listed exponents up to
order `q`, the combination has error at most `K ∑ |w_j| ν_j^{-q}`. -/
theorem general_richardson_error (s : Finset ι) (T : Finset κ) (w ν : ι → ℝ) (p : κ → ℕ)
    (q : ℕ) (θ : V) (c : κ → V) (x : ι → V) (K : ℝ) (hw1 : ∑ j ∈ s, w j = 1)
    (hwp : ∀ k ∈ T, ∑ j ∈ s, w j * (ν j ^ p k)⁻¹ = 0)
    (hx : ∀ j ∈ s, ‖x j - θ - ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k‖ ≤ K * (ν j ^ q)⁻¹) :
    ‖∑ j ∈ s, w j • x j - θ‖ ≤ K * ∑ j ∈ s, |w j| * (ν j ^ q)⁻¹ := by
  have h := richardson_surviving_term s T w ν p q q θ 0 c x K hw1 hwp
    (fun j hj => by simpa using hx j hj)
  simpa using h

/-- **A present but unlisted term is not removed.** -/
theorem richardson_surviving_term_lower (s : Finset ι) (T : Finset κ) (w ν : ι → ℝ)
    (p : κ → ℕ) (q q' : ℕ) (θ d : V) (c : κ → V) (x : ι → V) (K : ℝ)
    (hw1 : ∑ j ∈ s, w j = 1) (hwp : ∀ k ∈ T, ∑ j ∈ s, w j * (ν j ^ p k)⁻¹ = 0)
    (hx : ∀ j ∈ s, ‖x j - θ - ∑ k ∈ T, (ν j ^ p k)⁻¹ • c k - (ν j ^ q)⁻¹ • d‖
      ≤ K * (ν j ^ q')⁻¹) :
    |∑ j ∈ s, w j * (ν j ^ q)⁻¹| * ‖d‖ - K * ∑ j ∈ s, |w j| * (ν j ^ q')⁻¹
      ≤ ‖∑ j ∈ s, w j • x j - θ‖ := by
  have h := richardson_surviving_term s T w ν p q q' θ d c x K hw1 hwp hx
  have e := norm_sub_norm_le ((∑ j ∈ s, w j * (ν j ^ q)⁻¹) • d) (∑ j ∈ s, w j • x j - θ)
  rw [norm_smul, Real.norm_eq_abs] at e
  have e2 : ‖(∑ j ∈ s, w j * (ν j ^ q)⁻¹) • d - (∑ j ∈ s, w j • x j - θ)‖
      = ‖∑ j ∈ s, w j • x j - θ - (∑ j ∈ s, w j * (ν j ^ q)⁻¹) • d‖ := by
    rw [← norm_neg]; congr 1; abel
  linarith

/-! ## Concrete weights -/

/-- Even Romberg weights `(1, −20, 64)/45` at `n, 2n, 4n`. -/
noncomputable def evenRombergW : Fin 3 → ℝ := ![1 / 45, -20 / 45, 64 / 45]

/-- The resolutions `n, 2n, 4n`. -/
def rombergNodes (n : ℝ) : Fin 3 → ℝ := ![n, 2 * n, 4 * n]

lemma evenRomberg_sum : ∑ j, evenRombergW j = 1 := by
  simp [Fin.sum_univ_three, evenRombergW]; norm_num

lemma evenRomberg_cancels_two {n : ℝ} (hn : n ≠ 0) :
    ∑ j, evenRombergW j * (rombergNodes n j ^ 2)⁻¹ = 0 := by
  simp [Fin.sum_univ_three, evenRombergW, rombergNodes]; field_simp; ring

lemma evenRomberg_cancels_four {n : ℝ} (hn : n ≠ 0) :
    ∑ j, evenRombergW j * (rombergNodes n j ^ 4)⁻¹ = 0 := by
  simp [Fin.sum_univ_three, evenRombergW, rombergNodes]; field_simp; ring

/-- The odd term `n^{-3}` survives even Romberg with factor `−1/90`. -/
lemma evenRomberg_gamma_three {n : ℝ} (hn : n ≠ 0) :
    ∑ j, evenRombergW j * (rombergNodes n j ^ 3)⁻¹ = -(1 / 90) * (n ^ 3)⁻¹ := by
  simp [Fin.sum_univ_three, evenRombergW, rombergNodes]; field_simp; ring

lemma evenRomberg_gamma_six {n : ℝ} (hn : n ≠ 0) :
    ∑ j, evenRombergW j * (rombergNodes n j ^ 6)⁻¹ = (1 / 64) * (n ^ 6)⁻¹ := by
  simp [Fin.sum_univ_three, evenRombergW, rombergNodes]; field_simp; ring

/-- Full Richardson weights `(1, −12, 32)/21` at `n, 2n, 4n` for the exponents `{2, 3}`. -/
noncomputable def fullRomberg23W : Fin 3 → ℝ := ![1 / 21, -12 / 21, 32 / 21]

lemma fullRomberg23_sum : ∑ j, fullRomberg23W j = 1 := by
  simp [Fin.sum_univ_three, fullRomberg23W]; norm_num

lemma fullRomberg23_cancels_two {n : ℝ} (hn : n ≠ 0) :
    ∑ j, fullRomberg23W j * (rombergNodes n j ^ 2)⁻¹ = 0 := by
  simp [Fin.sum_univ_three, fullRomberg23W, rombergNodes]; field_simp; ring

lemma fullRomberg23_cancels_three {n : ℝ} (hn : n ≠ 0) :
    ∑ j, fullRomberg23W j * (rombergNodes n j ^ 3)⁻¹ = 0 := by
  simp [Fin.sum_univ_three, fullRomberg23W, rombergNodes]; field_simp; ring

lemma fullRomberg23_gamma_four {n : ℝ} (hn : n ≠ 0) :
    ∑ j, fullRomberg23W j * (rombergNodes n j ^ 4)⁻¹ = (1 / 56) * (n ^ 4)⁻¹ := by
  simp [Fin.sum_univ_three, fullRomberg23W, rombergNodes]; field_simp; ring

/-- **Even Romberg on a scheme with an odd term.** If the estimates at `n, 2n, 4n` have the
expansion `θ + ν^{-2} c₂ + ν^{-3} c₃ + ν^{-4} c₄ + O(K ν^{-5})`, the even Romberg combination is
`θ − c₃/(90 n³)` up to `K ∑ |w_j| ν_j^{-5}` (`= 3K/(80 n⁵)`). -/
theorem evenRomberg_odd_term {θ c₂ c₃ c₄ : V} (x : Fin 3 → V) {n K : ℝ} (hn : 0 < n)
    (hx : ∀ j, ‖x j - θ - ((rombergNodes n j ^ 2)⁻¹ • c₂ + (rombergNodes n j ^ 4)⁻¹ • c₄)
      - (rombergNodes n j ^ 3)⁻¹ • c₃‖ ≤ K * (rombergNodes n j ^ 5)⁻¹) :
    ‖∑ j, evenRombergW j • x j - θ - (-(1 / 90) * (n ^ 3)⁻¹) • c₃‖
      ≤ K * ∑ j, |evenRombergW j| * (rombergNodes n j ^ 5)⁻¹ := by
  have hn0 : n ≠ 0 := hn.ne'
  have h := richardson_surviving_term (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 2))
    evenRombergW (rombergNodes n) ![2, 4] 3 5 θ c₃ ![c₂, c₄] x K evenRomberg_sum
    (by
      intro k _
      fin_cases k
      · simpa using evenRomberg_cancels_two hn0
      · simpa using evenRomberg_cancels_four hn0)
    (fun j _ => by simpa [Fin.sum_univ_two] using hx j)
  rwa [evenRomberg_gamma_three hn0] at h

/-! ## Noise: common versus individual perturbations -/

/-- **Shared data.** Perturbations `η + ζ_j` with a common part `η`: the common part passes
through the combination unchanged because `∑ w_j = 1`. -/
theorem shared_noise_richardson (s : Finset ι) (w : ι → ℝ) (θ η : V) (x ζ : ι → V)
    (hw1 : ∑ j ∈ s, w j = 1) :
    ‖∑ j ∈ s, w j • (x j + η + ζ j) - θ‖
      ≤ ‖∑ j ∈ s, w j • x j - θ‖ + ‖η‖ + ∑ j ∈ s, |w j| * ‖ζ j‖ := by
  have e : ∑ j ∈ s, w j • (x j + η + ζ j) - θ
      = (∑ j ∈ s, w j • x j - θ) + η + ∑ j ∈ s, w j • ζ j := by
    have h1 : ∑ j ∈ s, w j • η = η := by rw [← Finset.sum_smul, hw1, one_smul]
    simp only [smul_add, Finset.sum_add_distrib, h1]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_add_le (∑ j ∈ s, w j • x j - θ) η
  have h2 : ‖∑ j ∈ s, w j • ζ j‖ ≤ ∑ j ∈ s, |w j| * ‖ζ j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
  linarith

/-- **Unrelated data.** Perturbations `η_j` with `‖η_j‖ ≤ δ` are amplified at most by
`Λ = ∑ |w_j|`. -/
theorem independent_noise_richardson (s : Finset ι) (w : ι → ℝ) (θ : V) (x η : ι → V) {δ : ℝ}
    (hη : ∀ j ∈ s, ‖η j‖ ≤ δ) :
    ‖∑ j ∈ s, w j • (x j + η j) - θ‖
      ≤ ‖∑ j ∈ s, w j • x j - θ‖ + (∑ j ∈ s, |w j|) * δ := by
  have e : ∑ j ∈ s, w j • (x j + η j) - θ = (∑ j ∈ s, w j • x j - θ) + ∑ j ∈ s, w j • η j := by
    simp only [smul_add, Finset.sum_add_distrib]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hη j hj) (abs_nonneg _)

end ChernoffProductNotes.InverseChernoffGeneralRichardson
