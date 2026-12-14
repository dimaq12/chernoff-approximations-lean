import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Kreiss resolvent bounds, damped Jordan blocks and Koopman isometries

This file collects three elementary but sharp facts concerning the uniform boundedness
hypothesis on the semigroup (or on the powers of the Chernoff function) that enters
every Chernoff-type product formula.

## Unipotent Jordan power growth

Let `N = N_d` be the nilpotent shift of size `d + 1` (`N eⱼ = eⱼ₊₁`). Then `N^k` is the
`k`-th subdiagonal, `N^{d+1} = 0`, and the unipotent matrix `1 + N` has spectral radius `1`.
Nevertheless the entries of `(1 + N)^k` are binomial coefficients; the corner entry equals
`C(k, d)` and is squeezed between `(k + 1 − d)^d / d!` and `k^d / d!`. Hence `(1 + N)` is not
power bounded for `d ≥ 1`, and likewise the semigroup `exp(tN)` (corner entry `t^d / d!`) is not
uniformly bounded although its generator has spectral bound `0`. The spectrum therefore does not
control the constant `M` in a bound `‖F(t)^n‖ ≤ M e^{ωnt}`.

## Kreiss resolvent family

For `T = r • 1 + ε • N` the resolvent is a finite Neumann sum,
`(z • 1 − T)⁻¹ = ∑_{k=0}^{d} ε^k (z − r)^{−(k+1)} N^k` for `z ≠ r`
(`resolvent_damped_jordan`). In every complete normed algebra with `‖1‖ = 1` one has
`‖(z • 1 − T)⁻¹‖ ≤ (|z| − ‖T‖)⁻¹` for `|z| > ‖T‖` (`norm_resolvent_le`). In the `ℓ^∞`
operator norm `‖N‖ ≤ 1`, so for `r, ε ≥ 0` with `r + ε ≤ 1` the damped Jordan block satisfies
the first-order Kreiss resolvent condition `(|z| − 1)‖(z • 1 − T)⁻¹‖ ≤ 1` on `|z| > 1`, uniformly
in the dimension, together with `‖T^n‖ ≤ 1`. In the undamped case `r = ε = 1` the Kreiss
constant is infinite (`unipotent_kreiss_constant_infinite`) and the powers grow:
`‖(1 + N)^n‖ ≥ C(n, d)` and `‖(1 + N)^n‖ ≥ n` for `d ≥ 1`.

## Koopman isometries

For a flow map `φ`, the composition operator `f ↦ f ∘ φ` is an isometry of the space of bounded
continuous functions whenever `φ` is surjective, with the contravariant composition law. On
`L²(ℝ)` plain composition is not an isometry (it rescales `∫ f²` by `a⁻¹` for `x ↦ a x`), whereas
the half-density Koopman operator `(U_φ f)(x) = √(φ'(x)) f(φ(x))` preserves `∫ f²` for every
differentiable surjective `φ` with `φ' > 0`, and satisfies `U_ψ U_φ = U_{φ ∘ ψ}`.

## References

* H.-O. Kreiss, *Über die Stabilitätsdefinition für Differenzengleichungen die partielle
  Differentialgleichungen approximieren*, BIT 2 (1962), 153–181.
* R. J. LeVeque and L. N. Trefethen, *On the resolvent condition in the Kreiss matrix theorem*,
  BIT 24 (1984), 584–591.
* M. N. Spijker, *On a conjecture by LeVeque and Trefethen related to the Kreiss matrix theorem*,
  BIT 31 (1991), 551–555.
* B. O. Koopman, *Hamiltonian systems and transformations in Hilbert space*,
  Proc. Natl. Acad. Sci. USA 17 (1931), 315–318.
-/

namespace ChernoffProductNotes.KreissKoopman

/-! ## Part 1. Nilpotent shift blocks and unipotent Jordan power growth -/

section Shift

variable (R : Type*) [CommRing R]

/-- The nilpotent shift block of size `d + 1` with entries in `R`: `N i j = 1` iff `i = j + 1`. -/
def shiftBlock (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  fun i j => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

variable {R}

theorem mul_shiftBlock_apply {d : ℕ} (X : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (i j : Fin (d + 1)) :
    (X * shiftBlock R d) i j = if h : (j : ℕ) + 1 < d + 1 then X i ⟨(j : ℕ) + 1, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, h⟩]
    · simp [shiftBlock]
    · intro l _ hl
      have : (l : ℕ) ≠ (j : ℕ) + 1 := fun h' => hl (Fin.ext h')
      simp [shiftBlock, this]
    · simp
  · apply Finset.sum_eq_zero
    intro l _
    have : (l : ℕ) ≠ (j : ℕ) + 1 := by omega
    simp [shiftBlock, this]

/-- `N^k` is the `k`-th subdiagonal. -/
theorem shiftBlock_pow_apply (d k : ℕ) (i j : Fin (d + 1)) :
    ((shiftBlock R d) ^ k) i j = if (i : ℕ) = (j : ℕ) + k then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · have : (i : ℕ) ≠ (j : ℕ) := fun h' => h (Fin.ext h')
        simp [h, this]
  | succ k ih =>
      rw [pow_succ, mul_shiftBlock_apply]
      split_ifs with h1 h2 h2
      · rw [ih]; simp only at h2 ⊢; rw [if_pos (by omega)]
      · rw [ih]; simp only; rw [if_neg (by omega)]
      · exfalso; omega
      · rfl

/-- The block is nilpotent: `N^{d+1} = 0`. -/
theorem shiftBlock_pow_eq_zero (d : ℕ) : (shiftBlock R d) ^ (d + 1) = 0 := by
  ext i j
  rw [shiftBlock_pow_apply, Matrix.zero_apply, if_neg (by omega)]

theorem shiftBlock_pow_corner [Nontrivial R] (d : ℕ) :
    ((shiftBlock R d) ^ d) (Fin.last d) 0 = 1 := by
  rw [shiftBlock_pow_apply, if_pos (by simp)]

/-- The nilpotency order is exactly `d + 1`: `N^d ≠ 0`. -/
theorem shiftBlock_pow_ne_zero [Nontrivial R] (d : ℕ) : (shiftBlock R d) ^ d ≠ 0 := by
  intro h
  have := shiftBlock_pow_corner (R := R) d
  rw [h, Matrix.zero_apply] at this
  exact zero_ne_one this

/-- `1 + N` is unipotent: `((1 + N) − 1)^{d+1} = 0`, so its spectrum is `{1}`. -/
theorem unipotent_sub_one_pow_eq_zero (d : ℕ) :
    ((1 + shiftBlock R d) - 1) ^ (d + 1) = 0 := by
  rw [add_sub_cancel_left]; exact shiftBlock_pow_eq_zero d

/-- Entries of the powers of the unipotent block are binomial coefficients. -/
theorem unipotent_pow_apply (d k : ℕ) (i j : Fin (d + 1)) :
    ((1 + shiftBlock R d) ^ k) i j
      = if (j : ℕ) ≤ (i : ℕ) then ((k.choose ((i : ℕ) - (j : ℕ)) : ℕ) : R) else 0 := by
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · have : (i : ℕ) ≠ (j : ℕ) := fun h' => h (Fin.ext h')
        rw [if_neg h]
        split_ifs with hji
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rfl
  | succ k ih =>
      rw [pow_succ, mul_add, mul_one, Matrix.add_apply, mul_shiftBlock_apply]
      by_cases hj : (j : ℕ) + 1 < d + 1
      · rw [dif_pos hj, ih, ih]
        simp only
        by_cases h1 : (j : ℕ) + 1 ≤ (i : ℕ)
        · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
          have hs : (i : ℕ) - (j : ℕ) = ((i : ℕ) - ((j : ℕ) + 1)) + 1 := by omega
          rw [hs, Nat.choose_succ_succ, Nat.cast_add]; ring
        · rw [if_neg h1]
          by_cases h2 : (j : ℕ) ≤ (i : ℕ)
          · have hij : (i : ℕ) = (j : ℕ) := by omega
            rw [if_pos h2, if_pos h2, hij, Nat.sub_self, Nat.choose_zero_right,
              Nat.choose_zero_right]
            simp
          · rw [if_neg h2, if_neg h2]; simp
      · rw [dif_neg hj, ih, add_zero]
        by_cases h2 : (j : ℕ) ≤ (i : ℕ)
        · have hij : (i : ℕ) = (j : ℕ) := by omega
          rw [if_pos h2, if_pos h2, hij, Nat.sub_self, Nat.choose_zero_right,
            Nat.choose_zero_right]
        · rw [if_neg h2, if_neg h2]

/-- The corner entry of `(1 + N)^k` is `C(k, d)`. -/
theorem unipotent_pow_corner (d k : ℕ) :
    ((1 + shiftBlock R d) ^ k) (Fin.last d) 0 = ((k.choose d : ℕ) : R) := by
  rw [unipotent_pow_apply, if_pos (by simp)]
  simp

end Shift

section Elementwise

open scoped Matrix.Norms.Elementwise

/-- Two-sided polynomial growth of exact order `d`:
`(k + 1 − d)^d / d! ≤ C(k, d) ≤ k^d / d!` for the corner entry of `(1 + N)^k`. -/
theorem unipotent_pow_corner_growth (d k : ℕ) :
    (((k + 1 - d : ℕ) : ℝ) ^ d / (d.factorial : ℝ)
        ≤ ((1 + shiftBlock ℝ d) ^ k) (Fin.last d) 0) ∧
      (((1 + shiftBlock ℝ d) ^ k) (Fin.last d) 0 ≤ (k : ℝ) ^ d / (d.factorial : ℝ)) := by
  rw [unipotent_pow_corner]
  exact ⟨Nat.pow_le_choose d k, Nat.choose_le_pow_div d k⟩

/-- **Unipotent Jordan power growth, discrete form.** For a block of size `d + 1 ≥ 2`, the
unipotent matrix `1 + N` (spectral radius `1`) is not power bounded: no constant `M` bounds the
entrywise sup norm `‖(1 + N)^k‖`. -/
theorem unipotent_pow_not_bounded (d : ℕ) (hd : 1 ≤ d) :
    ¬ ∃ M : ℝ, ∀ k : ℕ, ‖(1 + shiftBlock ℝ d) ^ k‖ ≤ M := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (M * (d.factorial : ℝ))
  have h1 := (unipotent_pow_corner_growth d (k + d)).1
  have hsub : (k + d + 1 - d : ℕ) = k + 1 := by omega
  rw [hsub] at h1
  have hpow : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ d := by
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact le_self_pow₀ this (by omega)
  have hentry : ((1 + shiftBlock ℝ d) ^ (k + d)) (Fin.last d) 0 ≤ M := by
    refine le_trans (le_trans (le_abs_self _) ?_) (hM (k + d))
    rw [← Real.norm_eq_abs]
    exact Matrix.norm_apply_le_norm _
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  have hcorner_big : ((k + 1 : ℕ) : ℝ) / (d.factorial : ℝ)
      ≤ ((1 + shiftBlock ℝ d) ^ (k + d)) (Fin.last d) 0 :=
    le_trans (div_le_div_of_nonneg_right hpow hfac_pos.le) h1
  have : (k : ℝ) + 1 ≤ M * (d.factorial : ℝ) := by
    have := le_trans hcorner_big hentry
    rw [div_le_iff₀ hfac_pos] at this
    push_cast at this
    linarith
  linarith

/-- `exp(t N)` (a finite sum, since `N` is nilpotent) has corner entry `t^d / d!`. -/
theorem nilpotent_exp_corner (d : ℕ) (t : ℝ) :
    (IsNilpotent.exp (t • shiftBlock ℝ d)) (Fin.last d) 0 = t ^ d / (d.factorial : ℝ) := by
  have hnil : (t • shiftBlock ℝ d) ^ (d + 1) = 0 := by
    rw [smul_pow, shiftBlock_pow_eq_zero, smul_zero]
  rw [IsNilpotent.exp_eq_sum hnil, Matrix.sum_apply, Finset.sum_eq_single d]
  · rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, shiftBlock_pow_corner, smul_eq_mul,
      mul_one]
    rw [Rat.smul_def]
    push_cast
    field_simp
  · intro i _ hi
    rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, shiftBlock_pow_apply, if_neg]
    · simp
    · simp only [Fin.val_last, Fin.val_zero, zero_add]; exact fun h => hi h.symm
  · intro h; simp at h

/-- **Unipotent Jordan power growth, continuous form.** For `d ≥ 1` the semigroup `exp(tN)`
generated by the nilpotent block (spectral bound `0`) is not uniformly bounded. -/
theorem nilpotent_exp_not_bounded (d : ℕ) (hd : 1 ≤ d) :
    ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖IsNilpotent.exp (t • shiftBlock ℝ d)‖ ≤ M := by
  rintro ⟨M, hM⟩
  set T : ℝ := max 1 (M * (d.factorial : ℝ) + 1) with hT
  have hT1 : (1 : ℝ) ≤ T := le_max_left _ _
  have hT2 : M * (d.factorial : ℝ) + 1 ≤ T := le_max_right _ _
  have hentry : T ^ d / (d.factorial : ℝ) ≤ M := by
    rw [← nilpotent_exp_corner d T]
    refine le_trans (le_trans (le_abs_self _) ?_) (hM T (by linarith))
    rw [← Real.norm_eq_abs]
    exact Matrix.norm_apply_le_norm _
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  have hpow : T ≤ T ^ d := le_self_pow₀ hT1 (by omega)
  rw [div_le_iff₀ hfac_pos] at hentry
  linarith

end Elementwise

/-! ## Part 2. The Kreiss resolvent family `r • 1 + ε • N` -/

section Neumann

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]

/-- The finite Neumann sum `∑_{k=0}^{d} b^k a^{−(k+1)} N^k`. -/
def neumannSum (N : A) (d : ℕ) (a b : 𝕜) : A :=
  ∑ k ∈ Finset.range (d + 1), (b ^ k / a ^ (k + 1)) • N ^ k

/-- **Exact finite Neumann expansion.** If `N^{d+1} = 0` and `a ≠ 0`, then the finite Neumann sum
is a two-sided inverse of `a • 1 − b • N`. -/
theorem neumannSum_inverse (N : A) (d : ℕ) (hN : N ^ (d + 1) = 0) (a b : 𝕜) (ha : a ≠ 0) :
    (a • (1 : A) - b • N) * neumannSum N d a b = 1 ∧
      neumannSum N d a b * (a • (1 : A) - b • N) = 1 := by
  set x : A := (b / a) • N with hx
  have hS : neumannSum N d a b = a⁻¹ • ∑ k ∈ Finset.range (d + 1), x ^ k := by
    rw [neumannSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx, smul_pow, smul_smul, div_pow, pow_succ]
    congr 1
    field_simp
  have hL : a • (1 : A) - b • N = a • (1 - x) := by
    rw [hx, smul_sub, smul_smul, mul_div_cancel₀ b ha]
  have hxn : x ^ (d + 1) = 0 := by rw [hx, smul_pow, hN, smul_zero]
  rw [hS, hL]
  constructor
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, mul_neg_geom_sum, hxn, sub_zero]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ ha, one_smul, geom_sum_mul_neg, hxn, sub_zero]

end Neumann

section Resolvent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **Resolvent bound by the Neumann series.** In a complete normed algebra with `‖1‖ = 1`,
for `|z| > ‖T‖` the element `z • 1 − T` is invertible and
`‖(z • 1 − T)⁻¹‖ ≤ (|z| − ‖T‖)⁻¹`. -/
theorem norm_resolvent_le (T : A) (z : ℂ) (hz : ‖T‖ < ‖z‖) :
    IsUnit (z • (1 : A) - T) ∧ ‖Ring.inverse (z • (1 : A) - T)‖ ≤ (‖z‖ - ‖T‖)⁻¹ := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; exact (not_lt.mpr (norm_nonneg T)) hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set x : A := z⁻¹ • T with hx
  have hxn : ‖x‖ = ‖T‖ / ‖z‖ := by rw [hx, norm_smul, norm_inv, inv_mul_eq_div]
  have hx1 : ‖x‖ < 1 := by rw [hxn, div_lt_one hzpos]; exact hz
  have hL : z • (1 : A) - T = z • (1 - x) := by
    rw [hx, smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  set S : A := z⁻¹ • ∑' n : ℕ, x ^ n with hS
  have h1 : (z • (1 : A) - T) * S = 1 := by
    rw [hL, hS, smul_mul_smul_comm, mul_inv_cancel₀ hz0, one_smul, mul_neg_geom_series x hx1]
  have h2 : S * (z • (1 : A) - T) = 1 := by
    rw [hL, hS, smul_mul_smul_comm, inv_mul_cancel₀ hz0, one_smul, geom_series_mul_neg x hx1]
  let u : Aˣ := ⟨z • (1 : A) - T, S, h1, h2⟩
  have hu : (u : A) = z • (1 : A) - T := rfl
  refine ⟨⟨u, hu⟩, ?_⟩
  rw [← hu, Ring.inverse_unit]
  change ‖S‖ ≤ _
  have hgeom := tsum_geometric_le_of_norm_lt_one x hx1
  rw [norm_one, sub_self, zero_add] at hgeom
  rw [hS, norm_smul, norm_inv]
  have hden : 0 < 1 - ‖x‖ := by linarith
  calc ‖z‖⁻¹ * ‖∑' n : ℕ, x ^ n‖ ≤ ‖z‖⁻¹ * (1 - ‖x‖)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr hzpos.le)
    _ = (‖z‖ - ‖T‖)⁻¹ := by
        rw [← mul_inv, hxn, mul_sub, mul_one, mul_div_cancel₀ _ hzpos.ne']

/-- **First-order Kreiss resolvent bound for contractions.** If `‖T‖ ≤ 1`, then
`(|z| − 1) ‖(z • 1 − T)⁻¹‖ ≤ 1` for every `|z| > 1`. -/
theorem kreiss_bound_of_norm_le_one (T : A) (hT : ‖T‖ ≤ 1) (z : ℂ) (hz : 1 < ‖z‖) :
    (‖z‖ - 1) * ‖Ring.inverse (z • (1 : A) - T)‖ ≤ 1 := by
  have h := (norm_resolvent_le T z (lt_of_le_of_lt hT hz)).2
  have hpos : 0 < ‖z‖ - ‖T‖ := by linarith
  have h1 : 0 ≤ ‖z‖ - 1 := by linarith
  calc (‖z‖ - 1) * ‖Ring.inverse (z • (1 : A) - T)‖ ≤ (‖z‖ - ‖T‖) * (‖z‖ - ‖T‖)⁻¹ :=
        mul_le_mul (by linarith) h (norm_nonneg _) hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

end Resolvent

section DampedJordan

open scoped Matrix.Norms.Operator

/-- The damped Jordan block `T = r • 1 + ε • N` on `ℂ^{d+1}`. -/
def dampedJordan (d : ℕ) (r ε : ℂ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  r • 1 + ε • shiftBlock ℂ d

theorem sub_dampedJordan (d : ℕ) (r ε z : ℂ) :
    z • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - dampedJordan d r ε
      = (z - r) • 1 - ε • shiftBlock ℂ d := by
  rw [dampedJordan, sub_smul]; abel

/-- **Exact resolvent of the damped Jordan block.** For `z ≠ r`,
`(z • 1 − T)⁻¹ = ∑_{k=0}^{d} ε^k (z − r)^{−(k+1)} N^k`, as a two-sided inverse. -/
theorem resolvent_damped_jordan (d : ℕ) (r ε z : ℂ) (hz : z ≠ r) :
    (z • 1 - dampedJordan d r ε) * neumannSum (shiftBlock ℂ d) d (z - r) ε = 1 ∧
      neumannSum (shiftBlock ℂ d) d (z - r) ε * (z • 1 - dampedJordan d r ε) = 1 ∧
      (z • 1 - dampedJordan d r ε)⁻¹ = neumannSum (shiftBlock ℂ d) d (z - r) ε := by
  have h := neumannSum_inverse (shiftBlock ℂ d) d (shiftBlock_pow_eq_zero d) (z - r) ε
    (sub_ne_zero.mpr hz)
  rw [sub_dampedJordan]
  exact ⟨h.1, h.2, Matrix.inv_eq_right_inv h.1⟩

/-- In the `ℓ^∞` operator norm the nilpotent shift is a contraction: `‖N‖ ≤ 1`. -/
theorem norm_shiftBlock_le_one (d : ℕ) : ‖shiftBlock ℂ d‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def]
  have : ((Finset.univ : Finset (Fin (d + 1))).sup fun i => ∑ j, ‖shiftBlock ℂ d i j‖₊) ≤ 1 := by
    refine Finset.sup_le fun i _ => ?_
    calc ∑ j, ‖shiftBlock ℂ d i j‖₊
        = ∑ j : Fin (d + 1), (if (i : ℕ) = (j : ℕ) + 1 then (1 : NNReal) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : (i : ℕ) = (j : ℕ) + 1 <;> simp [shiftBlock, h]
      _ = ((Finset.univ.filter fun j : Fin (d + 1) => (i : ℕ) = (j : ℕ) + 1).card : NNReal) := by
          rw [Finset.sum_boole]
      _ ≤ 1 := by
          have : (Finset.univ.filter fun j : Fin (d + 1) => (i : ℕ) = (j : ℕ) + 1).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega)
          exact_mod_cast this
  exact_mod_cast this

/-- `‖r • 1 + ε • N‖ ≤ |r| + |ε|` in the `ℓ^∞` operator norm. -/
theorem norm_dampedJordan_le (d : ℕ) (r ε : ℂ) : ‖dampedJordan d r ε‖ ≤ ‖r‖ + ‖ε‖ := by
  rw [dampedJordan]
  calc ‖r • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) + ε • shiftBlock ℂ d‖
      ≤ ‖r • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)‖ + ‖ε • shiftBlock ℂ d‖ := norm_add_le _ _
    _ ≤ ‖r‖ * ‖(1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)‖ + ‖ε‖ * ‖shiftBlock ℂ d‖ :=
        add_le_add (norm_smul_le _ _) (norm_smul_le _ _)
    _ ≤ ‖r‖ * 1 + ‖ε‖ * 1 := by
        rw [norm_one]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_shiftBlock_le_one d) (norm_nonneg _))
    _ = ‖r‖ + ‖ε‖ := by ring

/-- **Kreiss resolvent bound for the damped Jordan family, uniform in the dimension.**
If `|r| + |ε| ≤ 1`, then for every `|z| > 1` the matrix `z • 1 − T` is invertible,
`(|z| − 1) ‖(z • 1 − T)⁻¹‖ ≤ 1`, and moreover `‖T^n‖ ≤ 1` for all `n`. -/
theorem kreiss_damped_jordan (d : ℕ) (r ε : ℂ) (h : ‖r‖ + ‖ε‖ ≤ 1) :
    (∀ z : ℂ, 1 < ‖z‖ →
        IsUnit (z • 1 - dampedJordan d r ε) ∧
          (‖z‖ - 1) * ‖(z • 1 - dampedJordan d r ε)⁻¹‖ ≤ 1) ∧
      ∀ n : ℕ, ‖(dampedJordan d r ε) ^ n‖ ≤ 1 := by
  have hT : ‖dampedJordan d r ε‖ ≤ 1 := (norm_dampedJordan_le d r ε).trans h
  refine ⟨fun z hz => ⟨(norm_resolvent_le _ z (lt_of_le_of_lt hT hz)).1, ?_⟩, fun n => ?_⟩
  · rw [Matrix.nonsing_inv_eq_ringInverse]
    exact kreiss_bound_of_norm_le_one _ hT z hz
  · exact (norm_pow_le _ n).trans (pow_le_one₀ (norm_nonneg _) hT)

/-- The `(d, 0)` corner entry of the finite Neumann sum is `b^d / a^{d+1}`. -/
theorem neumannSum_corner (d : ℕ) (a b : ℂ) :
    neumannSum (shiftBlock ℂ d) d a b (Fin.last d) 0 = b ^ d / a ^ (d + 1) := by
  rw [neumannSum, Matrix.sum_apply, Finset.sum_eq_single d]
  · rw [Matrix.smul_apply, shiftBlock_pow_corner, smul_eq_mul, mul_one]
  · intro k _ hk
    rw [Matrix.smul_apply, shiftBlock_pow_apply, if_neg]
    · simp
    · simp only [Fin.val_last, Fin.val_zero, zero_add]; exact fun h => hk h.symm
  · intro h; simp at h

/-- **The undamped unipotent block has infinite Kreiss constant.** For `d ≥ 1` there is no `K`
with `(|z| − 1) ‖(z • 1 − (1 + N))⁻¹‖ ≤ K` for all `|z| > 1`: at `z = 1 + δ` the corner entry
of the resolvent equals `δ^{−(d+1)}`. -/
theorem unipotent_kreiss_constant_infinite (d : ℕ) (hd : 1 ≤ d) :
    ¬ ∃ K : ℝ, ∀ z : ℂ, 1 < ‖z‖ →
      (‖z‖ - 1) * ‖(z • 1 - (1 + shiftBlock ℂ d))⁻¹‖ ≤ K := by
  rintro ⟨K, hK⟩
  set δ : ℝ := (|K| + 2)⁻¹ with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ]; exact inv_lt_one_of_one_lt₀ (by linarith [abs_nonneg K])
  set z : ℂ := ((1 + δ : ℝ) : ℂ) with hzdef
  have hzn : ‖z‖ = 1 + δ := by
    rw [hzdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hz1 : z ≠ 1 := by
    intro h; rw [h, norm_one] at hzn; linarith
  have hT : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) + shiftBlock ℂ d = dampedJordan d 1 1 := by
    rw [dampedJordan, one_smul, one_smul]
  have hres := (resolvent_damped_jordan d 1 1 z hz1).2.2
  have hb := hK z (by rw [hzn]; linarith)
  rw [hT, hres, hzn] at hb
  have hentry := Matrix.norm_apply_le_linfty_opNorm
    (neumannSum (shiftBlock ℂ d) d (z - 1) 1) (Fin.last d) 0
  rw [neumannSum_corner, one_pow] at hentry
  have hz1' : z - 1 = ((δ : ℝ) : ℂ) := by rw [hzdef]; push_cast; ring
  rw [hz1', norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδpos] at hentry
  have hpowle : δ ^ (d + 1) ≤ δ ^ 2 := pow_le_pow_of_le_one hδpos.le hδ1.le (by omega)
  have hkey : δ⁻¹ ≤ δ * (1 / δ ^ (d + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), inv_mul_eq_div, div_le_iff₀ hδpos]
    nlinarith
  have hfinal : δ⁻¹ ≤ K := by
    have := mul_le_mul_of_nonneg_left hentry hδpos.le
    rw [add_sub_cancel_left, hz1'] at hb
    linarith
  rw [hδ, inv_inv] at hfinal
  linarith [le_abs_self K]

/-- **Transient amplification of the undamped block.** In the `ℓ^∞` operator norm,
`‖(1 + N)^n‖ ≥ C(n, d)`. -/
theorem norm_unipotent_pow_ge_choose (d n : ℕ) :
    ((n.choose d : ℕ) : ℝ) ≤ ‖(1 + shiftBlock ℂ d) ^ n‖ := by
  have h := Matrix.norm_apply_le_linfty_opNorm ((1 + shiftBlock ℂ d) ^ n) (Fin.last d) 0
  rwa [unipotent_pow_corner, Complex.norm_natCast] at h

/-- **Linear growth of the undamped powers.** For `d ≥ 1`, `‖(1 + N)^n‖ ≥ n`
in the `ℓ^∞` operator norm, so `(1 + N)` is not power bounded. -/
theorem norm_unipotent_pow_ge (d n : ℕ) (hd : 1 ≤ d) :
    (n : ℝ) ≤ ‖(1 + shiftBlock ℂ d) ^ n‖ := by
  have h := Matrix.norm_apply_le_linfty_opNorm ((1 + shiftBlock ℂ d) ^ n)
    ⟨1, by omega⟩ 0
  rw [unipotent_pow_apply, if_pos (by simp)] at h
  simpa using h

end DampedJordan

/-! ## Part 3. Koopman isometries -/

section KoopmanBCF

open scoped BoundedContinuousFunction

variable {X Y Z E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [NormedAddCommGroup E]

/-- The Koopman composition operator `f ↦ f ∘ φ` on bounded continuous functions. -/
def koopmanBCF (φ : C(X, Y)) (f : Y →ᵇ E) : X →ᵇ E :=
  f.compContinuous φ

@[simp] theorem koopmanBCF_apply (φ : C(X, Y)) (f : Y →ᵇ E) (x : X) :
    koopmanBCF φ f x = f (φ x) := rfl

/-- The Koopman operator is a contraction for every continuous flow map. -/
theorem norm_koopmanBCF_le (φ : C(X, Y)) (f : Y →ᵇ E) : ‖koopmanBCF φ f‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_compContinuous_le f φ

/-- **Koopman isometry on bounded continuous functions.** For a surjective flow map,
`‖f ∘ φ‖_∞ = ‖f‖_∞`. -/
theorem norm_koopmanBCF (φ : C(X, Y)) (hφ : Function.Surjective φ) (f : Y →ᵇ E) :
    ‖koopmanBCF φ f‖ = ‖f‖ := by
  refine le_antisymm (norm_koopmanBCF_le φ f) ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun y => ?_
  obtain ⟨x, rfl⟩ := hφ y
  exact (koopmanBCF φ f).norm_coe_le_norm x

/-- Composition law: `K_ψ (K_φ f) = K_{φ ∘ ψ} f`. -/
theorem koopmanBCF_comp (φ : C(Y, Z)) (ψ : C(X, Y)) (f : Z →ᵇ E) :
    koopmanBCF ψ (koopmanBCF φ f) = koopmanBCF (φ.comp ψ) f := by
  ext x; rfl

/-- `K_id = id`. -/
theorem koopmanBCF_id (f : Y →ᵇ E) : koopmanBCF (ContinuousMap.id Y) f = f := by
  ext x; rfl

end KoopmanBCF

section KoopmanL2

/-- The Koopman operator on half-densities: `(U_φ f)(x) = √(φ' x) · f (φ x)`. -/
noncomputable def koopmanHalfDensity (φ : ℝ → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => Real.sqrt (deriv φ x) * f (φ x)

/-- **Koopman half-density isometry.** For a differentiable `φ` with `φ' > 0`,
`∫ (U_φ f)² = ∫_{range φ} f²`. -/
theorem koopmanHalfDensity_isometry (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hpos : ∀ x, 0 < deriv φ x) (f : ℝ → ℝ) :
    ∫ x, (koopmanHalfDensity φ f x) ^ 2 = ∫ y in Set.range φ, (f y) ^ 2 := by
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hφ x).hasDerivAt.hasDerivWithinAt)
    (strictMono_of_deriv_pos hpos).injective.injOn (fun y => (f y) ^ 2)
  rw [Set.image_univ, MeasureTheory.Measure.restrict_univ] at hcv
  rw [hcv]
  congr 1
  funext x
  simp only [koopmanHalfDensity, smul_eq_mul, mul_pow, Real.sq_sqrt (hpos x).le,
    abs_of_pos (hpos x)]

/-- For a surjective flow map the half-density Koopman operator preserves `∫ f²`. -/
theorem koopmanHalfDensity_isometry_of_surjective (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hpos : ∀ x, 0 < deriv φ x) (hsurj : Function.Surjective φ) (f : ℝ → ℝ) :
    ∫ x, (koopmanHalfDensity φ f x) ^ 2 = ∫ y, (f y) ^ 2 := by
  rw [koopmanHalfDensity_isometry φ hφ hpos f, hsurj.range_eq, MeasureTheory.Measure.restrict_univ]

/-- Plain composition with `x ↦ a x` rescales `∫ f²` by `a⁻¹` (`a > 0`). -/
theorem integral_sq_comp_mul (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, (f (a * x)) ^ 2 = a⁻¹ * ∫ y, (f y) ^ 2 := by
  have := MeasureTheory.Measure.integral_comp_mul_left (fun y => (f y) ^ 2) a
  rw [this, smul_eq_mul, abs_of_pos (inv_pos.mpr ha)]

theorem integral_gauss_sq_pos : 0 < ∫ y : ℝ, (Real.exp (-y ^ 2)) ^ 2 := by
  have h : (fun y : ℝ => (Real.exp (-y ^ 2)) ^ 2) = fun y => Real.exp (-2 * y ^ 2) := by
    funext y; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, integral_gaussian]
  exact Real.sqrt_pos.mpr (by positivity)

/-- **Plain transport is not an `L²` isometry.** For `a > 0`, `a ≠ 1`, composition with
`x ↦ a x` changes the `L²` norm of the Gaussian `e^{-y²}`. -/
theorem comp_mul_not_isometry (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1) :
    ∫ x, (Real.exp (-(a * x) ^ 2)) ^ 2 ≠ ∫ y : ℝ, (Real.exp (-y ^ 2)) ^ 2 := by
  intro h
  rw [integral_sq_comp_mul a ha (fun y => Real.exp (-y ^ 2))] at h
  have hpos := integral_gauss_sq_pos
  have : a⁻¹ = 1 := by
    have h' : a⁻¹ * (∫ y : ℝ, (Real.exp (-y ^ 2)) ^ 2) = 1 * ∫ y : ℝ, (Real.exp (-y ^ 2)) ^ 2 := by
      rw [one_mul]; exact h
    exact mul_right_cancel₀ hpos.ne' h'
  exact ha1 (inv_eq_one.mp this)

/-- The half-density correction of the same transport, `x ↦ √a f(a x)`, is an `L²` isometry. -/
theorem koopmanHalfDensity_mul_isometry (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, (koopmanHalfDensity (fun x => a * x) f x) ^ 2 = ∫ y, (f y) ^ 2 := by
  have hd : ∀ x, deriv (fun x : ℝ => a * x) x = a := fun x => by simp
  refine koopmanHalfDensity_isometry_of_surjective _
    (by fun_prop : Differentiable ℝ fun x : ℝ => a * x)
    (fun x => by rw [hd]; exact ha) (fun y => ⟨y / a, by show a * (y / a) = y; field_simp⟩) f

/-- **Composition law.** `U_ψ (U_φ f) = U_{φ ∘ ψ} f` (chain rule), for differentiable `φ, ψ`
with `φ' ≥ 0`. -/
theorem koopmanHalfDensity_comp (φ ψ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hφ' : ∀ x, 0 ≤ deriv φ x) (f : ℝ → ℝ) :
    koopmanHalfDensity ψ (koopmanHalfDensity φ f) = koopmanHalfDensity (φ ∘ ψ) f := by
  funext x
  simp only [koopmanHalfDensity, Function.comp_apply]
  rw [deriv_comp x (hφ (ψ x)) (hψ x), Real.sqrt_mul (hφ' (ψ x))]
  ring

/-- `U_id = id`. -/
theorem koopmanHalfDensity_id (f : ℝ → ℝ) : koopmanHalfDensity id f = f := by
  funext x; simp [koopmanHalfDensity]

end KoopmanL2

end ChernoffProductNotes.KreissKoopman
