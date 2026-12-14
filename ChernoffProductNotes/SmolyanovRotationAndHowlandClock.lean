import Mathlib
import ChernoffProductNotes.UniformlyContinuousShiftSchemes

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 3000000

/-!
# Smolyanov rotation schemes, Howland's clock, and two-space theorems

* **Part I (Smolyanov schemes and the Padé resolvent).** On `ℝ →ᵇ ℝ` the quadratic
  rational function `R(B) = 1 + (B − 1) − ½(B − 1)²` of the isometric translation `T_h` has
  `‖R(T_h)ⁿ‖ = 3ⁿ` (`norm_Rquad_pow`), certified by the eigenfunction `cos(πx/h)`. For a
  contraction `B` on a Banach space the probability-generating-function operator
  `∑ p_k Bᵏ` is a contraction, and for every `α > 0` the geometric resolvent
  `R_α(B) = ((1+α) − αB)⁻¹` exists, is a contraction and satisfies `R_α(B) − 1 = αR_α(B)(B − 1)`.
  The rational operator `(1 − τc)⁻¹ F(τ)` with `sup c ≤ −γ < 0` is a strict contraction
  (`article31_pade_contraction`).
* **Part II (Howland's clock).** A contractive evolution family `U(r, s)` defines the autonomous
  clock semigroup `(W_t f)(r) = U(r, r − t) f(r − t)` on `ℝ →ᵇ E`; time-ordered Chernoff products
  are powers of the clock step, with explicit defect bounds.
* **Part III (two-space theorems).** For unbounded generators the second-order estimates are
  stated on a smoothness space `Y ↪ E`: `pgf_two_space_chernoff_tangency`,
  `geoResolvent_two_space_chernoff_tangency` and their embedding forms need only
  `‖Bx − x − τLx‖ ≤ C₁τ²ν` and `‖(B − 1)²x‖ ≤ C₂τ²ν`, never smallness of `‖B − 1‖`; the symmetric
  diffusion shift on `C_b⁴(ℝ) ↪ C_b(ℝ)` satisfies both (`heatShift_geoResolvent_tangency`).
  `two_space_ordered_product_error` / `_rate` give the `O(1/n)` non-autonomous ordered Chernoff
  theorem under stability on `E`, persistence on `Y` and local `O(τ²)` consistency on `Y`.

References: O. G. Smolyanov, H. v. Weizsäcker, O. Wittich, Chernoff's theorem and discrete time
approximations of Brownian motion on manifolds, Potential Anal. 26 (2007); J. S. Howland,
Stationary scattering theory for time-dependent Hamiltonians, Math. Ann. 207 (1974);
P. R. Chernoff, Note on product formulas for operator semigroups, J. Funct. Anal. 2 (1968).
-/

open Filter Topology
open scoped BoundedContinuousFunction

namespace ChernoffProductNotes.SmolyanovHowland

namespace Smolyanov

/-! ## Part I. Smolyanov schemes and the Padé resolvent

### General operator-power norm bounds in a Banach algebra `E →L[ℝ] E` -/

section OperatorPow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Submultiplicative power bound: `‖B‖ ≤ C` implies `‖B^n‖ ≤ C^n`. -/
theorem norm_pow_le_pow (B : E →L[ℝ] E) (C : ℝ) (hC0 : 0 ≤ C) (hC : ‖B‖ ≤ C) (n : ℕ) :
    ‖B ^ n‖ ≤ C ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ih hC (ContinuousLinearMap.opNorm_nonneg B) (pow_nonneg hC0 n)

/-- In particular contractions have contractive powers. -/
theorem norm_pow_le_one_of_norm_le_one (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (k : ℕ) :
    ‖B ^ k‖ ≤ 1 := by simpa using norm_pow_le_pow B 1 zero_le_one hB k

end OperatorPow

/-! ### The isometric Remizov shift and the exact `3^n` blow-up on `ℝ →ᵇ ℝ` -/

/-- The isometric translation (shift) operator `T_h : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ)`,
    `(T_h f)(x) = f(x + h)`. -/
noncomputable def shiftOp (h : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ ⟨fun x => x + h, by fun_prop⟩

@[simp] theorem shiftOp_apply (h : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) : shiftOp h f x = f (x + h) := rfl

theorem norm_shiftOp_le (h : ℝ) : ‖shiftOp h‖ ≤ 1 := by
  unfold shiftOp
  exact BoundedContinuousFunction.norm_compContinuousCLM_le_one
    (β := ℝ) (𝕜 := ℝ) ⟨fun x => x + h, by fun_prop⟩

/-- The eigenfunction `g = cos(π·/h)` of the shift with eigenvalue `-1`. -/
noncomputable def gcos (h : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (Real.pi / h * x))
    (by fun_prop) 1 (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

@[simp] theorem gcos_apply (h x : ℝ) : gcos h x = Real.cos (Real.pi / h * x) := rfl

theorem norm_gcos (h : ℝ) : ‖gcos h‖ = 1 := by
  refine le_antisymm (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _) ?_
  have h0 : gcos h 0 = 1 := by simp
  have hle := (gcos h).norm_coe_le_norm 0
  rw [Real.norm_eq_abs, h0] at hle
  simpa using hle

/-- `T_h cos(π·/h) = -cos(π·/h)`: the shift eigen-relation. -/
theorem shiftOp_gcos (h : ℝ) (hh : h ≠ 0) : shiftOp h (gcos h) = -(gcos h) := by
  ext x
  simp only [shiftOp_apply, gcos_apply, BoundedContinuousFunction.coe_neg, Pi.neg_apply]
  have harg : Real.pi / h * (x + h) = Real.pi / h * x + Real.pi := by
    rw [mul_add, div_mul_cancel₀ Real.pi hh]
  rw [harg, Real.cos_add_pi]

/-- The entire quadratic `R_quad(B) = 1 + (B-1) - (1/2)(B-1)² = -(1/2)•1 + 2•B - (1/2)•B²`. -/
noncomputable def Rquad (h : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (-(1/2 : ℝ)) • 1 + (2 : ℝ) • shiftOp h - (1/2 : ℝ) • (shiftOp h * shiftOp h)

/-- `R_quad(T_h) g = -3 g` on the eigenfunction `g = cos(π·/h)`. -/
theorem Rquad_gcos (h : ℝ) (hh : h ≠ 0) : Rquad h (gcos h) = (-3 : ℝ) • gcos h := by
  have e1 : shiftOp h (gcos h) = -(gcos h) := shiftOp_gcos h hh
  have e2 : (shiftOp h * shiftOp h) (gcos h) = gcos h := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, e1, map_neg, e1, neg_neg]
  have e0 : (1 : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ)) (gcos h) = gcos h := rfl
  unfold Rquad
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, e0, e1, e2]
  module

/-- `(R_quad(T_h))^n g = (-3)^n g`. -/
theorem Rquad_pow_gcos (h : ℝ) (hh : h ≠ 0) (n : ℕ) :
    (Rquad h ^ n) (gcos h) = (-3 : ℝ) ^ n • gcos h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (Rquad h) n, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ih, map_smul, Rquad_gcos h hh, smul_smul, ← pow_succ]

theorem norm_Rquad_le (h : ℝ) : ‖Rquad h‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun f => ?_)
  have hb1 : ‖shiftOp h f‖ ≤ ‖f‖ := by
    refine le_trans ((shiftOp h).le_opNorm f) ?_
    nlinarith [norm_shiftOp_le h, norm_nonneg f]
  have hb2 : ‖(shiftOp h * shiftOp h) f‖ ≤ ‖f‖ := by
    have hmul : ‖shiftOp h * shiftOp h‖ ≤ 1 := by
      rw [ContinuousLinearMap.mul_def]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      nlinarith [norm_shiftOp_le h, ContinuousLinearMap.opNorm_nonneg (shiftOp h)]
    refine le_trans ((shiftOp h * shiftOp h).le_opNorm f) ?_
    nlinarith [hmul, norm_nonneg f]
  have e0 : (1 : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ)) f = f := rfl
  unfold Rquad
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, e0]
  have tri : ‖(-(1/2:ℝ)) • f + (2:ℝ) • shiftOp h f - (1/2:ℝ) • (shiftOp h * shiftOp h) f‖
      ≤ ‖(-(1/2:ℝ)) • f‖ + ‖(2:ℝ) • shiftOp h f‖ + ‖(1/2:ℝ) • (shiftOp h * shiftOp h) f‖ := by
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  refine tri.trans ?_
  rw [norm_smul, norm_smul, norm_smul]
  have n1 : ‖(-(1/2):ℝ)‖ = 1/2 := by rw [Real.norm_eq_abs]; norm_num
  have n2 : ‖(2:ℝ)‖ = 2 := by rw [Real.norm_eq_abs]; norm_num
  have n3 : ‖(1/2:ℝ)‖ = 1/2 := by rw [Real.norm_eq_abs]; norm_num
  rw [n1, n2, n3]
  nlinarith [hb1, hb2, norm_nonneg f]

/-- **Exact operator blow-up.** `‖(R_quad(T_h))^n‖ = 3^n`. -/
theorem norm_Rquad_pow (h : ℝ) (hh : h ≠ 0) (n : ℕ) : ‖Rquad h ^ n‖ = 3 ^ n := by
  refine le_antisymm ?_ ?_
  · exact norm_pow_le_pow (Rquad h) 3 (by norm_num) (norm_Rquad_le h) n
  · have e3 : ‖(-3 : ℝ) ^ n‖ = 3 ^ n := by rw [Real.norm_eq_abs, abs_pow]; norm_num
    have hle := (Rquad h ^ n).le_opNorm (gcos h)
    rw [Rquad_pow_gcos h hh n, norm_smul, norm_gcos, mul_one, mul_one, e3] at hle
    exact hle

/-- The exact operator norm `‖R_quad(T_h)‖ = 3`. -/
theorem norm_Rquad (h : ℝ) (hh : h ≠ 0) : ‖Rquad h‖ = 3 := by
  have := norm_Rquad_pow h hh 1; simpa using this

/-- The blow-up diverges: `‖(R_quad(T_h))^n‖ → +∞`. -/
theorem Rquad_pow_norm_tendsto (h : ℝ) (hh : h ≠ 0) :
    Filter.Tendsto (fun n => ‖Rquad h ^ n‖) Filter.atTop Filter.atTop := by
  have hfun : (fun n => ‖Rquad h ^ n‖) = (fun n => (3 : ℝ) ^ n) :=
    funext (fun n => norm_Rquad_pow h hh n)
  rw [hfun]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-! ### Infinite-dim operator PGF theorem and geometric-resolvent repair -/

section PGF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Operator PGF summability.** For a probability sequence `p` and a contraction `B`,
    the series `∑' k, p_k • B^k` is summable in operator norm. -/
theorem pgf_summable (p : ℕ → ℝ) (B : E →L[ℝ] E) (hp0 : ∀ k, 0 ≤ p k)
    (hps : Summable p) (hB : ‖B‖ ≤ 1) : Summable (fun k => p k • B ^ k) :=
  Summable.of_norm_bounded hps (fun k => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 k)]
    exact (mul_le_mul_of_nonneg_left (norm_pow_le_one_of_norm_le_one B hB k)
      (hp0 k)).trans_eq (mul_one _))

/-- **Operator PGF contraction.** `‖∑' k, p_k • B^k‖ ≤ 1`. -/
theorem pgf_norm_le_one (p : ℕ → ℝ) (B : E →L[ℝ] E) (hp0 : ∀ k, 0 ≤ p k)
    (hps : HasSum p 1) (hB : ‖B‖ ≤ 1) : ‖∑' k, p k • B ^ k‖ ≤ 1 := by
  have hbnd : ∀ k, ‖p k • B ^ k‖ ≤ p k := fun k => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 k)]
    exact (mul_le_mul_of_nonneg_left (norm_pow_le_one_of_norm_le_one B hB k)
      (hp0 k)).trans_eq (mul_one _)
  have hsn : Summable (fun k => ‖p k • B ^ k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbnd hps.summable
  calc ‖∑' k, p k • B ^ k‖ ≤ ∑' k, ‖p k • B ^ k‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k, p k := hsn.tsum_le_tsum hbnd hps.summable
    _ = 1 := hps.tsum_eq

/-- Uniform power stability of the PGF operator: `‖(∑' k, p_k • B^k)^n‖ ≤ 1`. -/
theorem pgf_pow_norm_le_one (p : ℕ → ℝ) (B : E →L[ℝ] E) (hp0 : ∀ k, 0 ≤ p k)
    (hps : HasSum p 1) (hB : ‖B‖ ≤ 1) (n : ℕ) : ‖(∑' k, p k • B ^ k) ^ n‖ ≤ 1 :=
  norm_pow_le_one_of_norm_le_one _ (pgf_norm_le_one p B hp0 hps hB) n

/-- The geometric (Neumann) resolvent `R_α(B) = (1+α)⁻¹ • ∑' k, (α/(1+α) • B)^k`. -/
noncomputable def geoResolvent (B : E →L[ℝ] E) (α : ℝ) : E →L[ℝ] E :=
  (1 + α)⁻¹ • ∑' k, ((α / (1 + α)) • B) ^ k

theorem norm_t_lt_one (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α) :
    ‖(α / (1 + α)) • B‖ < 1 := by
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have hr0 : (0 : ℝ) ≤ α / (1 + α) := by positivity
  have hr1 : α / (1 + α) < 1 := by rw [div_lt_one h1α]; linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
  calc α / (1 + α) * ‖B‖ ≤ α / (1 + α) * 1 := mul_le_mul_of_nonneg_left hB hr0
    _ = α / (1 + α) := mul_one _
    _ < 1 := hr1

theorem D_factor (B : E →L[ℝ] E) (α : ℝ) (hα : 0 < α) :
    (1 + α : ℝ) • (1 : E →L[ℝ] E) - α • B
      = (1 + α) • ((1 : E →L[ℝ] E) - (α / (1 + α)) • B) := by
  have h1α : (1 : ℝ) + α ≠ 0 := by positivity
  have key : (1 + α) * (α / (1 + α)) = α := by field_simp
  rw [smul_sub, smul_smul, key]

/-- `((1+α)•1 - α•B) * R_α(B) = 1`. -/
theorem geoResolvent_mul (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α) :
    ((1 + α : ℝ) • (1 : E →L[ℝ] E) - α • B) * geoResolvent B α = 1 := by
  have ht := norm_t_lt_one B hB α hα
  have h1α : (1 : ℝ) + α ≠ 0 := by positivity
  unfold geoResolvent
  rw [D_factor B α hα, smul_mul_smul_comm, mul_neg_geom_series _ ht, mul_inv_cancel₀ h1α, one_smul]

/-- `R_α(B) * ((1+α)•1 - α•B) = 1`. -/
theorem mul_geoResolvent (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α) :
    geoResolvent B α * ((1 + α : ℝ) • (1 : E →L[ℝ] E) - α • B) = 1 := by
  have ht := norm_t_lt_one B hB α hα
  have h1α : (1 : ℝ) + α ≠ 0 := by positivity
  unfold geoResolvent
  rw [D_factor B α hα, smul_mul_smul_comm, geom_series_mul_neg _ ht, inv_mul_cancel₀ h1α, one_smul]

/-- **Smolyanov repair, invertibility.** For every `α > 0` (no smallness of `‖B-1‖`),
    `(1+α)•1 - α•B` is a unit in `E →L[ℝ] E`. -/
theorem isUnit_D (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α) :
    IsUnit ((1 + α : ℝ) • (1 : E →L[ℝ] E) - α • B) :=
  ⟨⟨_, geoResolvent B α, geoResolvent_mul B hB α hα, mul_geoResolvent B hB α hα⟩, rfl⟩

/-- **Smolyanov repair, contraction.** `‖R_α(B)‖ ≤ 1`. -/
theorem norm_geoResolvent_le (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α) :
    ‖geoResolvent B α‖ ≤ 1 := by
  set t := (α / (1 + α)) • B with ht_def
  have ht : ‖t‖ < 1 := norm_t_lt_one B hB α hα
  have h1α : (0 : ℝ) < 1 + α := by linarith
  have htnn : (0 : ℝ) ≤ ‖t‖ := norm_nonneg t
  have htr : ‖t‖ ≤ α / (1 + α) := by
    rw [ht_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ α/(1+α))]
    calc α / (1 + α) * ‖B‖ ≤ α / (1 + α) * 1 := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = α / (1 + α) := mul_one _
  have hgeomR : Summable (fun k => ‖t‖ ^ k) := summable_geometric_of_lt_one htnn ht
  have hpow : ∀ k, ‖t ^ k‖ ≤ ‖t‖ ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_def]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul ih le_rfl (norm_nonneg t) (pow_nonneg (norm_nonneg t) k)
  have hsn : Summable (fun k => ‖t ^ k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hpow hgeomR
  have hSop : ‖∑' k, t ^ k‖ ≤ (1 - ‖t‖)⁻¹ := by
    calc ‖∑' k, t ^ k‖ ≤ ∑' k, ‖t ^ k‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' k, ‖t‖ ^ k := hsn.tsum_le_tsum hpow hgeomR
      _ = (1 - ‖t‖)⁻¹ := tsum_geometric_of_lt_one htnn ht
  have hge : 1 / (1 + α) ≤ 1 - ‖t‖ := by
    have he : (1 : ℝ) - α / (1 + α) = 1 / (1 + α) := by field_simp; ring
    linarith [htr, he]
  have hfin : (1 - ‖t‖)⁻¹ ≤ 1 + α := by
    rw [← one_div]
    calc 1 / (1 - ‖t‖) ≤ 1 / (1 / (1 + α)) := one_div_le_one_div_of_le (by positivity) hge
      _ = 1 + α := one_div_one_div _
  unfold geoResolvent
  simp only [← ht_def]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (1+α)⁻¹)]
  calc (1 + α)⁻¹ * ‖∑' k, t ^ k‖
      ≤ (1 + α)⁻¹ * (1 - ‖t‖)⁻¹ := mul_le_mul_of_nonneg_left hSop (by positivity)
    _ ≤ (1 + α)⁻¹ * (1 + α) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- **Exact operator tangency identity.** `R_α(B) - 1 = α • (R_α(B) * (B - 1))`. -/
theorem geoResolvent_tangency (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α) :
    geoResolvent B α - 1 = α • (geoResolvent B α * (B - 1)) := by
  have hD := mul_geoResolvent B hB α hα
  rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, add_smul, one_smul] at hD
  rw [mul_sub, mul_one, smul_sub]
  have hGB : α • (geoResolvent B α * B)
      = geoResolvent B α + α • geoResolvent B α - 1 := by rw [← hD]; abel
  rw [hGB]; abel

/-- **Non-commutative second-order operator identity + inductive bound.** For a contraction
    `B` (`‖B‖ ≤ 1`) and every `k : ℕ`:
    `‖B ^ k - 1 - k • (B - 1)‖ ≤ (k(k-1)/2) ‖B - 1‖²`.
    The inductive step rests on the exact Banach-algebra identity
    `B^(k+1) - 1 - (k+1)•(B-1) = B * (B^k - 1 - k•(B-1)) + k • (B-1)²`. -/
theorem norm_pow_sub_one_sub_smul_le (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (k : ℕ) :
    ‖B ^ k - 1 - (k : ℝ) • (B - 1)‖ ≤ ((k : ℝ) * ((k : ℝ) - 1) / 2) * ‖B - 1‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : B ^ (k + 1) - 1 - ((k : ℝ) + 1) • (B - 1)
        = B * (B ^ k - 1 - (k : ℝ) • (B - 1)) + (k : ℝ) • ((B - 1) ^ 2) := by
      have p1 : B * (B ^ k - 1 - (k : ℝ) • (B - 1))
          = B * B ^ k - B - (k : ℝ) • (B * B - B) := by
        rw [mul_sub, mul_sub, mul_one, mul_smul_comm, mul_sub, mul_one]
      have p2 : ((B - 1) ^ 2 : E →L[ℝ] E) = B * B - B - B + 1 := by
        rw [sq, mul_sub, sub_mul, sub_mul, mul_one, one_mul, one_mul]; abel
      rw [p1, p2, pow_succ']; module
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast, hid]
    refine (norm_add_le _ _).trans ?_
    have hb1 : ‖B * (B ^ k - 1 - (k : ℝ) • (B - 1))‖
        ≤ 1 * (((k : ℝ) * ((k : ℝ) - 1) / 2) * ‖B - 1‖ ^ 2) :=
      (norm_mul_le _ _).trans (mul_le_mul hB ih (norm_nonneg _) zero_le_one)
    have hb2 : ‖(k : ℝ) • ((B - 1) ^ 2)‖ ≤ (k : ℝ) * ‖B - 1‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
      gcongr
      exact norm_pow_le_pow (B - 1) ‖B - 1‖ (norm_nonneg _) le_rfl 2
    nlinarith [hb1, hb2, pow_nonneg (norm_nonneg (B - 1)) 2]

/-- **Smolyanov second-moment PGF tangency.** For a probability sequence `p` with first
    moment `α = ∑' k, k • p_k` and summable second moment, and any contraction `B`, the
    probability-generating operator `R_p(B) = ∑' k, p_k • B^k` is tangent to `1 + α•(B-1)`
    with the exact quadratic saturation
    `‖R_p(B) - 1 - α•(B - 1)‖ ≤ (½ · ∑' k, k(k-1) p_k) ‖B - 1‖²`. -/
theorem pgf_second_moment_tangency (p : ℕ → ℝ) (B : E →L[ℝ] E) (α : ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hps : HasSum p 1)
    (hα : ∑' k : ℕ, (k : ℝ) * p k = α)
    (hsq : Summable (fun k : ℕ => (k : ℝ) ^ 2 * p k)) (hB : ‖B‖ ≤ 1) :
    ‖(∑' k : ℕ, p k • B ^ k) - 1 - α • (B - 1)‖
      ≤ ((1 / 2 : ℝ) * ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * p k) * ‖B - 1‖ ^ 2 := by
  have hk1 : Summable (fun k : ℕ => (k : ℝ) * p k) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg k) (hp0 k)) ?_ hsq
    intro k
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
      nlinarith [mul_nonneg (mul_nonneg hk (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)) (hp0 k)]
  have hk1' : Summable (fun k : ℕ => p k * (k : ℝ)) := by
    have hc : (fun k : ℕ => p k * (k : ℝ)) = (fun k : ℕ => (k : ℝ) * p k) := by funext k; ring
    rw [hc]; exact hk1
  have hkk : Summable (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * p k) := by
    have heq : (fun k : ℕ => (k : ℝ) * ((k : ℝ) - 1) * p k)
        = fun k : ℕ => (k : ℝ) ^ 2 * p k - (k : ℝ) * p k := by funext k; ring
    rw [heq]; exact hsq.sub hk1
  have hps_sum : Summable p := hps.summable
  have hSB : Summable (fun k => p k • B ^ k) := pgf_summable p B hp0 hps_sum hB
  have hS1 : Summable (fun k => p k • (1 : E →L[ℝ] E)) := hps_sum.smul_const 1
  have hSk : Summable (fun k => (p k * (k : ℝ)) • (B - 1)) := hk1'.smul_const (B - 1)
  have hterm : (fun k => p k • (B ^ k - 1 - (k : ℝ) • (B - 1)))
      = fun k => (p k • B ^ k - p k • (1 : E →L[ℝ] E)) - (p k * (k : ℝ)) • (B - 1) := by
    funext k; rw [smul_sub, smul_sub, smul_smul]
  have hsumeq : ∑' k : ℕ, p k * (k : ℝ) = α := by
    rw [← hα]; exact tsum_congr (fun k => mul_comm _ _)
  have hH : HasSum (fun k : ℕ => p k * (k : ℝ)) α := hsumeq ▸ hk1'.hasSum
  have htsum : (∑' k : ℕ, p k • (B ^ k - 1 - (k : ℝ) • (B - 1)))
      = (∑' k : ℕ, p k • B ^ k) - 1 - α • (B - 1) := by
    rw [hterm, Summable.tsum_sub (hSB.sub hS1) hSk, Summable.tsum_sub hSB hS1,
        (hps.smul_const (1 : E →L[ℝ] E)).tsum_eq, (hH.smul_const (B - 1)).tsum_eq, one_smul]
  rw [← htsum]
  have hbd : ∀ k : ℕ, ‖p k • (B ^ k - 1 - (k : ℝ) • (B - 1))‖
      ≤ ((k : ℝ) * ((k : ℝ) - 1) * p k) * (‖B - 1‖ ^ 2 / 2) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 k)]
    nlinarith [mul_le_mul_of_nonneg_left (norm_pow_sub_one_sub_smul_le B hB k) (hp0 k),
      norm_nonneg (B ^ k - 1 - (k : ℝ) • (B - 1)), hp0 k]
  have hgsum : Summable (fun k : ℕ => ((k : ℝ) * ((k : ℝ) - 1) * p k) * (‖B - 1‖ ^ 2 / 2)) :=
    hkk.mul_right _
  have hnsum : Summable (fun k => ‖p k • (B ^ k - 1 - (k : ℝ) • (B - 1))‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbd hgsum
  calc ‖∑' k : ℕ, p k • (B ^ k - 1 - (k : ℝ) • (B - 1))‖
      ≤ ∑' k : ℕ, ‖p k • (B ^ k - 1 - (k : ℝ) • (B - 1))‖ := norm_tsum_le_tsum_norm hnsum
    _ ≤ ∑' k : ℕ, ((k : ℝ) * ((k : ℝ) - 1) * p k) * (‖B - 1‖ ^ 2 / 2) :=
        hnsum.tsum_le_tsum hbd hgsum
    _ = ((1 / 2 : ℝ) * ∑' k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * p k) * ‖B - 1‖ ^ 2 := by
        rw [tsum_mul_right]; ring

end PGF

/-! ### article31 (2024): strict rational Padé contraction at `λ = 0` -/

/-- Multiplication operator `mulOp w : f ↦ w * f` on `ℝ →ᵇ ℝ`, with `‖mulOp w‖ ≤ ‖w‖`. -/
noncomputable def mulOp (w : ℝ →ᵇ ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => w * f
      map_add' := fun f g => mul_add w f g
      map_smul' := fun c f => mul_smul_comm c w f }
    ‖w‖ (fun f => norm_mul_le w f)

@[simp] theorem mulOp_apply (w f : ℝ →ᵇ ℝ) : mulOp w f = w * f := rfl

theorem norm_mulOp_le (w : ℝ →ᵇ ℝ) : ‖mulOp w‖ ≤ ‖w‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg w) _

/-- The symmetric Chernov–Remizov diffusion shift `F_rem(τ) = ½(T_{a√(2τ)} + T_{-a√(2τ)})`. -/
noncomputable def heatShift (a τ : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (1/2 : ℝ) • shiftOp (a * Real.sqrt (2 * τ)) + (1/2 : ℝ) • shiftOp (-(a * Real.sqrt (2 * τ)))

theorem norm_heatShift_le (a τ : ℝ) : ‖heatShift a τ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => ?_)
  have hb1 : ‖shiftOp (a * Real.sqrt (2 * τ)) f‖ ≤ ‖f‖ := by
    refine le_trans ((shiftOp _).le_opNorm f) ?_
    nlinarith [norm_shiftOp_le (a * Real.sqrt (2 * τ)), norm_nonneg f]
  have hb2 : ‖shiftOp (-(a * Real.sqrt (2 * τ))) f‖ ≤ ‖f‖ := by
    refine le_trans ((shiftOp _).le_opNorm f) ?_
    nlinarith [norm_shiftOp_le (-(a * Real.sqrt (2 * τ))), norm_nonneg f]
  unfold heatShift
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul]
  have n12 : ‖(1/2:ℝ)‖ = 1/2 := by rw [Real.norm_eq_abs]; norm_num
  simp only [n12]
  nlinarith [hb1, hb2, norm_nonneg f]

/-- **article31 strict contraction at `λ = 0`.** For a potential well `sup c ≤ -γ < 0`
    (arbitrarily deep), the rational Padé operator `M_τ f = (1-τc)⁻¹ • (F_rem(τ) f)` is a
    strict contraction with `‖M_τ‖ ≤ 1/(1+τγ) < 1`, so the stationary resolvent Neumann series
    converges directly at `λ = 0` — breaking the `Re λ > ‖c‖_∞` barrier. -/
theorem article31_pade_contraction (a : ℝ) (c : ℝ →ᵇ ℝ) (γ τ : ℝ)
    (hγ : 0 < γ) (hτ : 0 < τ) (hc : ∀ x, c x ≤ -γ) :
    ∃ w : ℝ →ᵇ ℝ, (∀ x, w x = (1 - τ * c x)⁻¹) ∧
      ‖mulOp w ∘L heatShift a τ‖ ≤ (1 + τ * γ)⁻¹ ∧ (1 + τ * γ)⁻¹ < 1 := by
  have hτγ : (0 : ℝ) < 1 + τ * γ := by positivity
  have hden : ∀ x, (1 : ℝ) + τ * γ ≤ 1 - τ * c x := by
    intro x
    have h2 : τ * c x ≤ τ * (-γ) := mul_le_mul_of_nonneg_left (hc x) hτ.le
    rw [mul_neg] at h2; linarith
  have hdenpos : ∀ x, (0 : ℝ) < 1 - τ * c x := fun x => lt_of_lt_of_le hτγ (hden x)
  have hcont : Continuous (fun x => (1 - τ * c x)⁻¹) := by
    refine Continuous.inv₀ ?_ (fun x => ne_of_gt (hdenpos x))
    exact continuous_const.sub (continuous_const.mul c.continuous)
  have hbd : ∀ x, ‖(1 - τ * c x)⁻¹‖ ≤ (1 + τ * γ)⁻¹ := by
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hdenpos x)), ← one_div, ← one_div]
    exact one_div_le_one_div_of_le hτγ (hden x)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (1 - τ * c x)⁻¹) hcont
      ((1 + τ * γ)⁻¹) hbd, fun x => rfl, ?_, ?_⟩
  · have hwnorm : ‖BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (1 - τ * c x)⁻¹) hcont
        ((1 + τ * γ)⁻¹) hbd‖ ≤ (1 + τ * γ)⁻¹ :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _
    calc ‖mulOp _ ∘L heatShift a τ‖
        ≤ ‖mulOp _‖ * ‖heatShift a τ‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 + τ * γ)⁻¹ * 1 :=
          mul_le_mul (le_trans (norm_mulOp_le _) hwnorm) (norm_heatShift_le a τ)
            (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
      _ = (1 + τ * γ)⁻¹ := mul_one _
  · rw [inv_lt_one₀ hτγ]; nlinarith [mul_pos hτ hγ]


end Smolyanov

namespace Howland

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A contractive, diagonally strongly continuous two-parameter evolution family. -/
structure EvolutionFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The propagator `U r s` from time `s` to time `r`. -/
  U : ℝ → ℝ → E →L[ℝ] E
  diag : ∀ r, U r r = 1
  comp : ∀ r s q, q ≤ s → s ≤ r → U r s * U s q = U r q
  norm_le : ∀ r s, s ≤ r → ‖U r s‖ ≤ 1
  strong : ∀ t, 0 ≤ t → ∀ x, Continuous (fun r => U r (r - t) x)

/-- A time-dependent family of one-step Chernoff contractions `F r τ`. -/
structure ChernoffFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The one-step Chernoff operator at world time `r` with step `τ`. -/
  F : ℝ → ℝ → E →L[ℝ] E
  norm_le : ∀ r τ, 0 ≤ τ → ‖F r τ‖ ≤ 1
  strong : ∀ τ, 0 ≤ τ → ∀ x, Continuous (fun r => F r τ x)

/-- Strong continuity plus a uniform contraction bound gives continuity of
`r ↦ G r (g r)` along any continuous path `g`. -/
theorem continuous_apply_of_strong {G : ℝ → E →L[ℝ] E} (hG : ∀ r, ‖G r‖ ≤ 1)
    (hs : ∀ x, Continuous fun r => G r x) {g : ℝ → E} (hg : Continuous g) :
    Continuous fun r => G r (g r) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun r => ‖g r - g r₀‖) (𝓝 r₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hg.tendsto r₀)
  have h2 : Tendsto (fun r => ‖G r (g r₀) - G r₀ (g r₀)‖) (𝓝 r₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((hs (g r₀)).tendsto r₀)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) h3
  have hsplit : G r (g r) - G r₀ (g r₀) = G r (g r - g r₀) + (G r (g r₀) - G r₀ (g r₀)) := by
    rw [map_sub]; abel
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
  calc ‖G r (g r - g r₀)‖ ≤ ‖G r‖ * ‖g r - g r₀‖ := (G r).le_opNorm _
    _ ≤ 1 * ‖g r - g r₀‖ := mul_le_mul_of_nonneg_right (hG r) (norm_nonneg _)
    _ = ‖g r - g r₀‖ := one_mul _

/-! ## Part II. Howland's clock

### The Howland clock -/

/-- The underlying bounded continuous function of `W_t f`. -/
noncomputable def howlandClockFun (U : EvolutionFamily E) (t : ℝ) (ht : 0 ≤ t) (f : ℝ →ᵇ E) :
    ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun r => U.U r (r - t) (f (r - t)))
    (continuous_apply_of_strong (fun r => U.norm_le r (r - t) (by linarith)) (U.strong t ht)
      (f.continuous.comp (continuous_id.sub continuous_const)))
    ‖f‖
    (fun r => by
      calc ‖U.U r (r - t) (f (r - t))‖ ≤ ‖U.U r (r - t)‖ * ‖f (r - t)‖ := (U.U r (r - t)).le_opNorm _
        _ ≤ 1 * ‖f‖ := mul_le_mul (U.norm_le r (r - t) (by linarith)) (f.norm_coe_le_norm _)
            (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _)

/-- **Howland's clock operator** `(W_t f) r = U r (r - t) (f (r - t))` on `ℝ →ᵇ E`. -/
noncomputable def howlandClock (U : EvolutionFamily E) (t : ℝ) (ht : 0 ≤ t) :
    (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := howlandClockFun U t ht
      map_add' := fun f g => by
        ext r; simp [howlandClockFun]
      map_smul' := fun c f => by
        ext r; simp [howlandClockFun] }
    1
    (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun r => ?_
      calc ‖U.U r (r - t) (f (r - t))‖ ≤ ‖U.U r (r - t)‖ * ‖f (r - t)‖ := (U.U r (r - t)).le_opNorm _
        _ ≤ 1 * ‖f‖ := mul_le_mul (U.norm_le r (r - t) (by linarith)) (f.norm_coe_le_norm _)
            (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _)

@[simp] theorem howlandClock_apply (U : EvolutionFamily E) (t : ℝ) (ht : 0 ≤ t) (f : ℝ →ᵇ E)
    (r : ℝ) : howlandClock U t ht f r = U.U r (r - t) (f (r - t)) := rfl

/-- The Howland clock is a contraction on `ℝ →ᵇ E`. -/
theorem norm_howlandClock_le_one (U : EvolutionFamily E) (t : ℝ) (ht : 0 ≤ t) :
    ‖howlandClock U t ht‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `W_0 = 1`. -/
theorem howlandClock_zero (U : EvolutionFamily E) : howlandClock U 0 le_rfl = 1 := by
  refine ContinuousLinearMap.ext fun f => BoundedContinuousFunction.ext fun r => ?_
  simp [U.diag]

/-- **Exact autonomous semigroup law** `W_{s+t} = W_s ∘ W_t`. -/
theorem howlandClock_add (U : EvolutionFamily E) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    howlandClock U (s + t) (add_nonneg hs ht) = (howlandClock U s hs).comp (howlandClock U t ht) := by
  refine ContinuousLinearMap.ext fun f => BoundedContinuousFunction.ext fun r => ?_
  simp only [ContinuousLinearMap.comp_apply, howlandClock_apply]
  rw [sub_add_eq_sub_sub, ← U.comp r (r - s) (r - s - t) (by linarith) (by linarith)]
  rfl

/-- Powers of the clock: `W_τ ^ n = W_{n τ}`. -/
theorem howlandClock_pow (U : EvolutionFamily E) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) :
    (howlandClock U τ hτ) ^ n = howlandClock U (n * τ) (by positivity) := by
  induction n with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact (howlandClock_zero U).symm
  | succ n ih =>
      rw [pow_succ', ih]
      have h := howlandClock_add U τ (n * τ) hτ (by positivity)
      have he : τ + (n : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      simp only [he] at h
      rw [h]; rfl

/-! ### The autonomous Chernoff clock step and the ordered product -/

/-- The underlying function of the autonomous clock step. -/
noncomputable def clockStepFun (F : ChernoffFamily E) (τ : ℝ) (hτ : 0 ≤ τ) (f : ℝ →ᵇ E) :
    ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun r => F.F r τ (f (r - τ)))
    (continuous_apply_of_strong (fun r => F.norm_le r τ hτ) (F.strong τ hτ)
      (f.continuous.comp (continuous_id.sub continuous_const)))
    ‖f‖
    (fun r => by
      calc ‖F.F r τ (f (r - τ))‖ ≤ ‖F.F r τ‖ * ‖f (r - τ)‖ := (F.F r τ).le_opNorm _
        _ ≤ 1 * ‖f‖ := mul_le_mul (F.norm_le r τ hτ) (f.norm_coe_le_norm _)
            (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _)

/-- **Autonomous Chernoff clock step** `(C_τ f) r = F r τ (f (r - τ))`. -/
noncomputable def clockStep (F : ChernoffFamily E) (τ : ℝ) (hτ : 0 ≤ τ) :
    (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := clockStepFun F τ hτ
      map_add' := fun f g => by
        ext r; simp [clockStepFun]
      map_smul' := fun c f => by
        ext r; simp [clockStepFun] }
    1
    (fun f => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun r => ?_
      calc ‖F.F r τ (f (r - τ))‖ ≤ ‖F.F r τ‖ * ‖f (r - τ)‖ := (F.F r τ).le_opNorm _
        _ ≤ 1 * ‖f‖ := mul_le_mul (F.norm_le r τ hτ) (f.norm_coe_le_norm _)
            (norm_nonneg _) zero_le_one
        _ = ‖f‖ := one_mul _)

@[simp] theorem clockStep_apply (F : ChernoffFamily E) (τ : ℝ) (hτ : 0 ≤ τ) (f : ℝ →ᵇ E)
    (r : ℝ) : clockStep F τ hτ f r = F.F r τ (f (r - τ)) := rfl

/-- The clock step is a contraction on `ℝ →ᵇ E`. -/
theorem norm_clockStep_le_one (F : ChernoffFamily E) (τ : ℝ) (hτ : 0 ≤ τ) :
    ‖clockStep F τ hτ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The time-ordered Chernoff product with step `τ`, ending at world time `r`:
`F r τ * F (r - τ) τ * ⋯ * F (r - (n-1)τ) τ`. -/
noncomputable def orderedProduct (F : ChernoffFamily E) (τ : ℝ) : ℕ → ℝ → E →L[ℝ] E
  | 0, _ => 1
  | n + 1, r => F.F r τ * orderedProduct F τ n (r - τ)

/-- The ordered Chernoff product over `[r - t, r]` with `n` equal steps. -/
noncomputable def orderedChernoffProduct (F : ChernoffFamily E) (r t : ℝ) (n : ℕ) : E →L[ℝ] E :=
  orderedProduct F (t / n) n r

/-- **`n`-th power of the clock step** = the time-ordered Chernoff product. -/
theorem clockStep_pow_apply (F : ChernoffFamily E) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ)
    (f : ℝ →ᵇ E) (r : ℝ) :
    (((clockStep F τ hτ) ^ n) f) r = orderedProduct F τ n r (f (r - n * τ)) := by
  induction n generalizing r with
  | zero => simp [orderedProduct]
  | succ n ih =>
      rw [pow_succ']
      change F.F r τ ((((clockStep F τ hτ) ^ n) f) (r - τ)) = _
      rw [ih]
      have h : r - τ - (n : ℝ) * τ = r - ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      rw [h]; rfl

/-- **Chernoff–Howland product formula** (`n ≥ 1`):
`((C_{t/n}) ^ n f) r = orderedChernoffProduct F r t n (f (r - t))`. -/
theorem howland_chernoff_clock_product (F : ChernoffFamily E) (t : ℝ) (ht : 0 ≤ t) (n : ℕ)
    (hn : 1 ≤ n) (f : ℝ →ᵇ E) (r : ℝ) :
    (((clockStep F (t / n) (div_nonneg ht (Nat.cast_nonneg n))) ^ n) f) r
      = orderedChernoffProduct F r t n (f (r - t)) := by
  rw [clockStep_pow_apply]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have h : (n : ℝ) * (t / n) = t := by field_simp
  rw [h]; rfl

/-! ### Telescoping error of the ordered product -/

/-- The `j`-th one-step defect of the ordered product, evaluated on the exact intermediate state. -/
noncomputable def defectTerm (U : EvolutionFamily E) (F : ChernoffFamily E) (τ : ℝ) (n : ℕ)
    (r : ℝ) (x : E) (j : ℕ) : ℝ :=
  ‖F.F (r - j * τ) τ (U.U (r - j * τ - τ) (r - n * τ) x)
    - U.U (r - j * τ) (r - j * τ - τ) (U.U (r - j * τ - τ) (r - n * τ) x)‖

/-- **Telescoping estimate**: the ordered Chernoff product differs from the exact evolution
`U r (r - nτ)` by at most the sum of the one-step defects along the exact trajectory. -/
theorem orderedProduct_sub_evolution_le (U : EvolutionFamily E) (F : ChernoffFamily E)
    (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ) (r : ℝ) (x : E) :
    ‖orderedProduct F τ n r x - U.U r (r - n * τ) x‖
      ≤ ∑ j ∈ Finset.range n, defectTerm U F τ n r x j := by
  induction n generalizing r with
  | zero => simp [orderedProduct, U.diag]
  | succ n ih =>
      set y := U.U (r - τ) (r - ((n + 1 : ℕ) : ℝ) * τ) x with hy
      have hnτ : 0 ≤ (n : ℝ) * τ := by positivity
      have hcomp : U.U r (r - ((n + 1 : ℕ) : ℝ) * τ) x = U.U r (r - τ) y := by
        rw [hy, ← ContinuousLinearMap.mul_apply,
          U.comp r (r - τ) _ (by push_cast; linarith) (by linarith)]
      have hIH := ih (r - τ)
      have harg : r - τ - (n : ℝ) * τ = r - ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      rw [harg] at hIH
      have key : orderedProduct F τ (n + 1) r x - U.U r (r - ((n + 1 : ℕ) : ℝ) * τ) x
          = F.F r τ (orderedProduct F τ n (r - τ) x - y) + (F.F r τ y - U.U r (r - τ) y) := by
        rw [hcomp, map_sub]
        change F.F r τ (orderedProduct F τ n (r - τ) x) - U.U r (r - τ) y = _
        abel
      rw [key, Finset.sum_range_succ']
      have hterm : ∀ j : ℕ, defectTerm U F τ (n + 1) r x (j + 1) = defectTerm U F τ n (r - τ) x j := by
        intro j
        simp only [defectTerm]
        push_cast
        ring_nf
      have h0 : defectTerm U F τ (n + 1) r x 0 = ‖F.F r τ y - U.U r (r - τ) y‖ := by
        simp only [defectTerm, hy]
        push_cast
        ring_nf
      simp only [hterm, h0]
      refine le_trans (norm_add_le _ _) (add_le_add ?_ le_rfl)
      calc ‖F.F r τ (orderedProduct F τ n (r - τ) x - y)‖
          ≤ ‖F.F r τ‖ * ‖orderedProduct F τ n (r - τ) x - y‖ := (F.F r τ).le_opNorm _
        _ ≤ 1 * ‖orderedProduct F τ n (r - τ) x - y‖ :=
            mul_le_mul_of_nonneg_right (F.norm_le r τ hτ) (norm_nonneg _)
        _ = ‖orderedProduct F τ n (r - τ) x - y‖ := one_mul _
        _ ≤ _ := hIH

/-- Uniform version: a local defect `‖F s τ z − U s (s−τ) z‖ ≤ δ ‖z‖` yields the global
bound `n δ ‖x‖`. -/
theorem orderedProduct_sub_evolution_le_uniform (U : EvolutionFamily E) (F : ChernoffFamily E)
    (τ : ℝ) (hτ : 0 ≤ τ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ s z, ‖F.F s τ z - U.U s (s - τ) z‖ ≤ δ * ‖z‖) (n : ℕ) (r : ℝ) (x : E) :
    ‖orderedProduct F τ n r x - U.U r (r - n * τ) x‖ ≤ n * δ * ‖x‖ := by
  refine le_trans (orderedProduct_sub_evolution_le U F τ hτ n r x) ?_
  have hb : ∀ j ∈ Finset.range n, defectTerm U F τ n r x j ≤ δ * ‖x‖ := by
    intro j hj
    have hjn : (j : ℝ) + 1 ≤ n := by
      have := Finset.mem_range.mp hj; exact_mod_cast this
    have hle : r - n * τ ≤ r - j * τ - τ := by nlinarith
    have hU : ‖U.U (r - j * τ - τ) (r - n * τ) x‖ ≤ ‖x‖ := by
      calc ‖U.U (r - j * τ - τ) (r - n * τ) x‖ ≤ ‖U.U (r - j * τ - τ) (r - n * τ)‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (U.norm_le _ _ hle) (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    have hd := hδ (r - j * τ) (U.U (r - j * τ - τ) (r - n * τ) x)
    simp only [defectTerm]
    exact le_trans hd (mul_le_mul_of_nonneg_left hU hδ0)
  calc ∑ j ∈ Finset.range n, defectTerm U F τ n r x j ≤ ∑ _j ∈ Finset.range n, δ * ‖x‖ :=
        Finset.sum_le_sum hb
    _ = n * δ * ‖x‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Operator-norm Chernoff estimate on `ℝ →ᵇ E`**: with local defect `δ`, the autonomous
powers `C_τ ^ n` are within `n δ` of the clock `W_{nτ}`. -/
theorem clockStep_pow_sub_howlandClock_le (U : EvolutionFamily E) (F : ChernoffFamily E)
    (τ : ℝ) (hτ : 0 ≤ τ) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ s z, ‖F.F s τ z - U.U s (s - τ) z‖ ≤ δ * ‖z‖) (n : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hnt : (n : ℝ) * τ = t) :
    ‖(clockStep F τ hτ) ^ n - howlandClock U t ht‖ ≤ n * δ := by
  subst hnt
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun r => ?_
  rw [ContinuousLinearMap.sub_apply, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    clockStep_pow_apply, howlandClock_apply]
  calc ‖orderedProduct F τ n r (f (r - n * τ)) - U.U r (r - n * τ) (f (r - n * τ))‖
      ≤ n * δ * ‖f (r - n * τ)‖ :=
        orderedProduct_sub_evolution_le_uniform U F τ hτ δ hδ0 hδ n r _
    _ ≤ n * δ * ‖f‖ := mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)

/-- **Chernoff–Howland convergence theorem**: if the local defect is `o(τ)`, then the
autonomous Chernoff powers `C_{t/n} ^ n` converge to the Howland clock `W_t` in operator norm
on `ℝ →ᵇ E`. -/
theorem clockStep_pow_tendsto_howlandClock (U : EvolutionFamily E) (F : ChernoffFamily E)
    (δ : ℝ → ℝ) (hδ0 : ∀ τ, 0 ≤ δ τ)
    (hδ : ∀ τ, 0 ≤ τ → ∀ s z, ‖F.F s τ z - U.U s (s - τ) z‖ ≤ δ τ * ‖z‖)
    (ho : Tendsto (fun τ => δ τ / τ) (𝓝[>] 0) (𝓝 0)) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n : ℕ => ‖(clockStep F (t / n) (div_nonneg ht.le (Nat.cast_nonneg n))) ^ n
      - howlandClock U t ht.le‖) atTop (𝓝 0) := by
  have hτ : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos ht this
  have hlim : Tendsto (fun n : ℕ => t * (δ (t / n) / (t / n))) atTop (𝓝 0) := by
    simpa using (ho.comp hτ).const_mul t
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hb := clockStep_pow_sub_howlandClock_le U F (t / n) (div_nonneg ht.le (Nat.cast_nonneg n))
    (δ (t / n)) (hδ0 _) (hδ _ (div_nonneg ht.le (Nat.cast_nonneg n))) n t ht.le (by field_simp)
  refine le_trans hb (le_of_eq ?_)
  field_simp

/-- Pointwise version for the ordered product: `orderedChernoffProduct F r t n x → U r (r - t) x`. -/
theorem orderedChernoffProduct_tendsto (U : EvolutionFamily E) (F : ChernoffFamily E)
    (δ : ℝ → ℝ) (hδ0 : ∀ τ, 0 ≤ δ τ)
    (hδ : ∀ τ, 0 ≤ τ → ∀ s z, ‖F.F s τ z - U.U s (s - τ) z‖ ≤ δ τ * ‖z‖)
    (ho : Tendsto (fun τ => δ τ / τ) (𝓝[>] 0) (𝓝 0)) (t : ℝ) (ht : 0 < t) (r : ℝ) (x : E) :
    Tendsto (fun n : ℕ => orderedChernoffProduct F r t n x) atTop (𝓝 (U.U r (r - t) x)) := by
  have hτ : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos ht this
  have hlim : Tendsto (fun n : ℕ => t * (δ (t / n) / (t / n)) * ‖x‖) atTop (𝓝 0) := by
    simpa using ((ho.comp hτ).const_mul t).mul_const ‖x‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hb := orderedProduct_sub_evolution_le_uniform U F (t / n)
    (div_nonneg ht.le (Nat.cast_nonneg n)) (δ (t / n)) (hδ0 _)
    (hδ _ (div_nonneg ht.le (Nat.cast_nonneg n))) n r x
  have h : (n : ℝ) * (t / n) = t := by field_simp
  rw [h] at hb
  refine le_trans hb (le_of_eq ?_)
  field_simp

/-! ### Consistency: the exact family -/

/-- The exact Chernoff family `F r τ := U r (r - τ)` of an evolution family. -/
def EvolutionFamily.toChernoff (U : EvolutionFamily E) : ChernoffFamily E where
  F r τ := U.U r (r - τ)
  norm_le r τ hτ := U.norm_le r (r - τ) (by linarith)
  strong τ hτ x := U.strong τ hτ x

/-- For the exact family the clock step is the Howland clock itself. -/
theorem clockStep_toChernoff (U : EvolutionFamily E) (τ : ℝ) (hτ : 0 ≤ τ) :
    clockStep U.toChernoff τ hτ = howlandClock U τ hτ := by
  refine ContinuousLinearMap.ext fun f => BoundedContinuousFunction.ext fun r => ?_
  rfl

/-- For the exact family the ordered product reproduces the evolution exactly. -/
theorem orderedProduct_toChernoff (U : EvolutionFamily E) (τ : ℝ) (hτ : 0 ≤ τ) (n : ℕ)
    (r : ℝ) : orderedProduct U.toChernoff τ n r = U.U r (r - n * τ) := by
  induction n generalizing r with
  | zero => simp [orderedProduct, U.diag]
  | succ n ih =>
      change U.U r (r - τ) * orderedProduct U.toChernoff τ n (r - τ) = _
      rw [ih]
      have h : r - τ - (n : ℝ) * τ = r - ((n + 1 : ℕ) : ℝ) * τ := by push_cast; ring
      have hnτ : 0 ≤ (n : ℝ) * τ := by positivity
      rw [h, U.comp r (r - τ) _ (by push_cast; linarith) (by linarith)]


end Howland

/-! ## Part III. Two-space (`Y ↪ E`) theorems for unbounded generators -/

namespace TwoSpace

open Smolyanov (geoResolvent geoResolvent_tangency norm_geoResolvent_le pgf_summable)

section SecondMoment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vector form of the second-moment estimate: for a contraction `B` and any vector `y`,
`‖Bᵏy − y − k(B − 1)y‖ ≤ (k(k−1)/2) ‖(B − 1)²y‖`. Only the second difference of `y` enters, so
the estimate is meaningful when `B − 1` is not small in operator norm. -/
theorem pow_apply_sub_le (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (y : E) (k : ℕ) :
    ‖(B ^ k) y - y - (k : ℝ) • ((B - 1) y)‖
      ≤ ((k : ℝ) * (k - 1) / 2) * ‖(B - 1) ((B - 1) y)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    set X := ‖(B - 1) ((B - 1) y)‖
    set v := (B ^ k) y - y - (k : ℝ) • ((B - 1) y)
    have hid : (B ^ (k + 1)) y - y - ((k + 1 : ℕ) : ℝ) • ((B - 1) y)
        = B v + (k : ℝ) • ((B - 1) ((B - 1) y)) := by
      simp only [v, pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply, map_sub, map_smul]
      push_cast
      module
    rw [hid]
    have h1 : ‖B v‖ ≤ (k : ℝ) * (k - 1) / 2 * X :=
      (B.le_opNorm v).trans (by nlinarith [norm_nonneg v, norm_nonneg B])
    have h2 : ‖(k : ℝ) • ((B - 1) ((B - 1) y))‖ = k * X := by
      rw [norm_smul, Real.norm_natCast]
    refine (norm_add_le _ _).trans ?_
    rw [Nat.cast_succ]
    nlinarith [h1, h2]

lemma natCast_mul_sub_one_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * (k - 1) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

variable [CompleteSpace E]

/-- **Two-space PGF tangency.** For a probability sequence `p` with mean `α` and second factorial
moment `m₂ = ∑ k(k−1)p_k`, and a contraction `B`,
`‖R_p(B)y − y − α(B − 1)y‖ ≤ (m₂/2)‖(B − 1)²y‖` for every vector `y`. -/
theorem pgf_two_space_tangency (p : ℕ → ℝ) (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1)
    (hp0 : ∀ k, 0 ≤ p k) (hps : HasSum p 1) {α m₂ : ℝ}
    (hα : HasSum (fun k : ℕ => (k : ℝ) * p k) α)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) m₂) (y : E) :
    ‖(∑' k, p k • B ^ k) y - y - α • ((B - 1) y)‖ ≤ m₂ / 2 * ‖(B - 1) ((B - 1) y)‖ := by
  have hS : HasSum (fun k => p k • (B ^ k) y) ((∑' k, p k • B ^ k) y) := by
    have := ((pgf_summable p B hp0 hps.summable hB).hasSum).mapL
      (ContinuousLinearMap.apply ℝ E y)
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] using this
  have h1 : HasSum (fun k => p k • y) y := by
    have := hps.smul_const y; rwa [one_smul] at this
  have h2 : HasSum (fun k : ℕ => ((k : ℝ) * p k) • ((B - 1) y)) (α • ((B - 1) y)) :=
    hα.smul_const _
  have hT := (hS.sub h1).sub h2
  have hg := (hm.div_const 2).mul_right ‖(B - 1) ((B - 1) y)‖
  refine (hT.norm_le_of_bounded hg fun k => ?_).trans_eq (by ring)
  have e : p k • (B ^ k) y - p k • y - ((k : ℝ) * p k) • ((B - 1) y)
      = p k • ((B ^ k) y - y - (k : ℝ) • ((B - 1) y)) := by
    rw [smul_sub, smul_sub, smul_smul, mul_comm (p k)]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp0 k)]
  refine (mul_le_mul_of_nonneg_left (pow_apply_sub_le B hB y k) (hp0 k)).trans (le_of_eq ?_)
  ring

/-- **Two-space geometric-resolvent tangency.** For `α > 0` and a contraction `B`,
`R_α(B) − 1 − α(B − 1) = α² R_α(B)(B − 1)²`; hence
`‖R_α(B)y − y − α(B − 1)y‖ ≤ α² ‖(B − 1)²y‖` for every vector `y`. -/
theorem geoResolvent_sub_eq (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α) :
    geoResolvent B α - 1 - α • (B - 1)
      = (α * α) • (geoResolvent B α * ((B - 1) * (B - 1))) := by
  have ht := geoResolvent_tangency B hB α hα
  have h1 : geoResolvent B α - 1 - α • (B - 1) = α • ((geoResolvent B α - 1) * (B - 1)) := by
    rw [sub_mul, one_mul, smul_sub α (geoResolvent B α * (B - 1)), ← ht]
  rw [h1, ht, smul_mul_assoc, smul_smul, mul_assoc]

theorem geoResolvent_two_space_tangency (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ) (hα : 0 < α)
    (y : E) :
    ‖geoResolvent B α y - y - α • ((B - 1) y)‖ ≤ α ^ 2 * ‖(B - 1) ((B - 1) y)‖ := by
  have hk := congrArg (fun T : E →L[ℝ] E => T y) (geoResolvent_sub_eq B hB α hα)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply] at hk
  rw [hk, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hG := norm_geoResolvent_le B hB α hα
  have := (geoResolvent B α).le_opNorm ((B - 1) ((B - 1) y))
  have hX := norm_nonneg ((B - 1) ((B - 1) y))
  have hαα : 0 ≤ α * α := by positivity
  calc α * α * ‖geoResolvent B α ((B - 1) ((B - 1) y))‖
      ≤ α * α * (1 * ‖(B - 1) ((B - 1) y)‖) := by
        gcongr; exact this.trans (mul_le_mul_of_nonneg_right hG hX)
    _ = α ^ 2 * ‖(B - 1) ((B - 1) y)‖ := by ring

/-- **Two-space Chernoff tangency of the PGF composition.** Let `x` be a vector with
`‖Bx − x − τ Lx‖ ≤ C₁τ²ν` and `‖(B − 1)²x‖ ≤ C₂τ²ν` (for instance `x = ι y` with `y` in a
smoothness space `Y ↪ E` and `ν = ‖y‖_Y`). Then
`‖R_p(B)x − x − ατ Lx‖ ≤ (αC₁ + (m₂/2)C₂)τ²ν`. -/
theorem pgf_two_space_chernoff_tangency (p : ℕ → ℝ) (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1)
    (hp0 : ∀ k, 0 ≤ p k) (hps : HasSum p 1) {α m₂ : ℝ}
    (hα : HasSum (fun k : ℕ => (k : ℝ) * p k) α)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) m₂) {τ C₁ C₂ ν : ℝ} (x Lx : E)
    (h1 : ‖B x - x - τ • Lx‖ ≤ C₁ * τ ^ 2 * ν)
    (h2 : ‖(B - 1) ((B - 1) x)‖ ≤ C₂ * τ ^ 2 * ν) :
    ‖(∑' k, p k • B ^ k) x - x - (α * τ) • Lx‖ ≤ (α * C₁ + m₂ / 2 * C₂) * τ ^ 2 * ν := by
  have hm0 : 0 ≤ m₂ := hm.nonneg fun k => mul_nonneg (natCast_mul_sub_one_nonneg k) (hp0 k)
  have hα0 : 0 ≤ α := hα.nonneg fun k => mul_nonneg (Nat.cast_nonneg _) (hp0 k)
  have hP := pgf_two_space_tangency p B hB hp0 hps hα hm x
  have hd : (∑' k, p k • B ^ k) x - x - (α * τ) • Lx
      = ((∑' k, p k • B ^ k) x - x - α • ((B - 1) x)) + α • (B x - x - τ • Lx) := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, mul_smul]; module
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]
  have h1' := mul_le_mul_of_nonneg_left h1 hα0
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ m₂ / 2)
  nlinarith [h1', h2', hP]

/-- **Two-space Chernoff tangency of the geometric resolvent.** Under the same hypotheses,
`‖R_α(B)x − x − ατ Lx‖ ≤ (αC₁ + α²C₂)τ²ν` for every `α > 0`. -/
theorem geoResolvent_two_space_chernoff_tangency (B : E →L[ℝ] E) (hB : ‖B‖ ≤ 1) (α : ℝ)
    (hα : 0 < α) {τ C₁ C₂ ν : ℝ} (x Lx : E)
    (h1 : ‖B x - x - τ • Lx‖ ≤ C₁ * τ ^ 2 * ν)
    (h2 : ‖(B - 1) ((B - 1) x)‖ ≤ C₂ * τ ^ 2 * ν) :
    ‖geoResolvent B α x - x - (α * τ) • Lx‖ ≤ (α * C₁ + α ^ 2 * C₂) * τ ^ 2 * ν := by
  have hP := geoResolvent_two_space_tangency B hB α hα x
  have hd : geoResolvent B α x - x - (α * τ) • Lx
      = (geoResolvent B α x - x - α • ((B - 1) x)) + α • (B x - x - τ • Lx) := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, mul_smul]; module
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
  have h1' := mul_le_mul_of_nonneg_left h1 hα.le
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ α ^ 2)
  nlinarith [h1', h2', hP]

/-- **Two-space form with an embedding `ι : Y →L[ℝ] E`.** If a family of contractions `B τ`
satisfies, for every `y ∈ Y`, the consistency bound `‖B τ (ι y) − ι y − τ L y‖ ≤ C₁τ²‖y‖` and
the second-difference bound `‖(B τ − 1)²(ι y)‖ ≤ C₂τ²‖y‖`, then for every `α > 0` the
geometric resolvent is a second-order Chernoff function on `Y`:
`‖R_α(B τ)(ι y) − ι y − ατ L y‖ ≤ (αC₁ + α²C₂)τ²‖y‖`. -/
theorem geoResolvent_two_space_embedding {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →L[ℝ] E) (L : Y → E) (B : ℝ → E →L[ℝ] E) (hB : ∀ τ, 0 ≤ τ → ‖B τ‖ ≤ 1)
    {C₁ C₂ : ℝ}
    (h1 : ∀ τ, 0 ≤ τ → ∀ y, ‖B τ (ι y) - ι y - τ • L y‖ ≤ C₁ * τ ^ 2 * ‖y‖)
    (h2 : ∀ τ, 0 ≤ τ → ∀ y, ‖(B τ - 1) ((B τ - 1) (ι y))‖ ≤ C₂ * τ ^ 2 * ‖y‖)
    (α : ℝ) (hα : 0 < α) (τ : ℝ) (hτ : 0 ≤ τ) (y : Y) :
    ‖geoResolvent (B τ) α (ι y) - ι y - (α * τ) • L y‖ ≤ (α * C₁ + α ^ 2 * C₂) * τ ^ 2 * ‖y‖ :=
  geoResolvent_two_space_chernoff_tangency (B τ) (hB τ hτ) α hα (ι y) (L y) (h1 τ hτ y)
    (h2 τ hτ y)

/-- The PGF analogue of `geoResolvent_two_space_embedding`. -/
theorem pgf_two_space_embedding {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ι : Y →L[ℝ] E) (L : Y → E) (B : ℝ → E →L[ℝ] E) (hB : ∀ τ, 0 ≤ τ → ‖B τ‖ ≤ 1)
    {C₁ C₂ : ℝ}
    (h1 : ∀ τ, 0 ≤ τ → ∀ y, ‖B τ (ι y) - ι y - τ • L y‖ ≤ C₁ * τ ^ 2 * ‖y‖)
    (h2 : ∀ τ, 0 ≤ τ → ∀ y, ‖(B τ - 1) ((B τ - 1) (ι y))‖ ≤ C₂ * τ ^ 2 * ‖y‖)
    (p : ℕ → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hps : HasSum p 1) {α m₂ : ℝ}
    (hα : HasSum (fun k : ℕ => (k : ℝ) * p k) α)
    (hm : HasSum (fun k : ℕ => (k : ℝ) * (k - 1) * p k) m₂) (τ : ℝ) (hτ : 0 ≤ τ) (y : Y) :
    ‖(∑' k, p k • B τ ^ k) (ι y) - ι y - (α * τ) • L y‖
      ≤ (α * C₁ + m₂ / 2 * C₂) * τ ^ 2 * ‖y‖ :=
  pgf_two_space_chernoff_tangency p (B τ) (hB τ hτ) hp0 hps hα hm (ι y) (L y) (h1 τ hτ y)
    (h2 τ hτ y)

end SecondMoment

/-! ### The symmetric diffusion shift on `C_b⁴(ℝ) ↪ C_b(ℝ)` -/

section HeatInstance

open ChernoffProductNotes.UniformShifts

/-- Fourth-difference estimate: `|¼(f(x+2s) − 4f(x+s) + 6f(x) − 4f(x−s) + f(x−2s))| ≤ (5/12)Ms⁴`
whenever `|f⁗| ≤ M`. -/
theorem fourth_difference_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M : ℝ}
    (hM : ∀ x, |iteratedDeriv 4 f x| ≤ M) (x s : ℝ) :
    |1 / 4 * (f (x + 2 * s) - 4 * f (x + s) + 6 * f x - 4 * f (x + -s) + f (x + -(2 * s)))|
      ≤ 5 / 12 * M * s ^ 4 := by
  have T := fun h => taylor_remainder_le (n := 3) hf hM x h
  have hR1 := T (2 * s)
  have hR2 := T s
  have hR3 := T (-s)
  have hR4 := T (-(2 * s))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, mul_one, zero_add,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul] at hR1 hR2 hR3 hR4
  have p1 : |2 * s| ^ 4 = 16 * s ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]; ring
  have p2 : |s| ^ 4 = s ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have p3 : |-s| ^ 4 = s ^ 4 := by rw [abs_neg, p2]
  have p4 : |-(2 * s)| ^ 4 = 16 * s ^ 4 := by rw [abs_neg, p1]
  rw [p1] at hR1; rw [p2] at hR2; rw [p3] at hR3; rw [p4] at hR4
  rw [abs_le] at hR1 hR2 hR3 hR4 ⊢
  obtain ⟨a1, b1⟩ := hR1
  obtain ⟨a2, b2⟩ := hR2
  obtain ⟨a3, b3⟩ := hR3
  obtain ⟨a4, b4⟩ := hR4
  constructor <;> nlinarith

/-- The second difference of the symmetric diffusion shift `B = remizovHeatShift a τ`:
`(B − 1)²f(x) = ¼(f(x+2σ) − 4f(x+σ) + 6f(x) − 4f(x−σ) + f(x−2σ))`, `σ = a√(2τ)`. -/
theorem heatShift_sub_one_sq_apply (a τ : ℝ) (f : ℝ →ᵇ ℝ) (x : ℝ) :
    ((remizovHeatShift a τ - 1) ((remizovHeatShift a τ - 1) f)) x
      = 1 / 4 * (f (x + 2 * (a * Real.sqrt (2 * τ))) - 4 * f (x + a * Real.sqrt (2 * τ))
          + 6 * f x - 4 * f (x + -(a * Real.sqrt (2 * τ)))
          + f (x + -(2 * (a * Real.sqrt (2 * τ))))) := by
  set σ := a * Real.sqrt (2 * τ)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    BoundedContinuousFunction.coe_sub, Pi.sub_apply, remizovHeatShift_apply]
  rw [show x + σ + σ = x + 2 * σ by ring, show x + σ - σ = x by ring,
    show x - σ + σ = x by ring, show x - σ - σ = x + -(2 * σ) by ring,
    show x - σ = x + -σ by ring]
  ring

/-- **The second-difference hypothesis holds on `C_b⁴(ℝ)`** for the symmetric diffusion shift:
`‖(B − 1)²f‖_∞ ≤ (5/3) a⁴ M τ²` when `|f⁗| ≤ M`, although `B − 1` is not small on `C_b(ℝ)`. -/
theorem heatShift_second_difference_le (a τ : ℝ) (hτ : 0 ≤ τ) (f : ℝ →ᵇ ℝ)
    (hf : ContDiff ℝ 4 (f : ℝ → ℝ)) {M : ℝ} (hM : ∀ x, |iteratedDeriv 4 f x| ≤ M) :
    ‖(remizovHeatShift a τ - 1) ((remizovHeatShift a τ - 1) f)‖ ≤ 5 / 3 * a ^ 4 * M * τ ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  rw [Real.norm_eq_abs, heatShift_sub_one_sq_apply]
  refine (fourth_difference_le hf hM x _).trans (le_of_eq ?_)
  have hs : Real.sqrt (2 * τ) ^ 2 = 2 * τ := Real.sq_sqrt (by linarith)
  rw [mul_pow, show Real.sqrt (2 * τ) ^ 4 = (Real.sqrt (2 * τ) ^ 2) ^ 2 by ring, hs]
  ring

/-- The consistency hypothesis for the symmetric diffusion shift on `C_b⁴(ℝ)`. -/
theorem heatShift_consistency (a τ : ℝ) (hτ : 0 ≤ τ) (f g : ℝ →ᵇ ℝ)
    (hf : ContDiff ℝ 4 (f : ℝ → ℝ)) {M : ℝ} (hM : ∀ x, |iteratedDeriv 4 f x| ≤ M)
    (hg : ∀ x, g x = a ^ 2 * iteratedDeriv 2 f x) :
    ‖remizovHeatShift a τ f - f - τ • g‖ ≤ a ^ 4 / 6 * M * τ ^ 2 := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
  have h := remizovHeatShift_taylor_defect a τ hτ f hf hM x
  have e : (remizovHeatShift a τ f - f - τ • g) x
      = remizovHeatShift a τ f x - f x - a ^ 2 * τ * iteratedDeriv 2 f x := by
    simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg]
    ring
  rw [Real.norm_eq_abs, e]
  refine h.trans (le_of_eq ?_)
  ring

/-- **Second-order geometric-resolvent Chernoff function for the heat equation on
`C_b⁴(ℝ) ↪ C_b(ℝ)`.** For `B = remizovHeatShift a τ`, `α > 0` and `f` with `|f⁗| ≤ M`,
`‖R_α(B)f − f − ατ a² f''‖_∞ ≤ (α/6 + (5/3)α²) a⁴ M τ²`. -/
theorem heatShift_geoResolvent_tangency (a τ : ℝ) (hτ : 0 ≤ τ) (α : ℝ) (hα : 0 < α)
    (f g : ℝ →ᵇ ℝ) (hf : ContDiff ℝ 4 (f : ℝ → ℝ)) {M : ℝ}
    (hM : ∀ x, |iteratedDeriv 4 f x| ≤ M) (hg : ∀ x, g x = a ^ 2 * iteratedDeriv 2 f x) :
    ‖geoResolvent (remizovHeatShift a τ) α f - f - (α * τ) • g‖
      ≤ (α / 6 + 5 / 3 * α ^ 2) * a ^ 4 * M * τ ^ 2 := by
  have h := geoResolvent_two_space_chernoff_tangency (remizovHeatShift a τ)
    (norm_remizovHeatShift_le_one a τ) α hα (ν := 1) (C₁ := a ^ 4 / 6 * M)
    (C₂ := 5 / 3 * a ^ 4 * M) f g
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using heatShift_consistency a τ hτ f g hf hM hg)
    (by simpa [mul_comm, mul_left_comm, mul_assoc] using
      heatShift_second_difference_le a τ hτ f hf hM)
  refine h.trans (le_of_eq ?_)
  ring

end HeatInstance

/-! ### Non-autonomous ordered Chernoff products with a smoothness space -/

section Howland

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The time-ordered Chernoff product `F(nτ, τ) ⋯ F(2τ, τ) F(τ, τ)`. -/
noncomputable def orderedProd (F : ℝ → ℝ → E →L[ℝ] E) (τ : ℝ) : ℕ → E →L[ℝ] E
  | 0 => 1
  | k + 1 => F ((k + 1 : ℕ) * τ) τ * orderedProd F τ k

/-- **Two-space non-autonomous Chernoff theorem.** Let `U t s` be a propagator on `E`
(`U(t,r) = U(t,s)U(s,r)` along the grid, `U(0,0) = 1`) which restricts to a propagator `UY` on a
smoothness space `ι : Y →L[ℝ] E` with `‖UY(kτ, 0)‖ ≤ M_Y`. If the one-step Chernoff operators are
quasi-contractive, `‖F(s, τ)‖ ≤ e^{ωτ}`, and locally consistent on `Y`,
`‖F(s, τ)(ι y) − U(s, s − τ)(ι y)‖ ≤ Cτ²‖y‖`, then
`‖F(nτ, τ) ⋯ F(τ, τ)(ι y) − U(nτ, 0)(ι y)‖ ≤ n e^{ωnτ} C τ² M_Y ‖y‖`. -/
theorem two_space_ordered_product_error (F U : ℝ → ℝ → E →L[ℝ] E)
    (UY : ℝ → ℝ → Y →L[ℝ] Y) (ι : Y →L[ℝ] E) {τ ω C MY : ℝ} (hτ : 0 ≤ τ) (hω : 0 ≤ ω)
    (hC : 0 ≤ C) (hF : ∀ s, ‖F s τ‖ ≤ Real.exp (ω * τ))
    (hcomp : ∀ k : ℕ, U ((k + 1 : ℕ) * τ) 0 = U ((k + 1 : ℕ) * τ) (k * τ) * U (k * τ) 0)
    (hU0 : U 0 0 = 1) (hint : ∀ t s y, U t s (ι y) = ι (UY t s y))
    (hY : ∀ k : ℕ, ‖UY (k * τ) 0‖ ≤ MY)
    (hcons : ∀ (s : ℝ) (y : Y), ‖F s τ (ι y) - U s (s - τ) (ι y)‖ ≤ C * τ ^ 2 * ‖y‖)
    (y : Y) (n : ℕ) :
    ‖orderedProd F τ n (ι y) - U (n * τ) 0 (ι y)‖
      ≤ n * Real.exp (ω * (n * τ)) * (C * τ ^ 2 * MY * ‖y‖) := by
  have hMY : 0 ≤ MY := le_trans (norm_nonneg _) (hY 0)
  set X := C * τ ^ 2 * MY * ‖y‖ with hX
  have hX0 : 0 ≤ X := by positivity
  induction n with
  | zero => simp [orderedProd, hU0]
  | succ k ih =>
    set z := UY (k * τ) 0 y
    have hz : U (k * τ) 0 (ι y) = ι z := hint _ _ _
    have hzn : ‖z‖ ≤ MY * ‖y‖ :=
      ((UY _ _).le_opNorm y).trans (mul_le_mul_of_nonneg_right (hY k) (norm_nonneg _))
    have hs : ((k + 1 : ℕ) : ℝ) * τ - τ = k * τ := by push_cast; ring
    have hsplit : orderedProd F τ (k + 1) (ι y) - U ((k + 1 : ℕ) * τ) 0 (ι y)
        = F ((k + 1 : ℕ) * τ) τ (orderedProd F τ k (ι y) - U (k * τ) 0 (ι y))
          + (F ((k + 1 : ℕ) * τ) τ (ι z)
            - U ((k + 1 : ℕ) * τ) (((k + 1 : ℕ) : ℝ) * τ - τ) (ι z)) := by
      rw [hs, hcomp k]
      simp only [orderedProd, ContinuousLinearMap.mul_apply, map_sub, hz]
      abel
    rw [hsplit]
    have hA : ‖F ((k + 1 : ℕ) * τ) τ (orderedProd F τ k (ι y) - U (k * τ) 0 (ι y))‖
        ≤ Real.exp (ω * τ) * (k * Real.exp (ω * (k * τ)) * X) :=
      ((F _ τ).le_opNorm _).trans (mul_le_mul (hF _) ih (norm_nonneg _) (Real.exp_pos _).le)
    have hB : ‖F ((k + 1 : ℕ) * τ) τ (ι z)
        - U ((k + 1 : ℕ) * τ) (((k + 1 : ℕ) : ℝ) * τ - τ) (ι z)‖ ≤ X := by
      refine (hcons _ z).trans ?_
      rw [hX]
      have : 0 ≤ C * τ ^ 2 := by positivity
      calc C * τ ^ 2 * ‖z‖ ≤ C * τ ^ 2 * (MY * ‖y‖) := mul_le_mul_of_nonneg_left hzn this
        _ = C * τ ^ 2 * MY * ‖y‖ := by ring
    have hmul : Real.exp (ω * τ) * Real.exp (ω * (k * τ))
        = Real.exp (ω * (((k + 1 : ℕ) : ℝ) * τ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hE1 : 1 ≤ Real.exp (ω * (((k + 1 : ℕ) : ℝ) * τ)) := Real.one_le_exp (by positivity)
    have hA' : Real.exp (ω * τ) * (k * Real.exp (ω * (k * τ)) * X)
        = k * Real.exp (ω * (((k + 1 : ℕ) : ℝ) * τ)) * X := by rw [← hmul]; ring
    refine (norm_add_le _ _).trans ?_
    have hEX := mul_le_mul_of_nonneg_right hE1 hX0
    rw [hA'] at hA
    have : ((k + 1 : ℕ) : ℝ) * Real.exp (ω * (((k + 1 : ℕ) : ℝ) * τ)) * X
        = k * Real.exp (ω * (((k + 1 : ℕ) : ℝ) * τ)) * X
          + Real.exp (ω * (((k + 1 : ℕ) : ℝ) * τ)) * X := by push_cast; ring
    rw [this]
    linarith

/-- **Rate `O(1/n)`.** With `τ = T/n`,
`‖F(T, T/n) ⋯ F(T/n, T/n)(ι y) − U(T, 0)(ι y)‖ ≤ e^{ωT} C M_Y T² ‖y‖ / n`. -/
theorem two_space_ordered_product_rate (F U : ℝ → ℝ → E →L[ℝ] E)
    (UY : ℝ → ℝ → Y →L[ℝ] Y) (ι : Y →L[ℝ] E) {T ω C MY : ℝ} (hT : 0 ≤ T) (hω : 0 ≤ ω)
    (hC : 0 ≤ C) (n : ℕ) (hn : 1 ≤ n)
    (hF : ∀ s, ‖F s (T / n)‖ ≤ Real.exp (ω * (T / n)))
    (hcomp : ∀ k : ℕ, U ((k + 1 : ℕ) * (T / n)) 0
      = U ((k + 1 : ℕ) * (T / n)) (k * (T / n)) * U (k * (T / n)) 0)
    (hU0 : U 0 0 = 1) (hint : ∀ t s y, U t s (ι y) = ι (UY t s y))
    (hY : ∀ k : ℕ, ‖UY (k * (T / n)) 0‖ ≤ MY)
    (hcons : ∀ (s : ℝ) (y : Y),
      ‖F s (T / n) (ι y) - U s (s - T / n) (ι y)‖ ≤ C * (T / n) ^ 2 * ‖y‖)
    (y : Y) :
    ‖orderedProd F (T / n) n (ι y) - U T 0 (ι y)‖
      ≤ Real.exp (ω * T) * C * MY * T ^ 2 * ‖y‖ / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := two_space_ordered_product_error F U UY ι (by positivity) hω hC hF hcomp hU0 hint hY
    hcons y n
  have hnT : (n : ℝ) * (T / n) = T := by field_simp
  rw [hnT] at h
  refine h.trans (le_of_eq ?_)
  field_simp

end Howland

end TwoSpace

end ChernoffProductNotes.SmolyanovHowland
