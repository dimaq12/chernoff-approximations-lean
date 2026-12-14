import Mathlib

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

/-!
# Anisotropic Ricci correction for spherical 5-design cubatures

Let `(M, g)` be a Riemannian manifold of dimension `d`, and work in a `g`-orthonormal frame at a
point, so that `g_{ij} = δ_{ij}`. A *spherical 5-design* (with weights) is a finite family of unit
vectors `v_q ∈ ℝ^d` with weights `w_q` whose moments of order `≤ 5` agree with those of the
normalised surface measure on `S^{d-1}`; in particular
`∑ w_q v_{q,i} v_{q,j} = δ_{ij} / d` and
`∑ w_q v_{q,i} v_{q,j} v_{q,k} v_{q,l} = (δ_{ij}δ_{kl} + δ_{ik}δ_{jl} + δ_{il}δ_{jk}) / (d(d+2))`.

For a geodesic random-walk (Chernoff-type) approximation of the heat semigroup `e^{tΔ_g}`, the
second-order Taylor expansion of the exponential map produces a Ricci term. It is compensated by
the anisotropic step correction
`α_q = (1/6)(R − (d+2) ∑_{k,l} Ric_{kl} v_{q,k} v_{q,l})`, where `R = ∑ Ric_{aa}` is the scalar
curvature.

## Main results

* `ricci_drift`: for every symmetric `Ric` and every 5-design,
  `∑_q w_q α_q v_{q,i} v_{q,j} = − Ric_{ij} / (3d)`. This is a purely algebraic tensor identity,
  valid for every `d ≥ 2`.
* `ricci_drift_trace`, `biharmonic_normalization`: the traced identity and `∑ w_q ‖v_q‖⁴ = 1`.
* An explicit geometric instance on the Riemannian product `S² × S¹` (`d = 3`), whose Ricci
  tensor in an orthonormal frame is `diag(1, 1, 0)` and is not a multiple of the metric
  (`ricS2S1_not_einstein`). The node set is the weighted 14-point design formed by the six
  vertices `±e_i` of the octahedron (weight `1/15` each) and the eight vertices `(±1, ±1, ±1)/√3`
  of the cube (weight `3/40` each). All moments of order `0, …, 4` are verified exactly, and the
  Ricci drift `−Ric_{ij}/9` is reproduced (`s2s1_ricci_drift`). The Ricci-corrected weights
  `w_q (1 + τ α_q)` remain non-negative for `0 ≤ τ ≤ 2` (`s2s1_corrected_weights_nonneg`).

## Remark: anisotropy requires `d ≥ 3`

In dimension `d = 2` every Riemannian metric satisfies `Ric = K g`, where `K` is the Gaussian
curvature, because the Riemann tensor has a single independent component. Hence every surface is
Einstein (pointwise), and in an orthonormal frame `Ric = (R/2) I₂`. An anisotropic
(non-Einstein) Ricci tensor can therefore only occur for `d ≥ 3`; the product `S² × S¹` is the
simplest compact example. Note also that the six points `±e_i` alone form only a spherical
3-design in `ℝ³` (their fourth moment is `∑ w v₁⁴ = 1/3 ≠ 1/5`), so they do not reproduce the
Ricci drift; the cube vertices are needed.

## References

* P. Delsarte, J. M. Goethals, J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), 363–388.
* A. H. Stroud, *Approximate Calculation of Multiple Integrals*, Prentice-Hall, 1971.
* I. Chavel, *Eigenvalues in Riemannian Geometry*, Academic Press, 1984.
* O. G. Smolyanov, H. v. Weizsäcker, O. Wittich, *Chernoff's theorem and discrete time
  approximations of Brownian motion on manifolds*, Potential Anal. 26 (2007), 1–29.
* Ya. A. Butko, *Chernoff approximation of subordinate semigroups*, Stoch. Dyn. 18 (2018).
-/

namespace ChernoffProductNotes.RicciCubature

open Finset

/-! ## General dimension -/

/-- Kronecker delta on `Fin d`. -/
def kron {d : ℕ} (i j : Fin d) : ℝ := if i = j then 1 else 0

/-- Anisotropic step correction `α_q = (1/6)(R − (d+2) ∑_{k,l} Ric_{kl} v_{q,k} v_{q,l})`. -/
noncomputable def ricciAlpha {d Q : ℕ} (Ric : Fin d → Fin d → ℝ) (v : Fin Q → Fin d → ℝ)
    (q : Fin Q) : ℝ :=
  (1 / 6) * ((∑ a, Ric a a) - ((d : ℝ) + 2) * ∑ k, ∑ l, Ric k l * v q k * v q l)

theorem kron_collapse_right {d : ℕ} (b : Fin d) (f : Fin d → ℝ) :
    ∑ l, f l * kron b l = f b := by
  simp only [kron, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ b f]; simp

theorem kron_collapse_left {d : ℕ} (b : Fin d) (f : Fin d → ℝ) :
    ∑ k, kron b k * f k = f b := by
  simp only [kron, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ b f]; simp

/-- **Anisotropic Ricci-drift identity.** For every symmetric tensor `Ric` and every weighted
spherical 5-design (second and fourth moments as on `S^{d-1}`),
`∑_q w_q α_q v_{q,i} v_{q,j} = − Ric_{ij} / (3d)`. -/
theorem ricci_drift {d : ℕ} (hd : 2 ≤ d) {Q : ℕ}
    (w : Fin Q → ℝ) (v : Fin Q → Fin d → ℝ) (Ric : Fin d → Fin d → ℝ)
    (hsymm : ∀ i j, Ric i j = Ric j i)
    (M2 : ∀ i j, ∑ q, w q * v q i * v q j = kron i j / (d : ℝ))
    (M4 : ∀ i j k l, ∑ q, w q * v q i * v q j * v q k * v q l
        = (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) / ((d : ℝ) * ((d : ℝ) + 2)))
    (i j : Fin d) :
    ∑ q, w q * ricciAlpha Ric v q * v q i * v q j = - Ric i j / (3 * (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  set S := ∑ a, Ric a a with hSdef
  have step1 : ∑ q, w q * ricciAlpha Ric v q * v q i * v q j
      = (1 / 6) * S * (∑ q, w q * v q i * v q j)
        - (1 / 6) * ((d : ℝ) + 2)
          * (∑ q, w q * (∑ k, ∑ l, Ric k l * v q k * v q l) * v q i * v q j) := by
    unfold ricciAlpha
    rw [Finset.mul_sum univ (fun q => w q * v q i * v q j) ((1 / 6) * S),
      Finset.mul_sum univ (fun q => w q * (∑ k, ∑ l, Ric k l * v q k * v q l) * v q i * v q j)
        ((1 / 6) * ((d : ℝ) + 2)),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [hSdef]; ring
  have step2 : ∑ q, w q * (∑ k, ∑ l, Ric k l * v q k * v q l) * v q i * v q j
      = ∑ k, ∑ l, Ric k l * (∑ q, w q * v q i * v q j * v q k * v q l) := by
    have lhs_eq : ∀ q, w q * (∑ k, ∑ l, Ric k l * v q k * v q l) * v q i * v q j
        = ∑ k, ∑ l, Ric k l * (w q * v q i * v q j * v q k * v q l) := by
      intro q
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl (fun q _ => lhs_eq q), Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
  have hnum : ∑ k, ∑ l, Ric k l * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k)
      = kron i j * S + 2 * Ric i j := by
    have split : ∀ k, ∑ l, Ric k l * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k)
        = kron i j * Ric k k + kron i k * Ric k j + kron j k * Ric k i := by
      intro k
      rw [show (∑ l, Ric k l * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k))
          = kron i j * (∑ l, Ric k l * kron k l) + kron i k * (∑ l, Ric k l * kron j l)
            + kron j k * (∑ l, Ric k l * kron i l) from by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ => by ring]
      rw [kron_collapse_right k (fun l => Ric k l), kron_collapse_right j (fun l => Ric k l),
        kron_collapse_right i (fun l => Ric k l)]
    rw [Finset.sum_congr rfl (fun k _ => split k), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← hSdef, kron_collapse_left i (fun k => Ric k j),
      kron_collapse_left j (fun k => Ric k i), hsymm j i]
    ring
  have step3 : ∑ k, ∑ l, Ric k l * (∑ q, w q * v q i * v q j * v q k * v q l)
      = (kron i j * S + 2 * Ric i j) / ((d : ℝ) * ((d : ℝ) + 2)) := by
    rw [show (∑ k, ∑ l, Ric k l * (∑ q, w q * v q i * v q j * v q k * v q l))
        = (∑ k, ∑ l, Ric k l * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k))
          / ((d : ℝ) * ((d : ℝ) + 2)) from by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [M4, mul_div_assoc]]
    rw [hnum]
  rw [step1, step2, step3, M2]
  field_simp
  ring

/-- **Traced Ricci-drift identity:** `∑_q w_q α_q ‖v_q‖² = − R / (3d)`. -/
theorem ricci_drift_trace {d : ℕ} (hd : 2 ≤ d) {Q : ℕ}
    (w : Fin Q → ℝ) (v : Fin Q → Fin d → ℝ) (Ric : Fin d → Fin d → ℝ)
    (hsymm : ∀ i j, Ric i j = Ric j i)
    (M2 : ∀ i j, ∑ q, w q * v q i * v q j = kron i j / (d : ℝ))
    (M4 : ∀ i j k l, ∑ q, w q * v q i * v q j * v q k * v q l
        = (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) / ((d : ℝ) * ((d : ℝ) + 2))) :
    ∑ q, w q * ricciAlpha Ric v q * (∑ i, (v q i) ^ 2) = - (∑ a, Ric a a) / (3 * (d : ℝ)) := by
  have key : ∑ i, (∑ q, w q * ricciAlpha Ric v q * v q i * v q i)
      = ∑ i, - Ric i i / (3 * (d : ℝ)) :=
    Finset.sum_congr rfl fun i _ => ricci_drift hd w v Ric hsymm M2 M4 i i
  rw [show (∑ q, w q * ricciAlpha Ric v q * (∑ i, (v q i) ^ 2))
      = ∑ i, (∑ q, w q * ricciAlpha Ric v q * v q i * v q i) from by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring, key]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- **Biharmonic normalisation** `∑_q w_q ‖v_q‖⁴ = 1` of a weighted spherical 5-design. -/
theorem biharmonic_normalization {d : ℕ} (hd : 2 ≤ d) {Q : ℕ}
    (w : Fin Q → ℝ) (v : Fin Q → Fin d → ℝ)
    (M4 : ∀ i j k l, ∑ q, w q * v q i * v q j * v q k * v q l
        = (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) / ((d : ℝ) * ((d : ℝ) + 2))) :
    ∑ q, w q * (∑ k, (v q k) ^ 2) ^ 2 = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have perq : ∀ q, w q * (∑ k, (v q k) ^ 2) ^ 2
      = ∑ k, ∑ l, w q * v q k * v q k * v q l * v q l := by
    intro q
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [pow_two, pow_two]; ring
  have swap : ∑ q, ∑ k, ∑ l, (w q * v q k * v q k * v q l * v q l)
      = ∑ k, ∑ l, ∑ q, (w q * v q k * v q k * v q l * v q l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hsum : ∑ k : Fin d, ∑ l : Fin d, (kron k k * kron l l + kron k l * kron k l + kron k l * kron k l)
      = (d : ℝ) * ((d : ℝ) + 2) := by
    have inner : ∀ k : Fin d, ∑ l, (kron k k * kron l l + kron k l * kron k l + kron k l * kron k l)
        = (d : ℝ) + 2 := by
      intro k
      have e : ∀ l : Fin d, kron k k * kron l l + kron k l * kron k l + kron k l * kron k l
          = 1 + 2 * kron k l := by
        intro l
        by_cases h : k = l
        · subst h; norm_num [kron]
        · simp [kron, h]
      rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum,
        show (∑ l, kron k l) = 1 from by simp [kron, Finset.sum_ite_eq]]
      ring
    rw [Finset.sum_congr rfl (fun k _ => inner k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [Finset.sum_congr rfl (fun q _ => perq q), swap,
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => M4 k k l l))]
  rw [show (1 : ℝ)
      = (∑ k : Fin d, ∑ l : Fin d, (kron k k * kron l l + kron k l * kron k l + kron k l * kron k l))
          / ((d : ℝ) * ((d : ℝ) + 2))
      from by rw [hsum]; field_simp]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]

/-! ## Explicit instance: the Riemannian product `S² × S¹` (`d = 3`)

In an orthonormal frame adapted to the product, the round unit sphere `S²` contributes Gaussian
curvature `1` and the flat circle contributes nothing, so `g = I₃`, `Ric = diag(1, 1, 0)` and
`R = 2`. -/

/-- Ricci tensor of `S² × S¹` in an adapted orthonormal frame. -/
def ricS2S1 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]

theorem ricS2S1_symm : ∀ i j, ricS2S1 i j = ricS2S1 j i := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [ricS2S1]

/-- The scalar curvature of `S² × S¹` equals `2`. -/
theorem ricS2S1_scalar : ∑ a, ricS2S1 a a = 2 := by
  simp [ricS2S1, Fin.sum_univ_three]; norm_num

/-- `S² × S¹` is not Einstein: `Ric ≠ λ g` for every `λ ∈ ℝ` (here `g = I₃`). -/
theorem ricS2S1_not_einstein : ∀ c : ℝ, ricS2S1 ≠ fun i j => c * kron i j := by
  intro c h
  have h0 := congrFun (congrFun h 0) 0
  have h2 := congrFun (congrFun h 2) 2
  simp [ricS2S1, kron] at h0 h2
  linarith

/-- Cube coordinate `1/√3`. -/
noncomputable def cc : ℝ := Real.sqrt (1 / 3)

theorem cc_sq : cc ^ 2 = 1 / 3 := by rw [cc, sq, Real.mul_self_sqrt (by norm_num)]

theorem cc_pow4 : cc ^ 4 = 1 / 9 := by
  rw [show cc ^ 4 = (cc ^ 2) ^ 2 from by ring, cc_sq]; norm_num

theorem cc_pow3 : cc ^ 3 = cc / 3 := by
  rw [show cc ^ 3 = cc ^ 2 * cc from by ring, cc_sq]; ring

/-- The 14 nodes: octahedron vertices `±e_i` followed by cube vertices `(±1, ±1, ±1)/√3`. -/
noncomputable def nodes : Fin 14 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1],
    ![cc, cc, cc], ![cc, cc, -cc], ![cc, -cc, cc], ![cc, -cc, -cc],
    ![-cc, cc, cc], ![-cc, cc, -cc], ![-cc, -cc, cc], ![-cc, -cc, -cc]]

/-- Weights: `1/15` on each octahedron vertex, `3/40` on each cube vertex. -/
noncomputable def weights : Fin 14 → ℝ :=
  ![1/15, 1/15, 1/15, 1/15, 1/15, 1/15, 3/40, 3/40, 3/40, 3/40, 3/40, 3/40, 3/40, 3/40]

theorem weights_pos : ∀ q, 0 < weights q := by
  intro q; fin_cases q <;> norm_num [weights]

/-- All nodes lie on the unit sphere. -/
theorem nodes_unit : ∀ q, ∑ i, (nodes q i) ^ 2 = 1 := by
  intro q
  fin_cases q <;> simp [nodes, Fin.sum_univ_three] <;> norm_num [cc_sq]

/-- Zeroth moment: `∑ w_q = 1`. -/
theorem moment0 : ∑ q, weights q = 1 := by
  simp [weights, Fin.sum_univ_succ]; norm_num

/-- First moment: `∑ w_q v_q = 0`. -/
theorem moment1 : ∀ i, ∑ q, weights q * nodes q i = 0 := by
  intro i
  fin_cases i <;> simp [weights, nodes, Fin.sum_univ_succ]

/-- Second (Laplace–Beltrami) moment: `∑ w_q v_{q,i} v_{q,j} = δ_{ij}/3`. -/
theorem moment2 : ∀ i j, ∑ q, weights q * nodes q i * nodes q j = kron i j / 3 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [weights, nodes, kron, Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [cc_sq] <;> norm_num

/-- Third moment: `∑ w_q v_{q,i} v_{q,j} v_{q,k} = 0`. -/
theorem moment3 : ∀ i j k, ∑ q, weights q * nodes q i * nodes q j * nodes q k = 0 := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [weights, nodes, Fin.sum_univ_succ]

/-- Fourth moment: the isotropic tensor `(δδ + δδ + δδ)/15` of the sphere `S²`. -/
theorem moment4 : ∀ i j k l, ∑ q, weights q * nodes q i * nodes q j * nodes q k * nodes q l
    = (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) / (15 : ℝ) := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [weights, nodes, kron, Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [cc_pow4] <;> norm_num

/-- **Ricci drift on `S² × S¹`.** The anisotropic correction reproduces `−Ric_{ij}/(3d)` with
`d = 3`: `∑_q w_q α_q v_{q,i} v_{q,j} = − Ric_{ij} / 9`. -/
theorem s2s1_ricci_drift (i j : Fin 3) :
    ∑ q, weights q * ricciAlpha ricS2S1 nodes q * nodes q i * nodes q j = - ricS2S1 i j / 9 := by
  have h := ricci_drift (d := 3) (by norm_num) weights nodes ricS2S1 ricS2S1_symm
    (by intro a b; rw [moment2 a b]; norm_num)
    (by intro a b c e; rw [moment4 a b c e]; norm_num) i j
  rw [h]; norm_num

/-- Non-vacuity: the drift is `−1/9` along `e₁` and `0` along the flat `S¹` direction `e₃`. -/
theorem s2s1_ricci_drift_values :
    ∑ q, weights q * ricciAlpha ricS2S1 nodes q * nodes q 0 * nodes q 0 = - (1 / 9) ∧
    ∑ q, weights q * ricciAlpha ricS2S1 nodes q * nodes q 2 * nodes q 2 = 0 := by
  rw [s2s1_ricci_drift 0 0, s2s1_ricci_drift 2 2]; norm_num [ricS2S1]

/-- Traced form on `S² × S¹`: `∑_q w_q α_q ‖v_q‖² = − R/9 = −2/9`. -/
theorem s2s1_ricci_drift_trace :
    ∑ q, weights q * ricciAlpha ricS2S1 nodes q * (∑ i, (nodes q i) ^ 2) = - (2 / 9) := by
  rw [ricci_drift_trace (d := 3) (by norm_num) weights nodes ricS2S1 ricS2S1_symm
    (by intro a b; rw [moment2 a b]; norm_num)
    (by intro a b c e; rw [moment4 a b c e]; norm_num), ricS2S1_scalar]
  norm_num

/-- The anisotropic corrections on `S² × S¹` are bounded below by `−1/2`. -/
theorem s2s1_alpha_lower : ∀ q, -(1 / 2) ≤ ricciAlpha ricS2S1 nodes q := by
  intro q
  fin_cases q <;> simp [ricciAlpha, ricS2S1, nodes, Fin.sum_univ_three] <;>
    ring_nf <;> norm_num [cc_sq]

/-- The Ricci-corrected weights `w_q (1 + τ α_q)` are non-negative for `0 ≤ τ ≤ 2`. -/
theorem s2s1_corrected_weights_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h2 : τ ≤ 2) (q : Fin 14) :
    0 ≤ weights q * (1 + τ * ricciAlpha ricS2S1 nodes q) := by
  have hα := s2s1_alpha_lower q
  have hw := weights_pos q
  refine mul_nonneg hw.le ?_
  nlinarith

end ChernoffProductNotes.RicciCubature
