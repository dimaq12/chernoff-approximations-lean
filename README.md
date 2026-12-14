# Chernoff approximations in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173366.svg)](https://doi.org/10.5281/zenodo.25173366)

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/chernoff-approximations-lean · Zenodo DOI: [10.5281/zenodo.25173366](https://doi.org/10.5281/zenodo.25173366) (all versions: [10.5281/zenodo.25173365](https://doi.org/10.5281/zenodo.25173365))

The Lean 4 library `ChernoffProductNotes` with the formalisations accompanying two papers on
Chernoff approximations of $C_0$-semigroups and a list of open problems. Topics: Remizov's
Problem 30 on Chernoff approximations on $UC_b(\mathbb R)$ (an impossibility theorem for
finite-reading schemes, the Dyson semigroup as a $C_0$-semigroup on $UC_b(\mathbb R)$ with its
semigroup law, Lipschitz smoothing and strong continuity, and the assembly layer of an
exponential rate); identification of generators and of differential operators from Chernoff
approximations (stability, Duhamel bias, exact rates, Neklyudov's inversion, numbers of test
functions); and further results on Chernoff functions, Richardson extrapolation and splitting
schemes.

## Papers

| Paper | Lean modules cited |
|---|---|
| [Chernoff approximations on $UC_b$: an impossibility theorem for finite-reading schemes and an exponential rate for a model class of coefficients](papers/chernoff_problem30_rates.pdf) | `RemizovProblem30Core`, `RemizovProblem30HeatInputs`, `RemizovProblem30SemigroupLaw`, `RemizovProblem30UCbSemigroup`, `RemizovProblem30ExpLayer`, ... |
| [Identification of differential operators from Chernoff approximations](papers/inverse_chernoff_identification.pdf) | `InverseChernoffFullTheorem`, `InverseChernoffDuhamelBias`, `InverseChernoffQuantitativeNeklyudov`, ... |
| [Two open problems in Chernoff approximation theory](papers/open_problems_chernoff_approximations.pdf) | |

Each paper has a table mapping its formalised statements to Lean declarations. The same material
is also available in two smaller repositories containing only the modules needed for one paper:
[chernoff-problem30-rates](https://github.com/dimaq12/chernoff-problem30-rates) and
[inverse-chernoff-tomography](https://github.com/dimaq12/inverse-chernoff-tomography).

## Selected results

| Result | Lean declaration |
|---|---|
| impossibility for finite-reading schemes | `RemizovProblem30HeatInputs.exists_ucb_coeff_not_rate_dense` |
| semigroup law of the Dyson semigroup | `RemizovProblem30SemigroupLaw.heatSG_add` |
| strong continuity of the Dyson semigroup on $UC_b(\mathbb R)$ | `RemizovProblem30UCbSemigroup.tendsto_heatSGUCb_zero` |
| exponential-depth assembly | `RemizovProblem30ExpLayer.one_step_assembly_exp` |
| Lipschitz stability of identification | `ChernoffProductNotes.InverseChernoff.inverse_chernoff_stability` |
| Duhamel expansion | `ChernoffProductNotes.InverseChernoffDuhamel.chernoff_power_duhamel_expansion` |
| rate $O(1/n)$ forces quadratic tangency | `ChernoffProductNotes.QuantitativeNeklyudov.chernoff_rate_forces_quadratic_tangency` |

Most declarations are in the namespace `ChernoffProductNotes`; the Problem 30 modules use the
namespaces `RemizovProblem30Core`, `RemizovProblem30HeatInputs`, etc.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`), together with the package FracLap (pinned commit).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 2345 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `ChernoffProductNotes/` | Lean 4 library, 49 modules (namespace `ChernoffProductNotes`) |
| `ChernoffProductNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `scripts/` | Python scripts reproducing the numerical experiments of the papers (see `scripts/README.md`) |
| `papers/` | the two papers and the list of open problems (`.tex`, `.pdf`) |

## License

Apache License 2.0, see `LICENSE`.
