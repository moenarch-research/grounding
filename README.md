# grounding

[![CI](https://github.com/moenarch-research/grounding/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/grounding/actions/workflows/ci.yml)

Ground, dependence and regress in Lean 4.

**[Tour with examples](https://moenarch-research.github.io/grounding/)** · [all definitions and theorems](https://moenarch-research.github.io/grounding/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`Grounding.Descent`](Grounding/Descent.lean) | walking down an accessible relation; imports nothing, uses no axioms |
| [`Grounding.Regress`](Grounding/Regress.lean) | what is grounded in a source, as the least solution of the local rule of transmission; what an infinite chain leaves open; two readings of “no infinite regress” |
| [`Grounding.PureLogic`](Grounding/PureLogic.lean) | the system PLG of Kit Fine’s *The Pure Logic of Ground*: derived rules, no cycles, well-foundedness with finitely many atoms, a consistent infinite descent |

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "Grounding"
git = "https://github.com/moenarch-research/grounding"
rev = "v0.1.0"
```

Then `import Grounding`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The theorems are about relations and derivations. None of them says that a particular relation is well-founded. Fine’s fact semantics and his completeness theorem are not formalised.

## Related work

We searched GitHub for “pure logic of ground”, “strict partial ground” and “grounding” together with metaphysics, and found no other Lean project on the logic of ground. Mathlib has the notions used for regresses: accessible elements, well-founded relations and least fixed points.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* K. Fine, *The pure logic of ground*, The Review of Symbolic Logic 5 (2012), 1–25

## Origin

The library started from material in [formal-logos](https://github.com/moritzbrantner/formal-logos) and is developed independently of it.

## Licence

[Apache 2.0](LICENSE)
