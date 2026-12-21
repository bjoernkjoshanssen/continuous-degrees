# Rigidity of the continuous degrees

This Lean 4 project proves that every order automorphism of Joseph Miller's
continuous degrees is the identity.

```lean
import ContinuousDegrees

open ContinuousDegrees

example (π : Dr ≃o Dr) : π = OrderIso.refl Dr := rigidity π
example (π : Dr ≃o Dr) (x : Dr) : π x = x := fixed π x
```

[Main theorem](ContinuousDegrees.lean) · [Definition of the quotient](ContinuousDegrees/Representations.lean) · [Proof guide](PROOF.md) · [Statement and axiom checks](scripts/Check.lean)

## The object of the theorem

A point is a sequence $x \in [0,1]^{\mathbb N}$. A name is a function
$p:\mathbb N\to\mathbb N$ satisfying

$$
\left| x(n)-\frac{p(\langle n,k\rangle)}{4^k}\right| < \frac{1}{4^k}
\quad\text{for all }n,k.
$$

`RepReduces x y` requires **one oracle program** that transforms every
name of $y$ into a name of $x$. The type `Dr` is the quotient by mutual
reducibility. The theorem quantifies over arbitrary order isomorphisms
from this quotient to itself. There is no preservation hypothesis on
total degrees.

Miller's [Proposition 3.5](https://people.math.wisc.edu/~jsmiller8/Papers/continuous.pdf)
justifies working with the Hilbert cube. We use coordinatewise fast names
as the presentation of that space. The reduction of arbitrary computable
metric spaces to the cube and the alternative presentation by $C[0,1]$
are outside this formalization.

Inside Lean, `repReduces_iff` identifies uniform reducibility with reverse
inclusion of the Turing spectra of names. The proof includes the conversions
between fast names and strict cuts, the required uniformization argument,
and the almost totality of every point.

## Palomar statement

$$
\lvert\operatorname{Aut}(\mathcal D_r)\rvert=1.
$$

The [Challenge](ContinuousChallenge.lean) gives a self-contained statement
over Mathlib. It describes oracle programs, the approximation guarantee
above, and the exact comparison that a surjective degree map must induce.
The [Solution](ContinuousSolution.lean) imports the proof independently.
[Comparator](comparator.json) checks two declarations in
`ContinuousDegrees.Palomar`.

| Declaration | Mathematical content |
| --- | --- |
| `exists_presentation` | The quotient by mutual uniform reducibility realizes the specified order. |
| `rigidity` | In every presentation of this order, each automorphism is the identity and the group has cardinality one. |

Surjectivity and exact comparison exclude extra points and ensure that
two sequences have the same image precisely when each reduces to the
other. The first theorem supplies the degree map. The second transports
the quotient theorem along the resulting order isomorphism.

The two deliberate `sorry` placeholders belong only to the Challenge.
The [public abstract and provenance](formalization.yaml) describe the
continuous-degree result. The theorem on Turing cones enters only on
the proof side. The [proof guide](PROOF.md) explains how the construction
separates continuous degrees without assuming automorphisms preserve
totality. First-order definability of the total degrees remains a separate
question.

## Build and check

Use the toolchain specified in `lean-toolchain`. From the repository root run

```sh
lake exe cache get
lake build
lake env lean scripts/Check.lean
```

The first build compiles the substantial two-cone development in
[tt-auto](https://github.com/bjoernkjoshanssen/tt-auto/tree/99621af8867a5d272b16eb1454a15f59fb43e9ea).
Lake pins that revision and all transitive dependencies. The check script
expands the quotient order to the formula for names above, checks both
forms of the theorem, and fails if a checked declaration depends on any
axiom outside `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap, run `lake comparator` to compare the two
modules locally. To also run the bundled NanoDa and con-ron kernels,
use `bash scripts/verify-comparator.sh`. This generates a temporary
checker configuration and leaves the submitted JSON unchanged.
The registry performs its own verification on the
submitted commit. Use the repository root, `comparator.json` and
`formalization.yaml` for this standalone result.

For a shorter first build while reading the proof, run

```sh
lake build ContinuousDegrees.Representations
```

This checks the development through `rigidity_of_two_cones`, which takes
the precise cone comparison statement as an argument. The root module
supplies its proof, `OAI.TuringRigidity.TwoConeMain.cones_orderIso_iff`,
and exports the unconditional `ContinuousDegrees.rigidity`.

## Mathematical background

- J. S. Miller, [Degrees of unsolvability of continuous functions](https://people.math.wisc.edu/~jsmiller8/Papers/continuous.pdf), *Journal of Symbolic Logic* 69 (2004), 555–584. See Proposition 3.5, Theorem 4.2 and Corollary 4.3.
- U. Andrews, G. Igusa, J. S. Miller and M. I. Soskova, [Characterizing the continuous degrees](https://people.math.wisc.edu/~soskova/preprints/codable.pdf), *Israel Journal of Mathematics* 234 (2019), 743–767. See Lemma 3.2 for almost totality.
- B. Kjos-Hanssen, [Pairwise rigidity of principal Turing cones](https://github.com/bjoernkjoshanssen/tt-auto/blob/99621af8867a5d272b16eb1454a15f59fb43e9ea/RequestProject/TuringTwoConeMain.lean), `tt-auto`. This is the result used as [3] in the research note *Rigidity of the continuous degrees*.
