# A guide to the proof

The argument follows the generic alternative in Section 4 of *Rigidity of
the continuous degrees*. It uses a smaller collection of requirements than
a full genericity hypothesis. The key is to construct a separating family
of Turing degrees with two properties. Above each member the order predicate
$D$ picks out a whole Turing cone, and the family detects every failure of
reducibility.

## 1. From names to spectra

[Representations.lean](ContinuousDegrees/Representations.lean) defines
$D_r$ by mutual uniform computability of fast names. For a point $x$ let
$C_x$ code the strict comparisons $a<4^k x(n)$ and $4^k x(n)<a$. Write

$$
S_x=\{ \mathbf z : C_x \text{ is c.e. in } \mathbf z \}.
$$

Here “c.e. in” means being the first-coordinate projection of a binary
relation computable in the oracle. [Approximations.lean](ContinuousDegrees/Approximations.lean)
gives uniform conversions. Given a name, a sufficiently precise approximation
eventually verifies any strict comparison. In the other direction we search
for a pair of bounds less than one unit away from the same dyadic numerator.
At zero we can use nonnegativity in place of a strict lower bound.

The main point of `repReduces_iff` is the implication
$S_y\subseteq S_x \Rightarrow x\leq_r y$. An oracle-by-oracle existence
statement must produce **one** program for all names.

- [Selman.lean](ContinuousDegrees/Selman.lean) considers finite parts of
  relations projecting onto $B=C_y$. A finite string is valid if all its
  positive answers project into $B$. For each program and stem, collect the
  possible positive outputs on valid extensions. If each such collection
  differs from $A=C_x$, a finite extension can force a false positive or
  ensure that some member of $A$ is missed. Meeting these requirements
  while realizing every element of $B$ contradicts the spectrum inclusion.
- [Enumeration.lean](ContinuousDegrees/Enumeration.lean) converts the
  successful program and stem into a uniform computation. Given any
  relation projecting onto $B$, one can certify the validity of a finite
  string by finitely many positive witnesses. Combine those witnesses
  with time-bounded simulations, then project the resulting relation.
- [Uniform.lean](ContinuousDegrees/Uniform.lean) handles program
  substitution, bounded tests and unbounded search. `Dr.spectrumIso`
  is the resulting order isomorphism onto the spectra of points.

## 2. Almost totality from the real coordinates

In the spectrum order, $x\leq y$ means $S_y\subseteq S_x$.
[Vertices of the cube](ContinuousDegrees/Cuts.lean) realize every principal
Turing cone. Denote the point degree with spectrum $[\mathbf t,\infty)$
by $T(\mathbf t)$.

Suppose $T(\deg X)\nleq x$. Inside each interval $[a,a+1]$, use the
base-four digits $1+X(j)$ to specify an interior threshold. Compare
$4^k x(n)$ to it for every triple $(n,k,a)$.

If equality ever holds, every name of $x$ computes $X$. Indeed, at each
level the real lies strictly inside its unique cell. Search for both
strict bounds of that cell. Its index modulo four gives the next digit.
This contradicts the hypothesis. The argument in
[Cells.lean](ContinuousDegrees/Cells.lean) works entirely with finite
intervals.

Consequently either side of each comparison can be certified by a finite
computation. Let $Y$ give all the answers. Every oracle computing a name
of $x$ and computing $X$ computes $Y$. Conversely, $Y$ alone enumerates
both strict cuts by using finer and finer cells adjacent to the requested
bound. Thus [Thresholds.lean](ContinuousDegrees/Thresholds.lean) proves

$$
S_x\cap[\deg X,\infty)=[\deg X\vee\deg Y,\infty).
$$

## 3. Why the diamond predicate suffices

Let $P(a)$ mean that $a$ is a proper join of two degrees with greatest
common lower bound zero. Let $D(x)$ mean that $x$ is a proper join
$a\vee b$ with $P(a)$. The Lean names are `Diamond` and `DiamondCupped`.
Both use only order relations, so automorphisms preserve them.

[Structure.lean](ContinuousDegrees/Structure.lean) proves a local form of
the totality argument. Suppose $x=a\vee b$ is a proper join, $x$ is
nontotal, and $T(t)\leq x$. Then $T(t)\leq a$. Otherwise $a\vee T(t)$
is total by almost totality. It cannot be below $b$, since that would
give $x=b$. Joining it with $b$ would therefore make $x$ total.
Symmetry gives $T(t)\leq b$ too.

For a diamond top this forces $t=0$. Applying the same argument once
more shows that a member of $D$ above any positive total degree is total.
This local implication suffices throughout the proof.

## 4. A separating family

Call a Turing degree $t$ **good** if it strictly bounds a Turing degree
$a$ such that $P(T(a))$ holds and $a$ cups to every Turing degree strictly
above it. This property is upward closed. Every good degree belongs to
$D$ under $T$.

To separate $x\nleq y$, choose $Z$ enumerating $C_y$ but failing to
enumerate $A=C_x$. Three extensions of $Z$ will preserve this failure.

1. [Forcing.lean](ContinuousDegrees/Forcing.lean) adds $G\nleq_T Z$.
   Above any stem the possible positive outputs of a proposed enumeration
   are c.e. in the ground oracle. Since they differ from $A$, there is a
   finite extension forcing a discrepancy.
2. Add $R\nleq_T G$. Require every set c.e. in both $G$ and $R$ to be
   c.e. without an oracle. This takes only countably many extra avoidance
   requirements. Thus the pair is minimal even in the order on point
   spectra.
3. Add one more real outside the lower cone of $Z\oplus G\oplus R$.
   The final degree strictly bounds $a=\deg(G\oplus R)$ and still
   separates $x$ from $y$.

The cupping property is built into step 2. In
[Mask.lean](ContinuousDegrees/Mask.lean), $R(2i)$ says whether position
$i$ of a path is free. Otherwise the value there must be $R(2i+1)$.
Require a free position in every row $\{\langle n,k\rangle:k\in\mathbb N\}$
and require every path to avoid computing $G$.

For the latter requirement, fix a program and the finitely many possible
initial strings. Lengthen a common tail once for each string to prevent
the program from computing $G$. A finite extension is possible since
$G$ is noncomputable. Fixing this whole tail in the tree preserves all
the decisions simultaneously.

Given $u>a$ represented by $U$, put $U(n)$ at every free position of row
$n$ to obtain a path $V$. Then $V\leq_T U$ and $R\oplus V$ computes $U$,
while $V$ cannot compute $G$. Hence $\deg V<u$ and $a\vee\deg V=u$.
[Separation.lean](ContinuousDegrees/Separation.lean) assembles these facts
into `separate`.

## 5. Comparing the cones

For good $s$, the region of $D$ above $T(s)$ is order isomorphic to the
full Turing cone above $s$. If $\pi(T(s))=T(t)$ for good $s,t$, restricting
$\pi$ to these regions and applying the two-cone theorem gives $s=t$.

For any good $t$ with $\pi(T(s))\leq T(t)$, the preimage $\pi^{-1}(T(t))$
lies in $D$ above $T(s)$. By Section 3 it is total and by upward closure
its base is good. Cone comparison now fixes that preimage, giving
$T(s)\leq T(t)$. Separation yields $T(s)\leq\pi(T(s))$. The image is
therefore itself good and total, so the same comparison fixes $T(s)$.

Finally, every degree is determined by its good total upper bounds.
[Cones.lean](ContinuousDegrees/Cones.lean) proves pointwise fixation.
[The root module](ContinuousDegrees.lean) supplies the two-cone theorem
from the pinned dependency and concludes $|\operatorname{Aut}(D_r)|=1$.
