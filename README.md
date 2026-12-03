# Macaulay2 computations for arrangements of maximal minors

Computational material accompanying the manuscript:

**Marek Janasz, _Geometry of some determinantal arrangements_.**

The repository contains exact computations for full determinantal arrangements
and for their subarrangements, including an example of a free total space
with non-free transversal arrangements.

## Files

- [`maxminors_computations.m2`](maxminors_computations.m2): main computations
  for the full determinantal arrangements, Parts 1–8 (including Part 3b).
- [`free_total_space.m2`](free_total_space.m2): computations for the free
  subarrangement of the 3 x 5 determinantal arrangement, its transversal
  family, and the classification of subarrangements, Parts 1–5.
- [`transversal_lattices.py`](transversal_lattices.py): independent exact checks
  of characteristic polynomials for integral transversal configurations.
- [`transversal_lattices_output.txt`](transversal_lattices_output.txt): output
  of the independent Python checks.
- `LICENSE`: MIT license.

## Requirements and execution

The manuscript reports computations using Macaulay2 1.22 over the rational
field `QQ`. No additional packages are needed for the Macaulay2 scripts.
Macaulay2 is available at <https://macaulay2.com/>.

Run the scripts independently from the repository directory:

```sh
M2 --script maxminors_computations.m2
M2 --script free_total_space.m2
```

To save the actual output for reproducibility:

```sh
M2 --script maxminors_computations.m2 > maxminors_output.txt 2>&1
M2 --script free_total_space.m2 > free_total_space_output.txt 2>&1
```

The larger module computations can require substantial time and memory.

## Mathematical setting

For a generic $m\times n$ matrix $M=(x_{rk})$, with $m<n$, let
$\Delta_I$ denote the maximal minor on the columns indexed by $I$. Set

$$f_{m,n}=\prod_{I\in\binom{[n]}{m}}\Delta_I,\qquad D_{m,n}=V(f_{m,n}).$$

If $f$ is a product of distinct irreducible factors $f_i$, the module of
logarithmic derivations is computed by imposing $\theta(f_i)\in(f_i)$ for
all $i$. All the defining polynomials used in the scripts have rational
coefficients; exact computation over `QQ` gives the corresponding modules
over the complex numbers by flat base change.

## 1. Full determinantal arrangements

The main script `maxminors_computations.m2` follows the organization of the
computational appendix of the manuscript.

| Part | Calculation |
| --- | --- |
| 1 | Known free cases: $D_{2,n}$ for $3\le n\le7$, and $D_{3,4}$. |
| 2 | Nine-variable certificate for $D_{3,5}$ in the rank-two chart: minimal resolution and radical of the relevant Fitting ideal. |
| 3 | Full 15-variable module for $D_{3,5}$: generators, signed fields, congruences, generating sets and syzygies. |
| 3b | Row and column multidegrees of minimal generators and syzygies. |
| 4 | Rank of the presentation matrix on the generic rank-one locus. |
| 5 | Logarithmic derivations of the ten-plane arrangement associated with five vectors in general position. |
| 6 | Five-plane family $c_1c_2c_3(c_1+c_2+c_3)(c_1+sc_2+uc_3)$ and its non-free locus. |
| 7 | Rank-$(m-1)$ charts for sizes 3 x 5, 4 x 6, 5 x 7 and 3 x 6. |
| 8 | Local generator counts for the 4 x 6 chart at rational sample points (fixed random seed 2026). |

### Principal computational certificates

The nine-variable chart has minimal graded free resolution

$$0\longrightarrow S(-7)\longrightarrow S(-1)^7\oplus S(-6)^3\longrightarrow\operatorname{Der}(-\log f'_{3,5})\longrightarrow0.$$

The radical of the relevant Fitting ideal is $(c_3,c_4,c_5)$.

The full module has minimal graded free resolution

$$0\longrightarrow R(-11)^3\longrightarrow R(-1)^{13}\oplus R(-10)^5\longrightarrow\operatorname{Der}(-\log D_{3,5})\longrightarrow0.$$

Together with the geometric arguments in the paper, these computations
establish that $D_{3,5}$ is not free, that its non-free locus consists exactly
of the matrices of rank at most two, and that the number of local minimal
generators at $p$ is $18-\operatorname{rank}M(p)$.

Expected degrees of minimal generators in the rank-$(m-1)$ charts:

| Size | Variables | Degrees (with multiplicities) |
| --- | ---: | --- |
| 3 x 5 | 9 | $1^7,6^3$ |
| 4 x 6 | 12 | $1^9,8^6$ |
| 5 x 7 | 15 | $1^{11},10^{10}$ |
| 3 x 6 | 12 | $1^8,11^8,12^{12},13^{19},17$ |

Here the multiplicities refer to generators of the chart module, not to
exponents of a free divisor. The point evaluations in Part 8 are auxiliary
checks, not a proof of a global description of the non-free locus.

## 2. A free total space with non-free fibres

The second script `free_total_space.m2` accompanies the subsection entitled
**A free total space with non-free fibres**.

Define

$$\mathcal I_0=\{124,135,145,235,245,345\},\qquad f_0=\prod_{I\in\mathcal I_0}\Delta_I,\qquad D_0=V(f_0).$$

The divisor $D_0$ is free with exponents $(1^{14},4)$, whereas its
transversal arrangement at every rank-two point with pairwise independent
columns is not free and has characteristic polynomial

$$\chi(t)=(t-1)(t^2-5t+7).$$

The transversal family is described, up to a smooth factor, by

$$Q_s(x,y,z)=xyz(x-z)(y-z)(y-sx),\qquad \mathcal Q(s,x,y,z)=Q_s(x,y,z).$$

The divisor $V(\mathcal Q)$ is free in the four-dimensional total space.
For $s\notin\{0,1\}$ the fibres are non-free arrangements with constant
intersection lattice. At $s=1$ the fibre is the essential braid arrangement
of type $A_3$ (up to a nonzero scalar in the equation), and at $s=0$ the
polynomial is not reduced.

| Part | Calculation |
| --- | --- |
| 1 | The fifteen logarithmic fields for $D_0$, the Saito determinant constant $-1$ with the specified ordering, and the module of logarithmic derivations. |
| 2 | The rank-two chart equation for $D_0$ and its normal form under the explicit change of variables. |
| 3 | The four logarithmic fields for $\mathcal Q$ and their Saito determinant. |
| 4 | Logarithmic derivations of $Q_s$ at selected reduced rational fibres. |
| 5 | Enumeration of the 33 non-empty graph classes on five vertices, and the computations for subarrangements of $D_{2,5}$ and $D_{3,5}$ and their transversal arrangements. |

The main freeness and normal-form identities for $D_0$ and $\mathcal Q$
are proved in the manuscript. Part 5, in contrast, provides the
computer-algebra data supporting the enumeration and freeness table.

### Classification of subarrangements

The Gale complement graph of a set of maximal minors $\mathcal I$ of a
3 x 5 matrix has edge set $G_{\mathcal I}=\{[5]\setminus I:I\in\mathcal I\}$.
The manuscript records the following results, up to the action of $S_5$:

- 33 non-empty classes of subarrangements;
- 10 classes for which $D_{\mathcal I}$ is free, including four whose
  generic transversal arrangement is not free;
- 15 free classes of the corresponding 2 x 5 graphic determinantal
  divisors, all with chordal graphs;
- a $K_4$ example with free transversal arrangement but non-free total divisor;
- a bowtie example with the same transversal characteristic polynomial as
  $D_0$, but a non-free total divisor with resolution

$$0\longrightarrow R(-5)^3\longrightarrow R(-1)^{13}\oplus R(-4)^5\longrightarrow\operatorname{Der}(-\log D_{\mathcal I})\longrightarrow0.$$

These examples distinguish freeness of the full divisor from freeness of
its transversal arrangements and from their characteristic polynomial.

## 3. Independent checks of transversal lattices

The optional script `transversal_lattices.py` computes the intersection
lattices and characteristic polynomials over the rationals using only
Python 3.8+ and its standard library. Run:

```sh
python transversal_lattices.py
```

It checks the arrangements of planes spanned by pairs of 5–8 vectors in
three dimensions, and the arrangement of 20 hyperplanes spanned by triples
of six vectors in four dimensions. These are newly chosen, reproducible
integral examples, independent of the original Macaulay2 computations.
A calculation at a sample configuration alone is not a proof of genericity.

## Reproducibility and citation

Please cite the accompanying manuscript and the exact Git commit of this
repository used for the computations. A tag or release may be used to
identify the computational material corresponding to a particular manuscript
version. Output files, if included, should be produced by running the
corresponding scripts rather than transcribing expected results.

The manuscript title is _Geometry of some determinantal arrangements_, by
Marek Janasz. The code is distributed under the MIT license.
