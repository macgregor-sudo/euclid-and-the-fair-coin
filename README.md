# On Euclid, a fair coin, and the five solids

Choose a vertex of a regular tetrahedron uniformly and keep it secret. Given that choice, test three copies independently at one vertex. The chance that all three answer yes is $`5/18`$, compared with $`1/4`$ for a point chosen uniformly on the sphere. To rule out every vertex in one record takes four tests. On the dodecahedron the two counts are six and twenty.

This Lean 4 package accompanies Robert R. MacGregor’s *On Euclid, a fair coin, and the five solids*, [Hexagon 2612.05400v1](https://hexagonmath.org/abs/2612.05400v1). The [statement file](src/EuclidCoin/Challenge.lean) imports Mathlib alone. The [solution file](src/EuclidCoin/Solution.lean) draws on the [proof library](src/FairCoin) and a [separate copy of the definitions](src/EuclidCoin/Definitions.lean). The [coverage table](docs/PAPER-COVERAGE.tsv) relates the paper to the library.

The [comparison](comparator.json) selects seven declarations. The numbers in parentheses are those of the continuously numbered reading copy.

| Paper | Compared declaration | Library declarations in `FairCoin` |
|---|---|---|
| Theorem 2.6 (6) | `Challenge.EuclidCoin.two_chances` | `test_iff`, `two_chances` |
| Theorem 3.4 (11) | `Challenge.EuclidCoin.edge_order` | `Solid.edge_reading`, `Solid.Diagram.first_comparison` |
| Theorem 5.4 (21), circle | `Challenge.EuclidCoin.polygon` | `GreatCircle.polygon_counts` |
| Theorem 5.4 (21), sphere | `Challenge.EuclidCoin.sphere` | `sphere_counts`, `greatest_weight_gain`, `one_per_point` |
| Theorem 6.4 (26) | `Challenge.EuclidCoin.one_vertex` | `vertex_criterion`, `area_squares` |
| Theorem 7.3 (30) | `Challenge.EuclidCoin.five_solids` | `Solid.comparison` |
| Example 8.3 (34) | `Challenge.EuclidCoin.hesse` | `Qutrit.hesse_agree`, `Qutrit.hesse_repeated`, `Qutrit.hesse_basis`, `Qutrit.hesse_counts` |

## Points, tests and records

On the unit sphere in $`\mathbb R^3`$, the point $`X`$ has signed height $`h_B(X)=x\cdot b`$ towards the pole $`B`$. Its foot on the diameter from $`A=-B`$ to $`B`$ is $`H=(x\cdot b)b`$. The fractional reading from $`A`$ is $`t=(1+h_B(X))/2`$.

A source chooses a single point and supplies copies of that choice. The test directions are fixed in advance and may repeat. Given the chosen point, the answers are independent. For a record of answers in order, replace each no at $`B`$ by a yes at $`-B`$. In the resulting list of poles $`B_1,\ldots,B_k`$ the record probability for source $`S`$ is

$$
\operatorname{prob}(S,B_1,\ldots,B_k)
=\mathbb E_{X\sim S}\prod_{j=1}^k\frac{1+h_{B_j}(X)}2.
$$

When all tests face $`B`$, write $`q_k(S,B)`$ for the chance that all answer yes. A finite source $`V`$ has positive weights summing to one. The reference $`U`$ is uniform by area on the sphere or by arc length on the specified great circle. The first change $`d(V,U)`$ is the least length at which some record has different probabilities. Exclusion $`e(V,U)`$ is the least length at which some record has probability zero for $`V`$ and strictly positive probability for $`U`$.

## Theorem 2.6 · `two_chances`

Fix any pole $`B`$. An axially symmetric test has chance of yes $`p(X,B)=f(t)`$, with $`0\le f\le1`$ on the unit interval, $`f(0)=0`$ and $`f(1)=1`$. Suppose that choosing either endpoint of a chord with a fair coin gives the same mean chance for all chords with the same midpoint. The compared statement says that the bounds, endpoint values and equal means hold if and only if the profile agrees with the identity throughout $`[0,1]`$. Values outside this interval are unrestricted.

In the library `FairCoin.two_chances` gives both geometric expressions for each probability,

$$
p(X,B)=\frac{AH}{AB}=\frac{AX^2}{AB^2},\qquad
1-p(X,B)=\frac{HB}{AB}=\frac{BX^2}{AB^2}.
$$

No continuity hypothesis is needed.

## Theorem 3.4 · `edge_order`

In the coordinates of `Solid.raw` the cube has corners $`(\pm2,\pm2,\pm2)`$. The four with positive coordinate product give the tetrahedron. For the octahedron take $`\pm2`$ times the three coordinate vectors. For the icosahedron take all cyclic permutations and independent sign choices of $`(0,1+\sqrt5,2)`$. For the dodecahedron augment the cube by the corresponding permutations and sign choices of $`(0,\sqrt5-1,\sqrt5+1)`$.

Normalize each vector to unit length. Every vertex has a nearest distinct neighbour. Across any such edge the chance of no is the squared edge length in diameters, and these chances decrease strictly down the table.

| Solid | Chance of no |
|---|---|
| Tetrahedron | $`2/3`$ |
| Octahedron | $`1/2`$ |
| Cube | $`1/3`$ |
| Icosahedron | $`(5-\sqrt5)/10`$ |
| Dodecahedron | $`(3-\sqrt5)/6`$ |

The separate library statement `Solid.Diagram.first_comparison` identifies these numbers with the fractions $`AD/AB,CB/AB,DB/AB,LB/AB,DP/AB`$ in Euclid’s construction.

## Theorem 5.4 · `polygon`

Take any great circle, any starting angle and $`n\ge3`$ vertices spaced by $`2\pi/n`$. With equal weights and the circle as reference, $`d=e=n`$, even when the tests may point outside the plane of the circle.

## Theorem 5.4 · `sphere`

For any $`N\ge3`$ distinct points on the sphere with positive weights summing to one, the comparison with uniform area gives

$$
1\le d\le N-1<N=e.
$$

## Theorem 6.4 · `one_vertex`

Give equal weights to a nonempty finite list of labelled vertices. Suppose that for every pair of labels there is a permutation taking the first to the second while preserving all scalar products. The points need not be distinct. Choose any vertex $`B`$. For every $`k\ge0`$, agreement with uniform area on every record of length $`k`$ in all directions is equivalent to

$$
q_k(V,B)=\frac1{k+1}.
$$

Whenever agreement fails, in particular at the first change, the left side is strictly larger. The rotations in the paper suffice for transitivity. The formal criterion also allows permutations preserving the scalar products without preserving orientation.

## Theorem 7.3 · `five_solids`

For the five coordinate sets above with equally likely vertices and uniform area as reference, the first change is an increase when all tests face any one vertex and all answer yes. The last column gives the increase $`q_d(V,B)-1/(d+1)`$.

| Solid | First change $`d`$ | Exclusion $`e`$ | Increase |
|---|---:|---:|---:|
| Tetrahedron | 3 | 4 | $`1/36`$ |
| Octahedron | 4 | 6 | $`1/120`$ |
| Cube | 4 | 8 | $`1/270`$ |
| Icosahedron | 6 | 12 | $`1/2100`$ |
| Dodecahedron | 6 | 20 | $`1/6804`$ |

The library statement `Solid.comparison_placed` also covers every placement with the same pairwise scalar products.

## Example 8.3 · `hesse`

For a qutrit the pure states and the test directions are complex rays in $`\mathbb C^3`$, represented by unit vectors. The chance of yes at $`b`$ is $`|\langle b,x\rangle|^2`$, and no has the complementary probability. The reference is the law of a ray spanned by a uniform unit vector.

Choose an orthonormal basis $`A,B,C`$ and put $`\omega=(-1+i\sqrt3)/2`$. Give equal weights to the nine rays represented, for $`j=0,1,2`$, by

$$
\frac{B-\omega^j C}{\sqrt2},\qquad
\frac{C-\omega^j A}{\sqrt2},\qquad
\frac{A-\omega^j B}{\sqrt2}.
$$

Every record through two copies agrees with the reference. At any one of the nine rays the chance that both tests answer yes is $`1/6`$ for either source. With three copies the probabilities for all three to answer yes are $`1/8`$ for the nine rays and $`1/10`$ for the reference. At $`A,B,C`$ in order the corresponding probabilities are zero and $`1/60`$. The separate library statement `Qutrit.hesse_counts` records the consequence $`d=e=3`$.

## Theorem A.1 · `Qutrit.Three.sharp_rates`

Keep three copies and require an outcome that is impossible for every Hesse ray. How often can a measurement give this outcome for a pure qutrit drawn uniformly? The maximum over joint measurements is $`1/5`$. Over separable acceptance effects it is $`1/10`$. Measuring in the same three-outcome basis on each copy and accepting all six orders of three different letters gives $`6/60=1/10`$.

The [library proof](src/FairCoin/Sharp.lean) represents an effect by a finite family of linear forms on the full 27-dimensional tensor space. The sum of their squared moduli is bounded by the squared norm of every input. For a separable effect one can choose the forms to be products. The proof gives explicit measurements attaining both bounds. This is an additional result outside the seven selected comparisons. The paper explains why protocols using separate measurements with classical communication and no shared entanglement have separable acceptance effects.

## Scope of the formalization

The counts concern separate binary tests. On the sphere, `First` and `Exclusion` express the two minima using `IsLeast`, and `Agree` quantifies over all lists of a given length. The empty product has probability one. A qutrit record stores the answer as well as the ray, since the complement of a rank-one projection has rank two.

For the sphere, `Law` is a real linear functional on functions of a point. The finite laws are sums of weighted evaluations. The area and arc length laws extend integration from the subspace of integrable functions. Only values on that subspace enter the probabilities. The formal argument uses normalized sphere measure and the angular parametrization of the circle.

Further results in the library include the distribution of the projected point, the parity rule for records at a single vertex at the first change, the level counts of the solids and the distribution of the squared qutrit amplitudes as the three intervals formed by two independent uniform cuts. The qubit matrix identities in `Qubit.equal_mixtures` and `Qubit.trace_chance` connect midpoint equality and the reading of a diameter with the corresponding quantum formulas.

## Proof outline

For a chord with endpoint readings $`s,t`$, a perpendicular to both the midpoint radius and the test axis gives a second chord with the same midpoint. Both new readings are $`(s+t)/2`$ (`horizontal_chord`). Equal means give the midpoint equation (`midpoint_chance`). Every reading is the midpoint of an endpoint and another reading. Its absolute error is therefore at most half the supremum of all errors. The supremum is zero (`test_iff`). This gives the preservation of closed dyadic intervals used in the paper (`dyadic_chance`).

For the two counts, a requested answer excludes just one point of the sphere. Thus all the positive masses must be excluded separately, whereas deleting finitely many points costs no area or arc length (`exclusion_weighted`, `prob_pos_of_nullSingleton`). On a circle each height contributes frequencies $`\pm1`$. All nonconstant frequencies of magnitude less than $`n`$ have mean zero both around the circle and on the polygon. This gives agreement below length $`n`$ (`GreatCircle.polygon_heights`, `agree_iff_heights`).

On the sphere the reading is uniform on $`[0,1]`$ (`surface_map_yes`). In $`N-1`$ tests at a point of greatest weight, that point alone contributes at least $`1/N`$, the uniform chance of all answering yes. At least one other point differs from its antipode and contributes strictly more than zero (`greatest_weight`).

For a transitive set the excess at a single vertex is a sum of squares (`vertex_sum_squares`). Each square measures the difference between two means of a product of coordinate heights, allowing unused positions. Vanishing of all these differences gives agreement for all test directions. The five coordinate sets give the height multiplicities at each pole (`Solid.height_sum`). Taking powers then gives the first unequal moments and the increases in the table (`Solid.moments`, `Solid.at_vertex`).

For the nine rays each distinct pair has transition probability $`1/4`$ (`Qutrit.hesse_overlap`). The mean squared transition probability for two independent draws from the nine rays is $`(1+8/16)/9=1/6`$. This equals the spherical mean at every fixed ray, so the squared matrix distance between the two average two-copy states vanishes (`Qutrit.hesse_two_copy`). For the three basis tests, every Hesse vector has one zero coordinate, while integrating the product of the three squared amplitudes over the uniform probability triangle gives $`1/60`$ (`Qutrit.basis_haar`).

On three copies the amplitudes that vanish on all nine inputs are linear combinations of $`x^3+y^3+z^3`$ and $`xyz`$ (`pencil_iff`). For a product of linear forms the proof compares two expressions for the determinant of its Hessian (`factor_bound`). The bound then follows by testing the effect on the alternating sum of six basis vectors (`budgets`).

## Mathematical sources and software

Euclid’s *Elements*, XIII.13–18, gives the edge constructions and their comparison. Archimedes, *On the sphere and cylinder*, I.33 and I.42–43, gives the areas used in the paper. Delsarte, Goethals and Seidel describe the regular polygons and solids as [spherical designs](https://doi.org/10.1007/BF03187604), Definition 5.1 and Examples 5.7–5.8 and 5.14–5.16.

The qubit coordinates follow [Masanes and Müller](https://doi.org/10.1088/1367-2630/13/6/063001), equations (15) and (38)–(39). For the projective design criterion see [Roy and Scott](https://doi.org/10.1063/1.2748617), Theorem 2.3 and equations (2.6)–(2.7). For the distribution of squared amplitudes see [Życzkowski and Sommers](https://doi.org/10.1088/0305-4470/34/35/335), Appendix, equation (A5) and the following paragraph. The Hesse coordinates use the shifts and phases of [Zhu](https://doi.org/10.1016/j.aop.2015.08.005), equations (2) and (8).

The proofs use Mathlib directly, including `Measure.toSphere` for surface area, `LinearMap.exists_extend` for the integration functional and `Fintype.prod_sum` for the sum of squares. No external proof source was copied or adapted. [Third-party notices](THIRD_PARTY_NOTICES.md) give the revision and licence of every Lake dependency. The following earlier AI-generated work of the author is cited for context only.

| Package | Palomar registration |
|---|---|
| [albert-frame-triple-invariants](https://github.com/macgregor-sudo/albert-frame-triple-invariants/tree/dd06ef5d423a0e4a5d814d2c221e999b98887ee1) | [PALOMAR-2026-09-13-000001, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-09-13-000001-v1.json) |
| [compact-albert-recognition](https://github.com/macgregor-sudo/compact-albert-recognition/tree/40d3b344180d9ddb78aaa2876873377c1e631515) | [PALOMAR-2026-10-16-000013, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-10-16-000013-v1.json) |
| [tight-39-code](https://github.com/macgregor-sudo/tight-39-code/tree/46f01c135aacea9003435e7f1dc99b4a69568e83) | [PALOMAR-2026-10-29-000034, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-10-29-000034-v1.json) |
| [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/38a79db212924d3f85f38d86277330d833f8c83f) | [PALOMAR-2026-11-27-000073, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000073-v1.json) |
| [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/4bdf2176b66678627869e7e2af8654bfb4d18685) | [PALOMAR-2026-11-27-000005, version 2](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000005-v2.json) |
| [quaternionic-mub-bound](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3) | [PALOMAR-2026-12-10-000057, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-10-000057-v1.json) |
| [finite-quantum-memory](https://github.com/macgregor-sudo/finite-quantum-memory/tree/cfa30b0baf15776a75eb6007e1189391b1891b56) | [PALOMAR-2026-12-11-000005, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-11-000005-v1.json) |
| [projective-face-lattices](https://github.com/macgregor-sudo/projective-face-lattices/tree/d78acdbe78c750816e90d13c31c9cdddbb366f3d) | [PALOMAR-2026-12-18-000165, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000165-v1.json) |
| [cartan-cubic-rigidity](https://github.com/macgregor-sudo/cartan-cubic-rigidity/tree/1c921b988e92d1661df6d328449ff43a8aab879d) | [PALOMAR-2026-12-20-000130, version 1](https://data.palomar-registry.org/entries/PALOMAR-2026-12-20-000130-v1.json) |

## Lean verification and licence

The Lean sources of version 1.0.0 compile with the pinned toolchain. The seven solution declarations match their independent statements. The axiom audit includes the declarations in all 35 rows of the coverage table.

The [toolchain](lean-toolchain) pins Lean 4.36.0. The [manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. To fetch its cache and build the solution and both libraries from the repository root, run

```sh
lake exe cache get
lake build EuclidCoin.Solution
lake build
```

The statement file leaves one `sorry` for each of the seven theorem bodies. The solution imports the library independently of that file. To inspect a solution’s axioms, import only the solution in a separate file.

```lean
import EuclidCoin.Solution
#print axioms Challenge.EuclidCoin.five_solids
```

Only `propext`, `Quot.sound` and `Classical.choice` are permitted. The [Palomar workflow](.github/workflows/palomar.yml) pins the verifier that prepares the protected configuration and exports the statements and the solution separately. Given those three files, the comparison step is

```sh
lake comparator --config protected.json --challenge-from-export challenge.export --solution-from-export solution.export
```

The original Lean code is licensed under [Apache-2.0](LICENSE). The [software citation](CITATION.cff) gives the author’s [ORCID](https://orcid.org/0009-0003-1734-8054).

Except for attributed third-party material, all text and code is AI-generated under Robert MacGregor’s direction.
