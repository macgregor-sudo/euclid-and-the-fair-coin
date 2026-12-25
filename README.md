# On Euclid, a fair coin, and the five solids

Choose a vertex of a regular tetrahedron uniformly and keep it secret. Given that choice, test three copies independently at one vertex. The chance that all three answer yes is $`5/18`$, compared with $`1/4`$ for a point chosen uniformly on the sphere. To rule out every vertex in one sequence of answers takes four tests. On the dodecahedron a probability first differs at six tests, and ruling out every vertex takes twenty.

The package compares a finite source of points with the uniform source on its sphere or circle. It uses two counts. The first change is the least number of tests at which some sequence of answers has different probabilities for the two sources. For equally likely points on the sphere it is one more than the strength of the points as a spherical design. Exclusion is the least number at which some sequence is impossible for the finite source and possible for the uniform one. This is one-sided unambiguous discrimination of the two sources by separate tests, with a criterion given by [Chefles](https://doi.org/10.1103/PhysRevA.69.050307). The comparison is addressed to readers who study spherical and projective designs, or who ask how many copies are needed to tell quantum states apart.

There are two principal results. The first applies when symmetries carry each vertex to every other. It decides from tests at a single vertex whether the finite and uniform sources agree on every record of a given length. The second gives, for each of the five regular solids, the first change, the exact excess in probability there, and exclusion.

This Lean 4 package accompanies Robert R. MacGregor’s *On Euclid, a fair coin, and the five solids*, version 3, [Hexagon 2612.05400v3](https://hexagonmath.org/abs/2612.05400v3). The [statement file](src/EuclidCoin/Challenge.lean) imports Mathlib alone. The [solution file](src/EuclidCoin/Solution.lean) draws on the [proof library](src/FairCoin) and a [separate copy of the definitions](src/EuclidCoin/Definitions.lean). The [coverage table](docs/PAPER-COVERAGE.tsv) relates the paper to the library.

The program Comparator checks that the statement proved is the one in `Challenge.lean`, that the proof uses only the permitted axioms, and that the Lean kernel accepts it. The [comparator’s configuration file](comparator.json) selects seven declarations. Two are the principal results. Two, on regular polygons and on arbitrary finite sources on the sphere, are supporting comparisons of the two counts. Two are classical background, Jensen’s bounded midpoint theorem and the edge lengths of the five solids compared by Euclid. One is a worked example on the Hesse configuration, a known projective 2-design. The novelty of these seven statements has not been established, and none is claimed for any of them. The paper numbers its statements by section, and the Lean comments number them from 1 to 35 in order. Theorem 6.4, for example, is Theorem 26 in the comments. The second number is given in parentheses below, and after `st:` in the [coverage table](docs/PAPER-COVERAGE.tsv).

| Paper | Compared declaration | Role | Library declarations in `FairCoin` |
|---|---|---|---|
| Theorem 6.4 (26) | `Challenge.EuclidCoin.one_vertex` | principal result | `vertex_criterion`, `area_squares` |
| Theorem 7.3 (30) | `Challenge.EuclidCoin.five_solids` | principal result | `Solid.comparison` |
| Theorem 5.4 (21), circle | `Challenge.EuclidCoin.polygon` | supporting comparison | `GreatCircle.polygon_counts` |
| Theorem 5.4 (21), sphere | `Challenge.EuclidCoin.sphere` | supporting comparison | `sphere_counts`, `greatest_weight_gain`, `one_per_point` |
| Theorem 2.6 (6) | `Challenge.EuclidCoin.two_chances` | background (Jensen) | `test_iff`, `two_chances` |
| Theorem 3.4 (11) | `Challenge.EuclidCoin.edge_order` | background (Euclid) | `Solid.edge_reading`, `Solid.Diagram.first_comparison` |
| Example 8.3 (34) | `Challenge.EuclidCoin.hesse` | worked example | `Qutrit.hesse_agree`, `Qutrit.hesse_repeated`, `Qutrit.hesse_basis`, `Qutrit.hesse_counts` |

## Points, tests and records

On the unit sphere in $`\mathbb R^3`$, the point $`X`$ has signed height $`h_B(X)=x\cdot b`$ towards the pole $`B`$. Its foot on the diameter from $`A=-B`$ to $`B`$ is $`H=(x\cdot b)b`$. The fractional reading from $`A`$ is $`t=(1+h_B(X))/2`$.

A source chooses a single point and supplies copies of that choice. The test directions are fixed in advance and may repeat. Given the chosen point, the answers are independent. The answers in order form a record. Replace each no at $`B`$ in it by a yes at $`-B`$. In the resulting list of poles $`B_1,\ldots,B_k`$ the record probability for source $`S`$ is

$$
\mathrm{prob}(S,B_1,\ldots,B_k)
=\mathbb E_{X\sim S}\prod_{j=1}^k\frac{1+h_{B_j}(X)}2.
$$

When all tests face $`B`$, write $`q_k(S,B)`$ for the chance that all answer yes. A finite source $`V`$ has positive weights summing to one. The uniform source $`U`$ chooses its point uniformly by area on the sphere or by arc length on the specified great circle. The first change $`d(V,U)`$ is the least length at which some record has different probabilities. Exclusion takes $`e(V,U)`$ answers, the least length at which some record has probability zero for $`V`$ and strictly positive probability for $`U`$.

## Principal results

### Theorem 6.4 · `one_vertex`

Give equal weights to a nonempty finite list of labelled vertices. Suppose that for every pair of labels there is a permutation taking the first to the second while preserving all scalar products (transitivity). The points need not be distinct. Choose any vertex $`B`$. For every $`k\ge0`$, agreement with uniform area on every record of length $`k`$ in all directions is equivalent to

$$
q_k(V,B)=\frac1{k+1}.
$$

Whenever agreement fails, in particular at the first change, the left side is strictly larger. The rotations in the paper suffice for transitivity. In Lean this one-vertex criterion also allows permutations preserving the scalar products without preserving orientation.

The criterion is close to known results. By [Roy and Scott](https://doi.org/10.1063/1.2748617), Theorem 2.3 and equations (2.6)–(2.7), the mean of $`p(X,Y)^k`$ over two independently chosen vertices is at least $`1/(k+1)`$, with equality exactly when the two sources agree through $`k`$ copies. This is a form of the Welch bound. When symmetries carry each vertex to every other, the mean over $`X`$ is the same for every vertex $`Y`$, so one vertex suffices. [Mohammadpour and Waldron](https://arxiv.org/abs/1912.07151v1) give this reduction for a uniform orbit of a finite unitary group. [Womersley](https://doi.org/10.1007/978-3-319-72456-0_57) also writes the excess as a sum of squares. The compared statement uses one vertex in place of the double mean, allows reflections, and gives the strict excess at every length at which agreement fails.

### Theorem 7.3 · `five_solids`

In the coordinates of `Solid.raw` the cube has vertices $`(\pm2,\pm2,\pm2)`$. The four with positive coordinate product give the tetrahedron. For the octahedron take $`\pm2`$ times the three coordinate vectors. For the icosahedron take all cyclic permutations and independent sign choices of $`(0,1+\sqrt5,2)`$. For the dodecahedron augment the cube by the corresponding permutations and sign choices of $`(0,\sqrt5-1,\sqrt5+1)`$. Normalize each vector to unit length.

For these five vertex sets with equally likely vertices, compared with the uniform source on the sphere, the first change is an increase when all tests face any one vertex and all answer yes. The last column gives the excess $`q_d(V,B)-1/(d+1)`$.

| Solid | First change $`d`$ | Exclusion $`e`$ | Excess |
|---|---:|---:|---:|
| Tetrahedron | 3 | 4 | $`1/36`$ |
| Octahedron | 4 | 6 | $`1/120`$ |
| Cube | 4 | 8 | $`1/270`$ |
| Icosahedron | 6 | 12 | $`1/2100`$ |
| Dodecahedron | 6 | 20 | $`1/6804`$ |

The library statement `Solid.comparison_placed` also covers every placement with the same pairwise scalar products.

The five solids are classical spherical designs, given by Delsarte, Goethals and Seidel. Their strengths are 2, 3, 3, 5, 5 in the order of the table, one less than the first change. The compared statement gives this change, the exact excess and the exclusion count together.

## Supporting comparisons

### Theorem 5.4 · `polygon`

Take any great circle, any starting angle and $`n\ge3`$ vertices spaced by $`2\pi/n`$. Compared with the uniform source on the circle, equally likely vertices give $`d=e=n`$, even when the tests may point outside the plane of the circle. Agreement on all shorter records is the known design property of the regular polygon, given by [Delsarte, Goethals and Seidel](https://doi.org/10.1007/BF03187604). One answer rules out at most one of the points, so exclusion takes one test per vertex. The theorem places these two facts side by side.

### Theorem 5.4 · `sphere`

For any $`N\ge3`$ distinct points on the sphere with positive weights summing to one, the comparison with uniform area gives

$$
1\le d\le N-1<N=e.
$$

A probability therefore always changes before any record excludes the finite source. Exclusion takes $`N`$ tests because one answer rules out at most one point. The bound on $`d`$ is not the best known. [Roy and Scott](https://doi.org/10.1063/1.2748617), equation (2.5), show that agreement through $`t`$ copies needs at least $`(\lfloor t/2\rfloor+1)(\lceil t/2\rceil+1)`$ points, which exceeds $`N`$ at $`t=N-1`$. For $`N\ge5`$ the resulting bound on $`d`$ is smaller than $`N-1`$. For $`N=20`$ it is $`8`$. The proof here uses instead $`N-1`$ tests at a point of greatest weight.

## Background

These two statements are classical and are not offered as contributions. The first explains the chance $`(1+h_B(X))/2`$ used for every test on the sphere. The second gives the chance of no between neighbouring vertices of the five solids. The proofs of the principal results and supporting comparisons use neither.

### Theorem 2.6 · `two_chances`

This is Jensen’s bounded midpoint theorem, stated for chords of a sphere ([Jensen](https://doi.org/10.1007/BF02418571), equation (3) and p. 189, note 1). The chord condition gives the midpoint equation on $`[0,1]`$, and the two values at the poles fix the solution.

Fix any pole $`B`$. An axially symmetric test has chance of yes $`p(X,B)=f(t)`$, with $`0\le f\le1`$ on the unit interval, $`f(0)=0`$ and $`f(1)=1`$. Suppose that choosing either endpoint of a chord with a fair coin gives the same mean chance for all chords with the same midpoint. The compared statement says that the bounds, endpoint values and equal means hold if and only if the function $`f`$ agrees with the identity throughout $`[0,1]`$. Values outside this interval are unrestricted.

In the library `FairCoin.two_chances` gives both geometric expressions for each probability,

$$
p(X,B)=\frac{AH}{AB}=\frac{AX^2}{AB^2},\qquad
1-p(X,B)=\frac{HB}{AB}=\frac{BX^2}{AB^2}.
$$

No continuity hypothesis is needed.

### Theorem 3.4 · `edge_order`

These are the classical edge lengths of the five solids. Euclid constructs and compares the edges in *Elements*, XIII.13–18.

Take the five vertex sets of Theorem 7.3. Every vertex has a nearest distinct neighbour. With the point at one end of any such edge and the test at the other, the chance of no is the squared edge length in diameters, and these chances decrease strictly down the table.

| Solid | Chance of no |
|---|---|
| Tetrahedron | $`2/3`$ |
| Octahedron | $`1/2`$ |
| Cube | $`1/3`$ |
| Icosahedron | $`(5-\sqrt5)/10`$ |
| Dodecahedron | $`(3-\sqrt5)/6`$ |

The separate library statement `Solid.Diagram.first_comparison` identifies these numbers with the fractions $`AD/AB,CB/AB,DB/AB,LB/AB,DP/AB`$ in Euclid’s construction.

## Worked example

### Example 8.3 · `hesse`

For a qutrit the pure states and the test directions are complex rays in $`\mathbb C^3`$, represented by unit vectors. The chance of yes at $`b`$ is $`|\langle b,x\rangle|^2`$, and no has the complementary probability. The uniform source chooses the ray spanned by a uniform unit vector.

Choose an orthonormal basis $`A,B,C`$ and put $`\omega=(-1+i\sqrt3)/2`$. Give equal weights to the nine Hesse rays, represented, for $`j=0,1,2`$, by

$$
\frac{B-\omega^j C}{\sqrt2},\qquad
\frac{C-\omega^j A}{\sqrt2},\qquad
\frac{A-\omega^j B}{\sqrt2}.
$$

Every record through two copies agrees with the uniform source. This is the known property of the Hesse configuration as a complex projective 2-design. The proof follows [Roy and Scott](https://doi.org/10.1063/1.2748617), Theorem 2.3 and equations (2.6)–(2.7). At any one of the nine rays the chance that both tests answer yes is $`1/6`$ for either source. With three copies the statement evaluates two particular records from known transition probabilities. The probabilities for all three to answer yes are $`1/8`$ for the nine rays and $`1/10`$ for the uniform source. At $`A,B,C`$ in order the corresponding probabilities are zero and $`1/60`$. The separate library statement `Qutrit.hesse_counts` records the consequence $`d=e=3`$.

The compared statement concerns separate binary tests and the records just named. It does not concern the best measurement on three copies.

## Outside the compared statements

### Theorem A.1 · `Qutrit.Three.sharp_rates`

The seven compared statements contain no comparison of separable and joint measurements. For the paper’s appendix on three copies the library has a separate theorem about finite families of linear forms, `Qutrit.Three.sharp_rates`. The comparison does not check it. The [source file](src/FairCoin/Sharp.lean) gives its exact statement, and its interpretation for quantum measurements is proved only in the paper.

## Scope of the formalization

The counts $`d`$ and $`e`$ concern separate binary tests. On the sphere, `First` and `Exclusion` express the two minima using `IsLeast`, and `Agree` quantifies over all lists of a given length. The empty product has probability one. A qutrit record stores the answer as well as the ray, since the complement of a rank-one projection has rank two.

For the sphere, `Law` is a real linear functional on functions of a point. The finite laws are sums of weighted evaluations. The area and arc length laws extend integration from the subspace of integrable functions. Only values on that subspace enter the probabilities. The formal argument uses normalized sphere measure and the angular parametrization of the circle.

Further results in the library include the distribution of the projected point, the parity rule for records at a single vertex at the first change, the level counts of the solids and the distribution of the squared qutrit amplitudes as the three intervals formed by two independent uniform cuts. The qubit matrix identities in `Qubit.equal_mixtures` and `Qubit.trace_chance` connect midpoint equality and the reading of a diameter with the corresponding quantum formulas.

Some arguments are given only in the paper. Among them are the passage from effects to families of linear forms, the extension to local protocols, the argument about joint measurements on qubits after Proposition 4.6, the regular tetrahedron formed by the four triangles of the Hesse pencil in Appendix A, and the comparison there after turning one triangle of rays.

## Proof outline

For the two counts $`d`$ and $`e`$, a prescribed answer excludes just one point of the sphere. Thus all the positive masses must be excluded separately, whereas deleting finitely many points costs no area or arc length (`exclusion_weighted`, `prob_pos_of_nullSingleton`). On a circle each height contributes frequencies $`\pm1`$. All nonconstant frequencies of magnitude less than $`n`$ have mean zero both around the circle and on the polygon. This gives agreement below length $`n`$ (`GreatCircle.polygon_heights`, `agree_iff_heights`).

On the sphere the reading is uniform on $`[0,1]`$ (`surface_map_yes`). In $`N-1`$ tests at a point of greatest weight, that point alone contributes at least $`1/N`$, the uniform chance of all answering yes. At least one other point of the set is not the antipode of the point tested, and it contributes strictly more than zero (`greatest_weight`).

For a transitive set of vertices (Theorem 6.4) the excess at a single vertex is a sum of squares (`vertex_sum_squares`). Each square measures the difference between two means of a product of coordinate heights, allowing unused positions. Vanishing of all these differences gives agreement for all test directions. The five coordinate sets give the level counts at each pole (`Solid.height_sum`). Taking powers then gives, for each solid, the lowest moment that differs from the sphere’s and the excess in the table (`Solid.moments`, `Solid.at_vertex`).

For a chord with endpoint readings $`s,t`$, a perpendicular to both the midpoint radius and the test axis gives a second chord with the same midpoint. Both new readings are $`(s+t)/2`$ (`horizontal_chord`). Equal means give the midpoint equation (`midpoint_chance`). Every reading is the midpoint of an endpoint and another reading. Its absolute error is therefore at most half the supremum of all errors. The supremum is zero (`test_iff`). This gives the preservation of closed dyadic intervals used in the paper (`dyadic_chance`).

For the nine rays each distinct pair has transition probability $`1/4`$ (`Qutrit.hesse_overlap`). The mean squared transition probability for two independent draws from the nine rays is $`(1+8/16)/9=1/6`$. This equals the mean over uniform pure qutrits at every fixed ray, so the squared matrix distance between the two average two-copy states vanishes (`Qutrit.hesse_two_copy`). For the three basis tests, every Hesse vector has one zero coordinate, while integrating the product of the three squared amplitudes over the triangle of probabilities, with uniform area, gives $`1/60`$ (`Qutrit.basis_haar`).

## Mathematical sources and software

Euclid’s *Elements*, XIII.13–18, gives the edge constructions and their comparison. Archimedes, *On the Sphere and Cylinder*, I.33 and I.42–43, gives the areas used in the paper. Delsarte, Goethals and Seidel describe the regular polygons and solids as [spherical designs](https://doi.org/10.1007/BF03187604), Definition 5.1 and Examples 5.7–5.8 and 5.14–5.16. For agreement on copies of one state see [Ambainis and Emerson](https://doi.org/10.1109/CCC.2007.26), Definition 1 and Theorem 5.

The qubit coordinates follow [Masanes and Müller](https://doi.org/10.1088/1367-2630/13/6/063001), equations (15) and (38)–(39). For the projective design criterion see [Roy and Scott](https://doi.org/10.1063/1.2748617), Theorem 2.3 and equations (2.2)–(2.3) and (2.5)–(2.7). For the distribution of squared amplitudes see [Życzkowski and Sommers](https://doi.org/10.1088/0305-4470/34/35/335), Appendix, equation (A5) and the following paragraph. The Hesse coordinates use the shifts and phases of [Zhu](https://doi.org/10.1016/j.aop.2015.08.005), equations (2) and (8). For the orthogonality of the rays to the basis see [Bengtsson, Blanchfield and Cabello](https://doi.org/10.1016/j.physleta.2011.12.011).

The step from the midpoint equation to Theorem 2.6 is Jensen’s bounded midpoint theorem on the diameter ([Jensen](https://doi.org/10.1007/BF02418571), equation (3) and p. 189, note 1). For a uniform orbit of a finite unitary group, [Mohammadpour and Waldron](https://arxiv.org/abs/1912.07151v1), (2.3)–(2.5) and (4.13), give the reduction to one vertex used in Theorem 6.4. For the excess as a sum of squares see also [Womersley](https://doi.org/10.1007/978-3-319-72456-0_57), § 2, Example 2.

Exclusion here is one-sided unambiguous discrimination by separate tests, as in the criterion of [Chefles](https://doi.org/10.1103/PhysRevA.69.050307), (1)–(2), the theorem and (11). [Bandyopadhyay, Jain, Oppenheim and Perry](https://doi.org/10.1103/PhysRevA.89.022336), §§ II and VII.A, treat the related notions of unambiguous and conclusive exclusion.

For Theorem A.1, outside the compared statements, the cubics vanishing on the nine rays form the Hesse pencil, described by [Artebani and Dolgachev](https://doi.org/10.4171/LEM/55-3-3), § 2. The optimal joint test follows the support condition of [Rudolph, Spekkens and Turner](https://doi.org/10.1103/PhysRevA.68.010301), § III.A. For its uniform mean $`1/5`$ see [Fan and Luan](https://arxiv.org/abs/2610.14758v1), Proposition 5.8 and equation (5.12) at $`n=1`$.

The proofs use Mathlib directly, including `Measure.toSphere` for surface area, `LinearMap.exists_extend` for the integration functional and `Fintype.prod_sum` for the sum of squares. No external proof source was copied or adapted. [Third-party notices](THIRD_PARTY_NOTICES.md) give the revision and licence of every Lake dependency.

The author’s other packages registered at Palomar, a registry of Lean packages, are also AI-generated. They are listed for context. This package imports none of them and reuses no code from them.

| Package | Palomar registration |
|---|---|
| [albert-frame-triple-invariants](https://github.com/macgregor-sudo/albert-frame-triple-invariants/tree/dd06ef5d423a0e4a5d814d2c221e999b98887ee1) | [PALOMAR-2026-09-13-000001, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-09-13-000001&version=1) |
| [compact-albert-recognition](https://github.com/macgregor-sudo/compact-albert-recognition/tree/40d3b344180d9ddb78aaa2876873377c1e631515) | [PALOMAR-2026-10-16-000013, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-16-000013&version=1) |
| [tight-39-code](https://github.com/macgregor-sudo/tight-39-code/tree/46f01c135aacea9003435e7f1dc99b4a69568e83) | [PALOMAR-2026-10-29-000034, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-29-000034&version=1) |
| [cartan-cubic-planes](https://github.com/macgregor-sudo/cartan-cubic-planes/tree/38a79db212924d3f85f38d86277330d833f8c83f) | [PALOMAR-2026-11-27-000073, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000073&version=1) |
| [albert-sequential-measurements](https://github.com/macgregor-sudo/albert-sequential-measurements/tree/4bdf2176b66678627869e7e2af8654bfb4d18685) | [PALOMAR-2026-11-27-000005, version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000005&version=2) |
| [quaternionic-mub-bound](https://github.com/macgregor-sudo/quaternionic-mub-bound/tree/12f6e508223a02fe465e4fb7f0c8e454daf720f3) | [PALOMAR-2026-12-10-000057, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-10-000057&version=1) |
| [finite-quantum-memory](https://github.com/macgregor-sudo/finite-quantum-memory/tree/cfa30b0baf15776a75eb6007e1189391b1891b56) | [PALOMAR-2026-12-11-000005, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-11-000005&version=1) |
| [projective-face-lattices](https://github.com/macgregor-sudo/projective-face-lattices/tree/d78acdbe78c750816e90d13c31c9cdddbb366f3d) | [PALOMAR-2026-12-18-000165, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000165&version=1) |
| [cartan-cubic-rigidity](https://github.com/macgregor-sudo/cartan-cubic-rigidity/tree/1c921b988e92d1661df6d328449ff43a8aab879d) | [PALOMAR-2026-12-20-000130, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000130&version=1) |
| [entangled-quantum-loops](https://github.com/macgregor-sudo/entangled-quantum-loops/tree/81731d98337fcb01dcb1898badad871b6e1f6fcd) | [PALOMAR-2026-12-23-000118, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000118&version=1) |

## Lean verification and licence

The first public commit, [`e0b0f0aabc3c775ee225d7fcc45274f7421027ab`](https://github.com/macgregor-sudo/euclid-and-the-fair-coin/tree/e0b0f0aabc3c775ee225d7fcc45274f7421027ab), has version number 1.0.0 and was written for version 1 of the paper. On 21 December 2026 the registry’s verification workflow, run in this repository as a check and not as a registration, [built it and accepted the seven solution declarations](https://github.com/macgregor-sudo/euclid-and-the-fair-coin/actions/runs/50816112808). An axiom check of the same Lean files, made before that commit, covered the declarations in all 35 rows of the coverage table and found only the three axioms named below.

Version 1.0.1 follows version 3 of the paper. In the Lean files it changes only comments. The comparator’s configuration, the toolchain and the pinned dependencies are the same. The results above are for the first commit, and no separate build of version 1.0.1 is reported here. The registry’s own check builds the commit submitted to it.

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

Only `propext`, `Quot.sound` and `Classical.choice` are permitted. The [Palomar workflow](.github/workflows/palomar.yml) pins the verifier that prepares the protected configuration (its own copy of the comparator’s configuration file) and exports the statements and the solution separately. Given those three files, the comparison step is

```sh
lake comparator --config protected.json --challenge-from-export challenge.export --solution-from-export solution.export
```

The original Lean code is licensed under [Apache-2.0](LICENSE). The [software citation](CITATION.cff) gives the author’s [ORCID](https://orcid.org/0009-0003-1734-8054).

Except for attributed third-party material, all text and code is AI-generated. Robert R. MacGregor directed the work. No line-by-line human review of the Lean code is claimed. The paper’s AI Statement says of its content, with two named exceptions, that it “was generated by AI and has not been understood without AI interpretation”.
