# The Thomson problem for 26 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=26$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, and
where it lies: it consists of thirteen pairs of points, the two points of each pair are exchanged by
the rotation by $\pi$ about a common axis, and it is determined by twenty-five numbers, which are the
only numbers in a box of side length $10^{-8}$ for which the twenty-six points are in equilibrium.

The shape of the minimizer is as follows. Its symmetry group has only two elements, the identity and
the half-turn about an axis. The half-turn fixes none of the points and exchanges them in thirteen
pairs. As the group contains no reflection, the minimizer is chiral: its mirror image, which has the
same energy, does not arise from it by a rotation. The points are the vertices of a convex polyhedron
with 72 edges and 48 faces, all of them triangles. The axis passes through the midpoints of two edges.
Twelve of the points have five neighbours, the other fourteen have six.

That the half-turn is a symmetry is part of the theorem. That there is no other one, and the edges and
the faces, were computed from the twenty-five numbers of the theorem. They are not part of the theorem.

![The minimizer for 26 points on the unit sphere, rotating about its axis of symmetry.](Visualization/thomson-26-minimizer.svg)

The picture shows this polyhedron.

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{25})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 25}\frac{1}{\lVert y_i-y_j\rVert}.
```

For twenty-five real numbers $t=(t_0,\ldots,t_{24})$ let $X(t)=(x_0,\ldots,x_{25})$ be the following
twenty-six points of $S^2$. Each point is given by its direction: the point is the vector of the table
divided by its length.

| Points | Directions | Points | Directions |
| --- | --- | --- | --- |
| $x_0,x_1$ | $(t_0,1,t_1)$, $(-t_0,-1,t_1)$ | $x_{14},x_{15}$ | $(t_{13},t_{14},-1)$, $(-t_{13},-t_{14},-1)$ |
| $x_2,x_3$ | $(t_2,t_3,-1)$, $(-t_2,-t_3,-1)$ | $x_{16},x_{17}$ | $(1,t_{15},t_{16})$, $(-1,-t_{15},t_{16})$ |
| $x_4,x_5$ | $(t_4,1,t_5)$, $(-t_4,-1,t_5)$ | $x_{18},x_{19}$ | $(-1,t_{17},t_{18})$, $(1,-t_{17},t_{18})$ |
| $x_6,x_7$ | $(-1,t_6,t_7)$, $(1,-t_6,t_7)$ | $x_{20},x_{21}$ | $(t_{19},t_{20},1)$, $(-t_{19},-t_{20},1)$ |
| $x_8,x_9$ | $(t_8,-1,t_9)$, $(-t_8,1,t_9)$ | $x_{22},x_{23}$ | $(t_{21},t_{22},1)$, $(-t_{21},-t_{22},1)$ |
| $x_{10},x_{11}$ | $(1,0,t_{10})$, $(-1,0,t_{10})$ | $x_{24},x_{25}$ | $(-1,t_{23},t_{24})$, $(1,-t_{23},t_{24})$ |
| $x_{12},x_{13}$ | $(1,t_{11},t_{12})$, $(-1,-t_{11},t_{12})$ | | |

The two directions of a pair are $(x,y,z)$ and $(-x,-y,z)$. So the half-turn
$(x,y,z)\mapsto(-x,-y,z)$, the rotation by $\pi$ about the third coordinate axis, exchanges the two
points of each pair and maps the set $\lbrace x_0,\ldots,x_{25}\rbrace$ onto itself. In each direction
one coordinate is $1$ or $-1$, because only the direction matters. A rotation about the third axis does
not change the energy; it is used to make the second coordinate of $x_{10}$ zero.

A configuration $Y$ is *in equilibrium* if at every point the component of the Coulomb force in the
tangent plane of the sphere vanishes:

```math
\sum_{j\ne i}\frac{y_j-\langle y_i,y_j\rangle\,y_i}{\lVert y_i-y_j\rVert^3}=0
\qquad(0\le i\le 25).
```

These are the equations for the critical points of the energy. Let $q_0,\ldots,q_{24}$ be the following
numbers.

```text
t₀  0 =  0.43698900      t₀  9 =  0.21120842      t₀ 17 =  0.89279646
t₀  1 =  0.23353037      t₀ 10 =  0.09527467      t₀ 18 = -0.31999080
t₀  2 =  0.33443062      t₀ 11 =  0.84946473      t₀ 19 =  0.01582859
t₀  3 =  0.33966581      t₀ 12 = -0.42690715      t₀ 20 =  0.79099609
t₀  4 =  0.05478260      t₀ 13 =  0.41944098      t₀ 21 =  0.38295291
t₀  5 = -0.51357099      t₀ 14 = -0.54197188      t₀ 22 = -0.01687940
t₀  6 =  0.01818933      t₀ 15 =  0.56506553      t₀ 23 =  0.64868571
t₀  7 = -0.68867439      t₀ 16 =  0.74446256      t₀ 24 =  0.74530003
t₀  8 =  0.31671355
```

The number $q_k$ is `t₀ k`.

## Formalized theorem

**Theorem.** There exist real numbers $t=(t_0,\ldots,t_{24})$ such that the configuration $X=X(t)$ has
the following properties:

1. The point $t$ is the only point of the box

   ```math
   q_k\le t_k\le q_k+10^{-8}\qquad(0\le k\le 24)
   ```

   for which the twenty-six points $X(t)$ are in equilibrium.
2. The half-turn about the third coordinate axis maps the set of the points of $X$ onto itself.
3. The energy of $X$ satisfies

   ```math
   265.1333263173565392335715\le E(X)\le 265.1333263173565392335716.
   ```
4. $X$ consists of 26 distinct points of $S^2$. Every configuration $Y$ of 26 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.

The first property determines $t$. By the last property every minimizer arises from $X$ by an
orthogonal transformation and a relabelling, so it is also symmetric with respect to a half-turn. The
theorem does not say that the half-turn is the only symmetry of $X$.

`thomson_26_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_26_points :
    ∃ t : Fin 25 → ℝ,
      (∀ s, IsReferencePoint s ↔ s = t) ∧
      (∀ i, ∃ j, X t j = halfTurn (X t i)) ∧
      (265.1333263173565392335715 ≤ E (X t) ∧ E (X t) ≤ 265.1333263173565392335716) ∧
      IsUniqueMinimizer (X t)
```

The configuration `X t` is the table above, `halfTurn` is the map $(x,y,z)\mapsto(-x,-y,z)$, and `E` is
the energy. The first and the last property use the following definitions of the same file. Here `t₀ k`
is the number $q_k$, `inner ℝ u v` is the inner product, `•` is the multiplication of a vector by a
number, and `Congruent Y Z` says that `Y` arises from `Z` by an orthogonal transformation and a
relabelling. In the sum over `j` the term with `j = i` is zero. Lean numbers the points from 0 to 25, as
above.

```lean
def IsConfiguration (Y : Fin 26 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

def IsUniqueMinimizer (Z : Fin 26 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

def IsEquilibrium (Y : Fin 26 → Point) : Prop :=
  ∀ i, ∑ j, (1 / ‖Y i - Y j‖ ^ 3) • (Y j - inner ℝ (Y i) (Y j) • Y i) = 0

def IsReferencePoint (t : Fin 25 → ℝ) : Prop :=
  (∀ k, t₀ k ≤ t k ∧ t k ≤ t₀ k + 1 / 10 ^ 8) ∧ IsEquilibrium (X t)
```

<table><tr><td>

**Dependencies:** The proof of `thomson_26_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

[AnalyticArguments](AnalyticArguments) contains the mathematical proof.

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The lemmas before the
  theorem translate the definitions of the statement into those of the library `T26`, which numbers the
  points in another order.
- [LeanCode/T26/Join26/Final.lean](LeanCode/T26/Join26/Final.lean): the end of the proof.
  `T26.thomson26` is the theorem in the notation of the library; its statement `Thomson26.Statement` is
  in [LeanCode/T26/Signed26/Showcase.lean](LeanCode/T26/Signed26/Showcase.lean).
- [LeanCode/T26/Join26/Parts.lean](LeanCode/T26/Join26/Parts.lean): the parts of the proof put together.
  `T26.thomson26_parts` derives the theorem from the certificates of the triangulations that the search
  leaves.
- [LeanCode/T26/Net/Main.lean](LeanCode/T26/Net/Main.lean) and
  [LeanCode/T26/N26/Net.lean](LeanCode/T26/N26/Net.lean): the comparison with $X$. A critical point
  whose energy is at most $E(X)$, and whose inner products are close to those of one of three explicit
  configurations, is congruent to $X$.
- [LeanCode/T26/BoxWhole.lean](LeanCode/T26/BoxWhole.lean)
  and [LeanCode/T26/Maps26/Keys.lean](LeanCode/T26/Maps26/Keys.lean): the last 1,267 triangulations and
  the 8,384 certificates for their boxes of edge lengths.
- [LeanCode/T26/Geometry26.lean](LeanCode/T26/Geometry26.lean): the convex hull of a minimizer.
  `T26.Bounds26` collects the statements on the distances and on the triangulation that the rest of the
  proof uses.
- [LeanCode/T26/R6/Classes.lean](LeanCode/T26/R6/Classes.lean) and
  [LeanCode/T26/R6/Assembly.lean](LeanCode/T26/R6/Assembly.lean): the classes of triangulations and what
  the energy bounds give for a single minimizer.
- [LeanCode/T26/Minimizer.lean](LeanCode/T26/Minimizer.lean) and
  [LeanCode/T26/Stationary.lean](LeanCode/T26/Stationary.lean): existence of a minimizer
  (`T26.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T26.stationary_of_minimizes`).
- [LeanCode/T26/Signed26/OrbitRoot.lean](LeanCode/T26/Signed26/OrbitRoot.lean) and
  [LeanCode/T26/Signed26/OrbitValues.lean](LeanCode/T26/Signed26/OrbitValues.lean): the twenty-five
  numbers. There is exactly one equilibrium in the box (`Signed26.Orbit.exists_unique_reference`), and
  its numbers are known up to $10^{-29}$ (`Signed26.Orbit.reference_near`).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: the library `T26` with the definitions, the soundness theorems of the checkers and the analytic arguments, and the reader of the stored numbers (`T26Reader`). |
| [Certificates](Certificates) | The description of the data of the certificates, the SHA-256 of all archives, and the program that unpacks the data. The data are 67,023 further modules of the library `T26` and their number files. They are stored in 20 compressed archives (11,326 MB), the files of the release `certificates` of this repository. |
| [Visualization](Visualization) | The animation above, an SVG file of 225 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.1 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.1. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To fetch and unpack the certificates and to compile both
showcase files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. `Certificates/unpack.py` needs Python 3 with
xz support and the archives of the release `certificates` (11,326 MB). It downloads them with
the GitHub command line program `gh` (sign in once with `gh auth login`). Without `gh`, download the
files of the release in a browser into the folder `Certificates/archives`, or into another folder
that is then named with `--from FOLDER`. The program compares every archive with its SHA-256 before
it unpacks anything. The unpacked data need 47,594 MB of disk space and the `.lake` directory,
without Mathlib, at least 60 GB.

`lake build` compiles 68,704 modules of this repository and the two showcase files on top of
Mathlib, in about 145 hours of CPU time. `LEAN_NUM_THREADS` is the number of threads of Lake,
so at most that many modules are compiled at a time. Some modules, for example `T26.Sectors260`,
need 12 GB of memory, and the last modules of the proof map about 23 GB of compiled files.

State of the checks: a clean build of this folder with `lake build` and Lean 4.33.1 ended on
1 January 2027 without an error. It compiled all 68,704 modules and the two showcase files; the running
times of the Lean processes add up to 250 hours on a machine that was busy with other work. After the build
Lake confirmed from the digests of all files that everything is up to date, the statement in `Showcase.lean`
was proved once more from the compiled proof, with the three axioms `propext`, `Classical.choice` and
`Quot.sound` and no others, and the declarations of 723 modules, among them 198 boxes drawn at random after
the end of the build, were checked a second time by the kernel.
