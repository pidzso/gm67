# GM67: Lean files

Explicit plane rollers: eleven rolling certificates for eight solids (three of them chiral, both hands) on explicit periodic edge-to-edge tilings by regular polygons, checked in a combinatorial model of the solid, the tiling and the roll. The column Paper names the statement of the paper.

## Files

- `J45.lean`, `J46.lean`, `SnubCube.lean`, `J55.lean`, `J49.lean`, `J36.lean`, `J35.lean`, `J18.lean`: one file per solid, all written by `gen/generate.py`. The first part (definitions and general lemmas, by hand) is the same text in all eight files.
- `gen/prelude.lean`: the common part, by hand. `gen/neg.lean`: the part on "no plane roller", by hand, used in `J35.lean` and `J36.lean`.
- `gen/tilings.txt`: the tilings as tile lists in exact coordinates, one line each: the tilings of `tilings/theorem_A_tilings.txt`, with T47b its line snub_cube and T47a the mirror image.
- `gen/model.py`: builds the solids from coordinates, checks the tile lists in exact integers, builds the rolling graph. `gen/generate.py`: the certificates and the Lean files. `gen/mutate.py`: the mutation tests.

Each file imports Mathlib only and compiles on its own.

## The central definition

- "Solid": `Solid`, a list of faces. The edges of a face are numbered counterclockwise as seen from outside; `adj[f][i] = (g, j)` says that edge i of face f is edge j of face g.
- "Periodic tiling": `Tiling`, a list of tile classes. The edges of a tile are numbered counterclockwise as seen from above; `adj[t][i] = (u, j, x, y)` says that beyond edge i of the tile (t, v) lies the tile (u, v + (x, y)), and the common edge is its edge j. The tiles of the plane are the pairs (class, offset in Z x Z).
- "A solid stands with one face exactly on a tile": `Placement` (tile class, offset, face, rot) with `Fits`: face and tile exist and have the same number of sides. `rot` is the edge of the face that lies on edge 0 of the tile.
- "The orientation is the physical one": the face on the floor has its outer side down, so from above it is seen from inside and its edges run clockwise. Hence edge i of the tile carries edge rot - i of the face (`Placement.faceEdge`). With plus in place of minus one would roll the mirror image of the solid.
- "Roll over an edge": `rollOver`. The face g across the face edge comes down on the tile u across the tile edge, and the common edge stays where it is: edge j' of g lies on edge j of u, so the new rot is j' + j modulo the number of sides of g.
- "A roll is valid when the next face lands exactly on the neighbouring tile": `Roll`, both placements satisfy `Fits`. All polygons are regular with the same edge length and share an edge, so equal numbers of sides mean equal polygons.
- "Plane roller: some start reaches every tile of the plane": `PlaneRoller S T`, there is a placement p such that for every tile class t and every offset v in Z x Z a placement on the tile (t, v) is reached from p by finitely many valid rolls. Every translate of every class is asked for, not only every class.
- "Hand": `Solid.mirror` is the same solid seen in a mirror.

Two further predicates tie the data to the geometry.

- `Tiling.Valid`: every tile is an n-gon with 3 <= n and n a divisor of 360; the edges are glued in pairs, with opposite offsets; round every vertex the tiles close up for the first time with total offset 0 and with angle sum exactly 360 degrees.
- `Solid.Valid`: the edges are glued in pairs; round every vertex the faces close up with angle sum below 360 degrees; vertices + faces = edges + 2.

## The proof

`planeRoller_of_loops` (by hand, for every solid and tiling): reachability is invariant under translations (`reach_shift`), closed walks can be repeated (`reach_zsmul`); so if closed walks from the start have the translations g, -g, h, -h, and every tile class is reached at offsets in every class modulo the lattice spanned by g and h, the solid is a plane roller. The lattice need not be all of Z x Z. `planeRoller_of_check` turns this into a computation on a certificate `Cert` (a start, four closed walks, one walk through all the classes), which `decide +kernel` evaluates.

`not_planeRoller_of_missedB`: a table gives for every tile class, face and rotation a tile class; if the table is constant along valid rolls and never names the class of the tile itself, no start reaches every tile class.

## Theorems

In every file: `planeRoller_of_check` (above), and `valid_X` for each solid and tiling X of the file.

| Lean name | Paper | Meaning |
|---|---|---|
| `planeRoller_J45` (J45.lean) | Theorem A | J45 and its mirror image are plane rollers on T17 (17 tiles per cell: 12 triangles, 5 squares) |
| `planeRoller_J46` (J46.lean) | Theorem A | J46 and its mirror image are plane rollers on T17 |
| `planeRoller_snubCube` (SnubCube.lean) | Theorem A | the hand `snubCube` is a plane roller on T47b, the other hand on T47a (47 tiles each: 38 triangles, 9 squares) |
| `planeRoller_J55` (J55.lean) | Theorem A | J55 is a plane roller on T29 (14 triangles, 12 squares, 3 hexagons) |
| `planeRoller_J49` (J49.lean) | Theorem A | J49 is a plane roller on T69 (48 triangles, 21 squares) |
| `planeRoller_J36` (J36.lean) | Theorem A | J36 is a plane roller on T87 (56 triangles, 31 squares) |
| `not_planeRoller_J35_T87` (J36.lean) | Theorem A | J35 is no plane roller on T87 |
| `planeRoller_J35` (J35.lean) | Theorem A | J35 is a plane roller on T132 (78 triangles, 54 squares) |
| `not_planeRoller_J36_T132` (J35.lean) | Theorem A | J36 is no plane roller on T132 |
| `planeRoller_J18` (J18.lean) | Theorem A | J18 is a plane roller on T347 (192 triangles, 135 squares, 20 hexagons) |
| `J45m_eq`, `J46m_eq`, `snubCubem_eq` | Theorem A | the second solid of the file is the mirror image of the first |

T47a is prod(6,3) and T47b is prod(3,6).

Hands: `snubCube` has the vertices (up to scale) that are the even permutations of (+-1, +-1/t, +-t) with an even number of minus signs and the odd permutations with an odd number of minus signs, t^3 = t^2 + t + 1. `J45` and `J46` (n = 4, 5) consist of the lower 2n-gon with vertices at the angles k pi/n, the upper one at the angles k pi/n + pi/(2n), and cupolas whose n-gon edges lie parallel to the edges from vertex 0 to vertex 1, from 2 to 3, and so on, of the 2n-gon below or above them. The coordinates are in `gen/model.py`.

No theorem has a hypothesis.

## Not formalized

- That the face structure is that of the named solid. It is computed from coordinates in floating point (`gen/model.py`: convex hull, unit edges, regular faces). `Solid.Valid` proves that the faces glue to a sphere with convex vertices.
- That the tiling structure is that of an edge-to-edge tiling of the plane by regular polygons, namely of the tile list in `gen/tilings.txt`. The tile lists are checked in exact integers by `gen/model.py`, outside Lean. `Tiling.Valid` proves in Lean that the tiles glue to a flat surface; the step from there to the plane (the universal cover of a complete flat surface is the plane) is not in Lean.
- That the combinatorial roll is the geometric one.
- The numbers of vertices per cell and the vertex types of T347 (Section 3.1 of the paper), and that J45, J46 and the snub cube are chiral.

## Versions and re-check

Lean 4.36.0, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In a Lake project with these versions copy the folder to `R/gm67` and run from the project root `lake env lean R/gm67/J45.lean`, and so on. A file passes if the exit status is 0 and the output consists of the following lines `'GM67.<name>' depends on axioms: [...]`, one for each name and in this order, and nothing else.

| File | Expected output: names, in order |
|---|---|
| `J18.lean` | `planeRoller_of_check`, `valid_J18`, `valid_T347`, `planeRoller_J18` |
| `J35.lean` | `planeRoller_of_check`, `not_planeRoller_of_missedB`, `valid_J35`, `valid_J36`, `valid_T132`, `planeRoller_J35`, `not_planeRoller_J36_T132` |
| `J36.lean` | `planeRoller_of_check`, `not_planeRoller_of_missedB`, `valid_J36`, `valid_J35`, `valid_T87`, `planeRoller_J36`, `not_planeRoller_J35_T87` |
| `J45.lean` | `planeRoller_of_check`, `valid_J45`, `valid_J45m`, `J45m_eq`, `valid_T17`, `planeRoller_J45` |
| `J46.lean` | `planeRoller_of_check`, `valid_J46`, `valid_J46m`, `J46m_eq`, `valid_T17`, `planeRoller_J46` |
| `J49.lean` | `planeRoller_of_check`, `valid_J49`, `valid_T69`, `planeRoller_J49` |
| `J55.lean` | `planeRoller_of_check`, `valid_J55`, `valid_T29`, `planeRoller_J55` |
| `SnubCube.lean` | `planeRoller_of_check`, `valid_snubCube`, `valid_snubCubem`, `snubCubem_eq`, `valid_T47a`, `valid_T47b`, `planeRoller_snubCube` |

The axioms are `[propext, Classical.choice, Quot.sound]` for the names that begin with `planeRoller_`, `[propext]` for `J45m_eq`, `J46m_eq` and `snubCubem_eq`, and `[propext, Quot.sound]` for all others.

To write the files again: `python R/gm67/gen/generate.py`. It prints one line for each solid on a tiling, among them `J18 J18 T347 start (0, 0, 0) lattice (1, 0, 1) loops [66, 66, 58, 58] tour 1019` and `J36 J35 T87 no roller, missed classes named [6, 11]`, and the eight files come out unchanged. Mutation tests: `python R/gm67/gen/mutate.py`.

Run times (laptop, low priority, one compile at a time, other programs running): J45 73 s, J46 76 s, SnubCube 105 s, J55 73 s, J49 81 s, J36 143 s, J35 169 s, J18 223 s.

Mutation tests: 16 changed copies, two per file, all refused: `mutate.py` prints for each of them a line such as `J55_A: exit 1, 2 errors, 55 s; broken: valid_T29, planeRoller_J55; unaffected: planeRoller_of_check, valid_J55`, where the time varies. A wrong offset in the tiling breaks `valid_T...` in every file (in J49 only that theorem, since the certificate does not roll over the changed edge); a wrong roll in a closed walk breaks `planeRoller_...`; a wrong entry in the table of missed classes breaks `not_planeRoller_...`.
