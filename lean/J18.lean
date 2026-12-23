import Mathlib

/-!
Rolling a regular-faced convex solid over a periodic edge-to-edge tiling by regular polygons: combinatorial model.

* `Solid`: the faces are numbered, the edges of a face are numbered counterclockwise as seen from OUTSIDE the solid;
  `adj[f][i] = (g, j)` says that edge `i` of face `f` is edge `j` of face `g`.
* `Tiling`: the tile classes are numbered, the edges of a tile are numbered counterclockwise as seen from ABOVE;
  `adj[t][i] = (u, j, x, y)` says that beyond edge `i` of the tile `(t, v)` lies the tile `(u, v + (x, y))`, and
  the common edge is edge `j` of that tile. The tiles of the plane are the pairs (class, offset in `ℤ × ℤ`).
* `Placement`: face `face` lies on the tile `(tile, offset)`, and edge `rot` of the face lies on edge `0` of the tile.
  The face on the floor is seen from above through the solid, that is from inside, so its edges run clockwise:
  edge `i` of the tile carries edge `rot - i` of the face.
-/

namespace GM67

/-- Face structure of a solid. -/
structure Solid where
  adj : List (List (ℕ × ℕ))
  deriving DecidableEq

/-- Tile structure of a periodic tiling. -/
structure Tiling where
  adj : List (List (ℕ × ℕ × ℤ × ℤ))

namespace Solid
variable (S : Solid)
/-- number of faces -/
def count : ℕ := S.adj.length
/-- number of sides of a face -/
def sides (f : ℕ) : ℕ := (S.adj.getD f []).length
/-- the face and its edge across edge `i` of face `f` -/
def across (f i : ℕ) : ℕ × ℕ := (S.adj.getD f []).getD i (0, 0)
/-- The other hand: the same faces seen in a mirror, edge `i` of an `n`-gon becomes edge `n - 1 - i`. -/
def mirror : Solid :=
  ⟨S.adj.map fun l => (l.map fun e => (e.1, S.sides e.1 - 1 - e.2)).reverse⟩
/-- A corner `(f, i)` is the start point of edge `i` in face `f`; the next corner at the same vertex. -/
def next (c : ℕ × ℕ) : ℕ × ℕ :=
  ((S.across c.1 c.2).1, ((S.across c.1 c.2).2 + 1) % S.sides (S.across c.1 c.2).1)
end Solid

namespace Tiling
variable (T : Tiling)
/-- number of tile classes (tiles per cell) -/
def count : ℕ := T.adj.length
/-- number of sides of a tile -/
def sides (t : ℕ) : ℕ := (T.adj.getD t []).length
/-- the tile class, its edge and the offset across edge `i` of tile class `t` -/
def across (t i : ℕ) : ℕ × ℕ × ℤ × ℤ := (T.adj.getD t []).getD i (0, 0, 0, 0)
/-- Next corner at the same vertex, with the offset of the tile. -/
def next (c : (ℕ × ℕ) × ℤ × ℤ) : (ℕ × ℕ) × ℤ × ℤ :=
  let a := T.across c.1.1 c.1.2
  ((a.1, (a.2.1 + 1) % T.sides a.1), c.2.1 + a.2.2.1, c.2.2 + a.2.2.2)
end Tiling

/-- Interior angle of the regular `n`-gon in degrees (used only when `n` divides 360). -/
def angle (n : ℕ) : ℕ := 180 - 360 / n

/-- Edge `i` of face `f` is glued to another edge that exists, and that edge is glued back to it. -/
def Solid.EdgeOK (S : Solid) (f i : ℕ) : Prop :=
  (S.across f i).1 < S.count ∧ (S.across f i).2 < S.sides (S.across f i).1 ∧ S.across f i ≠ (f, i) ∧
    S.across (S.across f i).1 (S.across f i).2 = (f, i)

/-- Round the vertex at the corner `(f, i)` the corners close up for the first time after `k` steps, with angle sum
below 360 degrees. -/
def Solid.VertexOK (S : Solid) (f i k : ℕ) : Prop :=
  0 < k ∧ S.next^[k] (f, i) = (f, i) ∧ (∀ j < k, 0 < j → S.next^[j] (f, i) ≠ (f, i)) ∧
    ((List.range k).map fun j => angle (S.sides (S.next^[j] (f, i)).1)).sum < 360

/-- The corner `(f, i)` is the least one (lexicographic order) at its vertex, for vertices with fewer than 6 faces. -/
def Solid.LeastCorner (S : Solid) (f i : ℕ) : Prop :=
  ∀ j < 6, f < (S.next^[j] (f, i)).1 ∨ (f = (S.next^[j] (f, i)).1 ∧ i ≤ (S.next^[j] (f, i)).2)

instance (S : Solid) (f i : ℕ) : Decidable (S.EdgeOK f i) := by unfold Solid.EdgeOK; infer_instance
instance (S : Solid) (f i k : ℕ) : Decidable (S.VertexOK f i k) := by unfold Solid.VertexOK; infer_instance
instance (S : Solid) (f i : ℕ) : Decidable (S.LeastCorner f i) := by unfold Solid.LeastCorner; infer_instance

/-- number of vertices: a vertex is counted at its least corner -/
def Solid.vertices (S : Solid) : ℕ :=
  ((List.range S.count).map fun f => ((List.range (S.sides f)).filter fun i => decide (S.LeastCorner f i)).length).sum

/-- The faces glue to a sphere with convex vertices: every face is an `n`-gon with `3 ≤ n ∣ 360`; the edges are glued
in pairs; round every vertex the corners close up after fewer than 6 steps with angle sum below 360 degrees; and
vertices + faces = edges + 2 (written doubled, since the numbers of sides add up to twice the number of edges). -/
def Solid.Valid (S : Solid) : Prop :=
  (∀ f < S.count, 3 ≤ S.sides f ∧ 360 % S.sides f = 0) ∧
  (∀ f < S.count, ∀ i < S.sides f, S.EdgeOK f i) ∧
  (∀ f < S.count, ∀ i < S.sides f, ∃ k < 6, S.VertexOK f i k) ∧
  2 * S.vertices + 2 * S.count = ((List.range S.count).map S.sides).sum + 4

/-- Edge `i` of tile class `t` is glued to another edge that exists, and that edge is glued back with the opposite
offset. -/
def Tiling.EdgeOK (T : Tiling) (t i : ℕ) : Prop :=
  let a := T.across t i
  a.1 < T.count ∧ a.2.1 < T.sides a.1 ∧ (a.1, a.2.1) ≠ (t, i) ∧ T.across a.1 a.2.1 = (t, i, -a.2.2.1, -a.2.2.2)

/-- Round the vertex at the corner `(t, i)` the corners close up for the first time after `k` steps, with total offset
0 and angle sum exactly 360 degrees. -/
def Tiling.VertexOK (T : Tiling) (t i k : ℕ) : Prop :=
  0 < k ∧ T.next^[k] ((t, i), 0, 0) = ((t, i), 0, 0) ∧
    (∀ j < k, 0 < j → (T.next^[j] ((t, i), 0, 0)).1 ≠ (t, i)) ∧
    ((List.range k).map fun j => angle (T.sides (T.next^[j] ((t, i), 0, 0)).1.1)).sum = 360

instance (T : Tiling) (t i : ℕ) : Decidable (T.EdgeOK t i) := by unfold Tiling.EdgeOK; infer_instance
instance (T : Tiling) (t i k : ℕ) : Decidable (T.VertexOK t i k) := by unfold Tiling.VertexOK; infer_instance

/-- The tiles glue to a flat surface: every tile is an `n`-gon with `3 ≤ n ∣ 360`; the edges are glued in pairs with
opposite offsets; round every vertex the tiles close up, with total offset 0 and angle sum exactly 360 degrees. -/
def Tiling.Valid (T : Tiling) : Prop :=
  (∀ t < T.count, 3 ≤ T.sides t ∧ 360 % T.sides t = 0) ∧
  (∀ t < T.count, ∀ i < T.sides t, T.EdgeOK t i) ∧
  (∀ t < T.count, ∀ i < T.sides t, ∃ k < 7, T.VertexOK t i k)

instance (S : Solid) : Decidable S.Valid := by unfold Solid.Valid; infer_instance
instance (T : Tiling) : Decidable T.Valid := by unfold Tiling.Valid; infer_instance

/-- The solid stands with `face` on the tile `(tile, offset)`, edge `rot` of the face on edge `0` of the tile. -/
structure Placement where
  tile : ℕ
  offset : ℤ × ℤ
  face : ℕ
  rot : ℕ

/-- The face lands exactly on the tile: tile and face exist and have the same number of sides. -/
def Fits (S : Solid) (T : Tiling) (p : Placement) : Prop :=
  p.tile < T.count ∧ p.face < S.count ∧ p.rot < S.sides p.face ∧ S.sides p.face = T.sides p.tile

/-- The edge of the face that lies on edge `i` of the tile. -/
def Placement.faceEdge (S : Solid) (p : Placement) (i : ℕ) : ℕ :=
  (p.rot + S.sides p.face - i) % S.sides p.face

/-- The position after the roll over edge `i` of the tile: the face across the edge comes down on the tile across the
edge, and the common edge stays where it is. -/
def rollOver (S : Solid) (T : Tiling) (p : Placement) (i : ℕ) : Placement :=
  let a := T.across p.tile i
  let b := S.across p.face (p.faceEdge S i)
  ⟨a.1, (p.offset.1 + a.2.2.1, p.offset.2 + a.2.2.2), b.1, (b.2 + a.2.1) % S.sides b.1⟩

/-- A valid roll. -/
def Roll (S : Solid) (T : Tiling) (p q : Placement) : Prop :=
  Fits S T p ∧ Fits S T q ∧ ∃ i < T.sides p.tile, q = rollOver S T p i

/-- `S` is a plane roller on `T`: from some placement every tile of the plane, that is every tile class at every
offset, is reached by valid rolls. -/
def PlaneRoller (S : Solid) (T : Tiling) : Prop :=
  ∃ p, Fits S T p ∧ ∀ t < T.count, ∀ v : ℤ × ℤ,
    ∃ q, Relation.ReflTransGen (Roll S T) p q ∧ q.tile = t ∧ q.offset = v

/-! ### Translations -/

/-- translate of a placement -/
def Placement.shift (p : Placement) (v : ℤ × ℤ) : Placement := { p with offset := p.offset + v }

theorem shift_shift (p : Placement) (v w : ℤ × ℤ) : (p.shift v).shift w = p.shift (v + w) := by
  simp [Placement.shift, add_assoc]

theorem shift_zero (p : Placement) : p.shift 0 = p := by simp [Placement.shift]

theorem Roll.shift {S : Solid} {T : Tiling} {p q : Placement} (h : Roll S T p q) (v : ℤ × ℤ) :
    Roll S T (p.shift v) (q.shift v) := by
  obtain ⟨hp, hq, i, hi, rfl⟩ := h
  refine ⟨hp, hq, i, hi, ?_⟩
  simp only [rollOver, Placement.shift, Placement.faceEdge, Placement.mk.injEq, true_and, and_true]
  ext <;> simp <;> ring

/-- Reachability is invariant under translations. -/
theorem reach_shift {S : Solid} {T : Tiling} {p q : Placement} (h : Relation.ReflTransGen (Roll S T) p q)
    (v : ℤ × ℤ) : Relation.ReflTransGen (Roll S T) (p.shift v) (q.shift v) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.shift v)

/-- A closed walk can be repeated. -/
theorem reach_nsmul {S : Solid} {T : Tiling} {p : Placement} {v : ℤ × ℤ}
    (h : Relation.ReflTransGen (Roll S T) p (p.shift v)) (n : ℕ) :
    Relation.ReflTransGen (Roll S T) p (p.shift (n • v)) := by
  induction n with
  | zero => rw [zero_smul, shift_zero]
  | succ n ih =>
    have := reach_shift ih v
    rw [shift_shift] at this
    rw [succ_nsmul]
    exact h.trans this

theorem reach_zsmul {S : Solid} {T : Tiling} {p : Placement} {v : ℤ × ℤ}
    (h : Relation.ReflTransGen (Roll S T) p (p.shift v)) (h' : Relation.ReflTransGen (Roll S T) p (p.shift (-v)))
    (n : ℤ) : Relation.ReflTransGen (Roll S T) p (p.shift (n • v)) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using reach_nsmul h m
  · simpa using reach_nsmul h' m

/-- **Certificate lemma.** If closed walks from `p` have the translations `g`, `-g`, `h`, `-h`, and every tile class is
reached at offsets that meet every class modulo the lattice spanned by `g` and `h`, the solid is a plane roller. -/
theorem planeRoller_of_loops {S : Solid} {T : Tiling} (p : Placement) (hp : Fits S T p) (g h : ℤ × ℤ)
    (h1 : Relation.ReflTransGen (Roll S T) p (p.shift g)) (h2 : Relation.ReflTransGen (Roll S T) p (p.shift (-g)))
    (h3 : Relation.ReflTransGen (Roll S T) p (p.shift h)) (h4 : Relation.ReflTransGen (Roll S T) p (p.shift (-h)))
    (hc : ∀ t < T.count, ∀ v : ℤ × ℤ, ∃ q, Relation.ReflTransGen (Roll S T) p q ∧ q.tile = t ∧
      ∃ m n : ℤ, v = q.offset + (m • g + n • h)) : PlaneRoller S T := by
  refine ⟨p, hp, fun t ht v => ?_⟩
  obtain ⟨q, hq, hqt, m, n, hv⟩ := hc t ht v
  refine ⟨q.shift (m • g + n • h), ?_, hqt, hv.symm⟩
  have a := reach_zsmul h1 h2 m
  have b := reach_shift (reach_zsmul h3 h4 n) (m • g)
  rw [shift_shift, add_comm] at b
  exact (a.trans b).trans (reach_shift hq _)

/-! ### Checking a certificate by computation -/

/-- `Fits` as a computation. -/
def fitsB (S : Solid) (T : Tiling) (p : Placement) : Bool :=
  Nat.blt p.tile T.count && Nat.blt p.face S.count && Nat.blt p.rot (S.sides p.face) &&
    Nat.beq (S.sides p.face) (T.sides p.tile)

theorem fits_of_fitsB {S : Solid} {T : Tiling} {p : Placement} (h : fitsB S T p = true) : Fits S T p := by
  simp only [fitsB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The placements met when the solid is rolled over the edges in the list; the walk stops at the first roll that is
not valid. -/
def visits (S : Solid) (T : Tiling) : Placement → List ℕ → List Placement
  | p, [] => [p]
  | p, i :: l => p :: bif Nat.blt i (T.sides p.tile) && fitsB S T (rollOver S T p i) then
      visits S T (rollOver S T p i) l else []

theorem reach_of_mem_visits {S : Solid} {T : Tiling} {q : Placement} :
    ∀ (l : List ℕ) (p : Placement), Fits S T p → q ∈ visits S T p l → Relation.ReflTransGen (Roll S T) p q
  | [], p, _, h => by simp only [visits, List.mem_singleton] at h; subst h; exact .refl
  | i :: l, p, hp, h => by
    rw [visits, List.mem_cons] at h
    rcases h with rfl | h
    · exact .refl
    · cases hb : (Nat.blt i (T.sides p.tile) && fitsB S T (rollOver S T p i)) with
      | false => simp [hb] at h
      | true =>
        rw [hb, Bool.cond_true] at h
        rw [Bool.and_eq_true, Nat.blt_eq] at hb
        have hq := fits_of_fitsB hb.2
        exact (Relation.ReflTransGen.single ⟨hp, hq, i, hb.1, rfl⟩).trans (reach_of_mem_visits l _ hq h)

/-- The walk is a closed walk (same tile class, face and rotation) with translation `(x, y)`. -/
def loopB (S : Solid) (T : Tiling) (p : Placement) (l : List ℕ) (x y : ℤ) : Bool :=
  (visits S T p l).any fun q => Nat.beq q.tile p.tile && Nat.beq q.face p.face && Nat.beq q.rot p.rot &&
    decide (q.offset.1 = p.offset.1 + x) && decide (q.offset.2 = p.offset.2 + y)

theorem reach_of_loopB {S : Solid} {T : Tiling} {p : Placement} (hp : Fits S T p) {l : List ℕ} {x y : ℤ}
    (h : loopB S T p l x y = true) : Relation.ReflTransGen (Roll S T) p (p.shift (x, y)) := by
  simp only [loopB, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
  obtain ⟨q, hq, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have : q = p.shift (x, y) := by
    cases q; simp only [Placement.shift, Placement.mk.injEq] at *
    exact ⟨h1, Prod.ext h4 h5, h2, h3⟩
  exact this ▸ reach_of_mem_visits l p hp hq

/-- A certificate: a start, four closed walks with translations `(a, b)`, `(-a, -b)`, `(0, d)`, `(0, -d)`, and a walk
(`tour`) that meets every tile class at an offset in every class modulo the lattice spanned by `(a, b)` and `(0, d)`. -/
structure Cert where
  start : Placement
  a : ℕ
  b : ℤ
  d : ℕ
  loop1 : List ℕ
  loop2 : List ℕ
  loop3 : List ℕ
  loop4 : List ℕ
  tour : List ℕ

/-- the check of a certificate -/
def Cert.check (S : Solid) (T : Tiling) (c : Cert) : Bool :=
  fitsB S T c.start && Nat.blt 0 c.a && Nat.blt 0 c.d &&
  loopB S T c.start c.loop1 c.a c.b && loopB S T c.start c.loop2 (-c.a) (-c.b) &&
  loopB S T c.start c.loop3 0 c.d && loopB S T c.start c.loop4 0 (-c.d) &&
  (let w := visits S T c.start c.tour
   (List.range T.count).all fun t => (List.range c.a).all fun x => (List.range c.d).all fun y =>
    w.any fun q => Nat.beq q.tile t && decide ((x - q.offset.1) % c.a = 0) &&
      decide ((y - q.offset.2 - (x - q.offset.1) / c.a * c.b) % c.d = 0))

/-- A certificate that passes the check proves that the solid is a plane roller. -/
theorem planeRoller_of_check {S : Solid} {T : Tiling} (c : Cert) (h : c.check S T = true) : PlaneRoller S T := by
  simp only [Cert.check, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range, List.any_eq_true,
    Nat.beq_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, ha⟩, hd⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hp := fits_of_fitsB h0
  refine planeRoller_of_loops c.start hp ((c.a : ℤ), c.b) (0, (c.d : ℤ)) (reach_of_loopB hp h1)
    (by simpa using reach_of_loopB hp h2) (reach_of_loopB hp h3) (by simpa using reach_of_loopB hp h4) ?_
  intro t ht v
  have ha' : (0 : ℤ) < c.a := by exact_mod_cast ha
  have hd' : (0 : ℤ) < c.d := by exact_mod_cast hd
  have x0 := Int.emod_nonneg v.1 ha'.ne'
  have x1 := Int.emod_lt_of_pos v.1 ha'
  have y0 := Int.emod_nonneg (v.2 - v.1 / c.a * c.b) hd'.ne'
  have y1 := Int.emod_lt_of_pos (v.2 - v.1 / c.a * c.b) hd'
  obtain ⟨q, hq, ⟨hqt, e1⟩, e2⟩ := h5 t ht (v.1 % c.a).toNat (by omega) ((v.2 - v.1 / c.a * c.b) % c.d).toNat (by omega)
  rw [Int.toNat_of_nonneg x0] at e1 e2
  rw [Int.toNat_of_nonneg y0] at e2
  refine ⟨q, reach_of_mem_visits _ _ hp hq, hqt, ?_⟩
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero e1
  rw [hm, Int.mul_ediv_cancel_left _ ha'.ne'] at e2
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero e2
  have r1 := Int.emod_add_mul_ediv v.1 c.a
  have r2 := Int.emod_add_mul_ediv (v.2 - v.1 / c.a * c.b) c.d
  refine ⟨m + v.1 / c.a, n + (v.2 - v.1 / c.a * c.b) / c.d, ?_⟩
  ext
  · simp; linear_combination hm - r1
  · simp; linear_combination hn - r2

/-! ### Data
J18, the elongated triangular cupola, on a tiling with 347 tiles per cell.
Written by `gen/generate.py`; do not edit by hand. -/

/-- face structure -/
def J18 : Solid := ⟨[
  [(5, 2), (10, 1), (12, 3)], [(10, 3), (6, 3), (11, 1)], [(11, 3), (8, 3), (12, 1)], [(12, 0), (10, 0), (11, 0)],
  [(10, 2), (5, 1), (13, 2), (6, 0)], [(13, 3), (4, 1), (0, 0), (9, 2)], [(4, 3), (13, 1), (7, 0), (1, 1)], [(6,
  2), (13, 0), (8, 0), (11, 2)], [(7, 2), (13, 5), (9, 0), (2, 1)], [(8, 2), (13, 4), (5, 3), (12, 2)], [(3, 1),
  (0, 1), (4, 0), (1, 0)], [(3, 2), (1, 2), (7, 3), (2, 0)], [(3, 0), (2, 2), (9, 3), (0, 2)], [(7, 1), (6, 1), (4,
  2), (5, 0), (9, 1), (8, 1)]]⟩

set_option maxHeartbeats 4000000 in
/-- 347 tiles per cell: 192 triangles, 135 squares, 20 hexagons -/
def T347 : Tiling := ⟨[
  [(211, 2, 0, 0), (209, 3, 0, 0), (324, 1, 0, -1)], [(209, 2, 0, 0), (326, 0, 0, -1), (186, 1, 0, -1)], [(192, 2,
  0, 0), (211, 3, 0, 0), (3, 0, 0, 0)], [(2, 2, 0, 0), (324, 0, 0, -1), (197, 1, 0, 0)], [(192, 3, 0, 0), (197, 0,
  0, 0), (193, 1, 0, 0)], [(194, 2, 0, 0), (36, 2, 0, 0), (193, 0, 0, 0)], [(194, 3, 0, 0), (9, 0, 0, 0), (195, 1,
  0, 0)], [(32, 1, 0, 0), (34, 2, 0, 0), (326, 1, 0, -1)], [(193, 2, 0, 0), (185, 0, 0, -1), (202, 1, 0, 0)], [(6,
  1, 0, 0), (193, 3, 0, 0), (10, 0, 0, 0)], [(9, 2, 0, 0), (202, 0, 0, 0), (198, 1, 0, 0)], [(213, 2, 0, 0), (195,
  3, 0, 0), (12, 0, 0, 0)], [(11, 2, 0, 0), (15, 0, 0, 0), (199, 1, 0, 0)], [(200, 2, 0, 0), (213, 3, 0, 0), (199,
  0, 0, 0)], [(200, 3, 0, 0), (17, 0, 0, 0), (201, 1, 0, 0)], [(12, 1, 0, 0), (198, 3, 0, 0), (320, 1, 0, -1)],
  [(199, 2, 0, 0), (320, 0, 0, -1), (205, 1, 0, 0)], [(14, 1, 0, 0), (199, 3, 0, 0), (18, 0, 0, 0)], [(17, 2, 0,
  0), (205, 0, 0, 0), (203, 1, 0, 0)], [(217, 2, 0, 0), (201, 3, 0, 0), (20, 0, 0, 0)], [(19, 2, 0, 0), (22, 0, 0,
  0), (204, 1, 0, 0)], [(42, 1, 0, 0), (217, 3, 0, 0), (204, 0, 0, 0)], [(20, 1, 0, 0), (203, 3, 0, 0), (316, 1, 0,
  -1)], [(204, 2, 0, 0), (316, 0, 0, -1), (180, 1, 0, -1)], [(222, 2, 0, 0), (204, 3, 0, 0), (318, 1, 0, -1)],
  [(206, 2, 0, 0), (222, 3, 0, 0), (26, 0, 0, 0)], [(25, 2, 0, 0), (318, 0, 0, -1), (210, 1, 1, 0)], [(206, 3, 0,
  0), (210, 0, 1, 0), (207, 1, 0, 0)], [(208, 2, 0, 0), (48, 2, 0, 0), (207, 0, 0, 0)], [(208, 3, 0, 0), (33, 0, 1,
  0), (31, 1, 1, 0)], [(50, 1, 0, 0), (223, 3, 0, 0), (209, 0, 0, 0)], [(223, 2, 0, 0), (29, 2, -1, 0), (32, 0, 0,
  0)], [(31, 2, 0, 0), (7, 0, 0, 0), (209, 1, 0, 0)], [(29, 1, -1, 0), (207, 3, -1, 0), (34, 0, 0, 0)], [(33, 2, 0,
  0), (196, 0, 0, 0), (7, 1, 0, 0)], [(207, 2, -1, 0), (177, 0, -1, -1), (196, 1, 0, 0)], [(224, 2, 0, 0), (192, 0,
  0, 0), (5, 1, 0, 0)], [(225, 2, 0, 0), (224, 3, 0, 0), (194, 1, 0, 0)], [(212, 3, 0, 0), (213, 0, 0, 0), (39, 1,
  0, 0)], [(232, 2, 0, 0), (38, 2, 0, 0), (200, 1, 0, 0)], [(214, 3, 0, 0), (217, 0, 0, 0), (215, 1, 0, 0)], [(216,
  2, 0, 0), (60, 2, 0, 0), (215, 0, 0, 0)], [(215, 2, 0, 0), (21, 0, 0, 0), (222, 1, 0, 0)], [(65, 1, 0, 0), (235,
  3, 0, 0), (218, 0, 0, 0)], [(219, 2, 0, 0), (238, 3, 1, 0), (45, 0, 0, 0)], [(44, 2, 0, 0), (208, 0, 0, 0), (223,
  1, 1, 0)], [(219, 3, 0, 0), (223, 0, 1, 0), (220, 1, 0, 0)], [(221, 2, 0, 0), (71, 2, 1, 0), (220, 0, 0, 0)],
  [(218, 2, 0, 0), (206, 0, 0, 0), (28, 1, 0, 0)], [(238, 2, 1, 0), (218, 3, 0, 0), (208, 1, 0, 0)], [(220, 2, -1,
  0), (30, 0, 0, 0), (211, 1, 0, 0)], [(67, 1, 0, 0), (236, 3, 0, 0), (224, 0, 0, 0)], [(242, 2, 0, 0), (237, 3, 0,
  0), (212, 1, 0, 0)], [(226, 2, 0, 0), (242, 3, 0, 0), (54, 0, 0, 0)], [(53, 2, 0, 0), (212, 0, 0, 0), (232, 1, 0,
  0)], [(226, 3, 0, 0), (232, 0, 0, 0), (227, 1, 0, 0)], [(228, 2, 0, 0), (76, 2, 0, 0), (227, 0, 0, 0)], [(228, 3,
  0, 0), (59, 0, 0, 0), (229, 1, 0, 0)], [(231, 2, 0, 0), (80, 2, 0, 0), (230, 0, 0, 0)], [(57, 1, 0, 0), (227, 3,
  0, 0), (214, 1, 0, 0)], [(229, 2, 0, 0), (214, 0, 0, 0), (41, 1, 0, 0)], [(247, 2, 0, 0), (229, 3, 0, 0), (216,
  1, 0, 0)], [(233, 2, 0, 0), (247, 3, 0, 0), (63, 0, 0, 0)], [(62, 2, 0, 0), (216, 0, 0, 0), (235, 1, 0, 0)],
  [(233, 3, 0, 0), (235, 0, 0, 0), (230, 1, 0, 0)], [(230, 2, 0, 0), (43, 0, 0, 0), (238, 1, 1, 0)], [(86, 1, 0,
  0), (248, 3, 0, 0), (234, 0, 0, 0)], [(240, 2, 0, 0), (51, 0, 0, 0), (225, 1, 0, 0)], [(249, 2, 0, 0), (240, 3,
  0, 0), (69, 0, 0, 0)], [(68, 2, 0, 0), (225, 0, 0, 0), (237, 1, 0, 0)], [(89, 1, 0, 0), (249, 3, 0, 0), (237, 0,
  0, 0)], [(234, 2, -1, 0), (219, 0, -1, 0), (47, 1, -1, 0)], [(251, 2, 0, 0), (234, 3, -1, 0), (221, 1, -1, 0)],
  [(239, 2, 0, 0), (251, 3, 0, 0), (74, 0, 0, 0)], [(73, 2, 0, 0), (221, 0, -1, 0), (236, 1, 0, 0)], [(239, 3, 0,
  0), (236, 0, 0, 0), (240, 1, 0, 0)], [(250, 2, 0, 0), (226, 0, 0, 0), (56, 1, 0, 0)], [(256, 2, 0, 0), (250, 3,
  0, 0), (228, 1, 0, 0)], [(243, 3, 0, 0), (247, 0, 0, 0), (85, 1, 0, 0)], [(244, 3, 0, 0), (85, 0, 0, 0), (241, 1,
  0, 0)], [(241, 2, 0, 0), (233, 0, 0, 0), (58, 1, 0, 0)], [(257, 2, 0, 0), (241, 3, 0, 0), (231, 1, 0, 0)], [(245,
  2, 0, 0), (257, 3, 0, 0), (83, 0, 0, 0)], [(82, 2, 0, 0), (231, 0, 0, 0), (248, 1, 0, 0)], [(245, 3, 0, 0), (248,
  0, 0, 0), (246, 1, 0, 0)], [(79, 1, 0, 0), (78, 2, 0, 0), (233, 1, 0, 0)], [(246, 2, 0, 0), (66, 0, 0, 0), (251,
  1, 1, 0)], [(265, 2, 1, 0), (246, 3, 0, 0), (88, 0, 0, 0)], [(87, 2, 0, 0), (251, 0, 1, 0), (91, 1, 1, 0)],
  [(253, 2, 0, 0), (70, 0, 0, 0), (242, 1, 0, 0)], [(99, 1, 0, 0), (259, 3, 0, 0), (250, 0, 0, 0)], [(262, 2, 0,
  0), (88, 2, -1, 0), (239, 1, 0, 0)], [(252, 3, 0, 0), (249, 0, 0, 0), (253, 1, 0, 0)], [(254, 2, 0, 0), (105, 2,
  0, 0), (253, 0, 0, 0)], [(255, 3, 0, 0), (257, 0, 0, 0), (97, 1, 0, 0)], [(103, 1, 0, 0), (260, 3, 0, 0), (243,
  1, 0, 0)], [(269, 2, 0, 0), (103, 2, 0, 0), (244, 1, 0, 0)], [(274, 2, 0, 0), (94, 2, 0, 0), (245, 1, 0, 0)],
  [(258, 3, 0, 0), (265, 0, 1, 0), (110, 1, 1, 0)], [(264, 2, 0, 0), (90, 0, 0, 0), (256, 1, 0, 0)], [(276, 2, 0,
  0), (264, 3, 0, 0), (101, 0, 0, 0)], [(100, 2, 0, 0), (256, 0, 0, 0), (260, 1, 0, 0)], [(261, 2, 0, 0), (276, 3,
  0, 0), (260, 0, 0, 0)], [(261, 3, 0, 0), (95, 0, 0, 0), (96, 1, 0, 0)], [(113, 1, 0, 0), (266, 3, 0, 0), (252, 1,
  0, 0)], [(268, 2, 0, 0), (252, 0, 0, 0), (93, 1, 0, 0)], [(278, 2, 0, 0), (268, 3, 0, 0), (254, 1, 0, 0)], [(263,
  2, 0, 0), (278, 3, 0, 0), (108, 0, 0, 0)], [(107, 2, 0, 0), (254, 0, 0, 0), (259, 1, 0, 0)], [(263, 3, 0, 0),
  (259, 0, 0, 0), (264, 1, 0, 0)], [(281, 2, 0, 0), (98, 2, -1, 0), (111, 0, 0, 0)], [(110, 2, 0, 0), (262, 0, 0,
  0), (266, 1, 0, 0)], [(267, 2, 0, 0), (281, 3, 0, 0), (266, 0, 0, 0)], [(267, 3, 0, 0), (104, 0, 0, 0), (268, 1,
  0, 0)], [(283, 2, 0, 0), (275, 3, 0, 0), (255, 1, 0, 0)], [(270, 3, 0, 0), (274, 0, 0, 0), (271, 1, 0, 0)],
  [(270, 2, 0, 0), (283, 3, 0, 0), (117, 0, 0, 0)], [(116, 2, 0, 0), (255, 0, 0, 0), (274, 1, 0, 0)], [(272, 2, 0,
  0), (134, 2, 0, 0), (271, 0, 0, 0)], [(272, 3, 0, 0), (120, 0, 0, 0), (273, 1, 0, 0)], [(119, 1, 0, 0), (271, 3,
  0, 0), (258, 1, 0, 0)], [(273, 2, 0, 0), (258, 0, 0, 0), (281, 1, 1, 0)], [(295, 2, 1, 0), (273, 3, 0, 0), (123,
  0, 0, 0)], [(122, 2, 0, 0), (281, 0, 1, 0), (132, 1, 1, 0)], [(277, 2, 0, 0), (261, 0, 0, 0), (269, 1, 0, 0)],
  [(285, 2, 0, 0), (277, 3, 0, 0), (126, 0, 0, 0)], [(125, 2, 0, 0), (269, 0, 0, 0), (275, 1, 0, 0)], [(137, 1, 0,
  0), (285, 3, 0, 0), (275, 0, 0, 0)], [(131, 1, 0, 0), (130, 2, 0, 0), (261, 1, 0, 0)], [(290, 2, 0, 0), (133, 2,
  0, 0), (263, 1, 0, 0)], [(279, 3, 0, 0), (276, 0, 0, 0), (128, 1, 0, 0)], [(280, 3, 0, 0), (128, 0, 0, 0), (277,
  1, 0, 0)], [(291, 2, 0, 0), (123, 2, -1, 0), (267, 1, 0, 0)], [(282, 3, 0, 0), (278, 0, 0, 0), (129, 1, 0, 0)],
  [(286, 2, 0, 0), (270, 0, 0, 0), (118, 1, 0, 0)], [(297, 2, 0, 0), (286, 3, 0, 0), (272, 1, 0, 0)], [(284, 3, 0,
  0), (295, 0, 1, 0), (149, 1, 1, 0)], [(288, 2, 0, 0), (127, 0, 0, 0), (283, 1, 0, 0)], [(157, 1, 0, 0), (301, 3,
  0, 0), (286, 0, 0, 0)], [(287, 3, 0, 0), (285, 0, 0, 0), (288, 1, 0, 0)], [(289, 2, 0, 0), (162, 2, 0, 0), (288,
  0, 0, 0)], [(148, 1, 0, 0), (293, 3, 0, 0), (279, 1, 0, 0)], [(303, 2, 0, 0), (148, 2, 0, 0), (280, 1, 0, 0)],
  [(310, 2, 0, 0), (296, 3, 0, 0), (282, 1, 0, 0)], [(292, 2, 0, 0), (310, 3, 0, 0), (145, 0, 0, 0)], [(144, 2, 0,
  0), (282, 0, 0, 0), (290, 1, 0, 0)], [(292, 3, 0, 0), (290, 0, 0, 0), (293, 1, 0, 0)], [(294, 2, 0, 0), (172, 2,
  0, 0), (293, 0, 0, 0)], [(294, 3, 0, 0), (141, 0, 0, 0), (142, 1, 0, 0)], [(311, 2, 0, 0), (136, 2, -1, 0), (150,
  0, 0, 0)], [(149, 2, 0, 0), (291, 0, 0, 0), (296, 1, 0, 0)], [(174, 1, 0, 0), (311, 3, 0, 0), (296, 0, 0, 0)],
  [(325, 2, 1, 0), (302, 3, 0, 0), (284, 1, 0, 0)], [(298, 2, 0, 0), (325, 3, 1, 0), (154, 0, 0, 0)], [(153, 2, 0,
  0), (284, 0, 0, 0), (311, 1, 1, 0)], [(298, 3, 0, 0), (311, 0, 1, 0), (299, 1, 0, 0)], [(300, 2, 0, 0), (187, 2,
  1, 0), (299, 0, 0, 0)], [(305, 2, 0, 0), (138, 0, 0, 0), (297, 1, 0, 0)], [(313, 2, 0, 0), (305, 3, 0, 0), (159,
  0, 0, 0)], [(158, 2, 0, 0), (297, 0, 0, 0), (302, 1, 0, 0)], [(176, 1, 0, 0), (313, 3, 0, 0), (302, 0, 0, 0)],
  [(171, 1, 0, 0), (307, 3, 0, 0), (287, 1, 0, 0)], [(309, 2, 0, 0), (287, 0, 0, 0), (140, 1, 0, 0)], [(315, 2, 0,
  0), (309, 3, 0, 0), (289, 1, 0, 0)], [(304, 2, 0, 0), (315, 3, 0, 0), (165, 0, 0, 0)], [(164, 2, 0, 0), (289, 0,
  0, 0), (301, 1, 0, 0)], [(304, 3, 0, 0), (301, 0, 0, 0), (305, 1, 0, 0)], [(306, 3, 0, 0), (303, 0, 0, 0), (307,
  1, 0, 0)], [(306, 2, 0, 0), (319, 3, 0, 0), (169, 0, 0, 0)], [(168, 2, 0, 0), (294, 0, 0, 0), (303, 1, 0, 0)],
  [(308, 2, 0, 0), (181, 2, 0, 0), (307, 0, 0, 0)], [(308, 3, 0, 0), (161, 0, 0, 0), (309, 1, 0, 0)], [(312, 2, 0,
  0), (292, 0, 0, 0), (147, 1, 0, 0)], [(319, 2, 0, 0), (312, 3, 0, 0), (294, 1, 0, 0)], [(299, 2, -1, 0), (151, 0,
  0, 0), (310, 1, 0, 0)], [(184, 1, 0, 0), (322, 3, 0, 0), (312, 0, 0, 0)], [(317, 2, 0, 0), (160, 0, 0, 0), (325,
  1, 1, 0)], [(35, 1, 1, 1), (210, 3, 1, 1), (314, 0, 0, 0)], [(205, 2, 0, 1), (183, 2, 0, 0), (304, 1, 0, 0)],
  [(316, 3, 0, 0), (313, 0, 0, 0), (317, 1, 0, 0)], [(318, 2, 0, 0), (23, 2, 0, 1), (317, 0, 0, 0)], [(321, 2, 0,
  0), (306, 0, 0, 0), (170, 1, 0, 0)], [(202, 2, 0, 1), (321, 3, 0, 0), (308, 1, 0, 0)], [(320, 3, 0, 0), (315, 0,
  0, 0), (178, 1, 0, 0)], [(323, 2, 0, 0), (175, 0, 0, 0), (319, 1, 0, 0)], [(8, 1, 0, 1), (197, 3, 0, 1), (321, 0,
  0, 0)], [(324, 2, 0, 0), (1, 2, 0, 1), (323, 0, 0, 0)], [(314, 2, -1, 0), (298, 0, -1, 0), (156, 1, -1, 0)],
  [(196, 2, 0, 1), (314, 3, -1, 0), (300, 1, -1, 0)], [(326, 3, 0, 0), (322, 0, 0, 0), (323, 1, 0, 0)], [(326, 2,
  0, 0), (196, 3, 0, 1), (191, 0, 0, 0)], [(190, 2, 0, 0), (300, 0, -1, 0), (322, 1, 0, 0)], [(36, 1, 0, 0), (330,
  4, 0, 0), (2, 0, 0, 0), (4, 0, 0, 0)], [(5, 2, 0, 0), (4, 2, 0, 0), (8, 0, 0, 0), (9, 1, 0, 0)], [(327, 3, 0, 0),
  (37, 2, 0, 0), (5, 0, 0, 0), (6, 0, 0, 0)], [(327, 4, 0, 0), (6, 2, 0, 0), (198, 0, 0, 0), (11, 1, 0, 0)], [(34,
  1, 0, 0), (35, 2, 0, 0), (188, 0, 0, -1), (190, 1, 0, -1)], [(4, 1, 0, 0), (3, 2, 0, 0), (346, 0, 0, -1), (185,
  1, 0, -1)], [(195, 2, 0, 0), (10, 2, 0, 0), (345, 1, 0, -1), (15, 1, 0, 0)], [(13, 2, 0, 0), (12, 2, 0, 0), (16,
  0, 0, 0), (17, 1, 0, 0)], [(328, 3, 0, 0), (39, 2, 0, 0), (13, 0, 0, 0), (14, 0, 0, 0)], [(328, 4, 0, 0), (14, 2,
  0, 0), (203, 0, 0, 0), (19, 1, 0, 0)], [(10, 1, 0, 0), (8, 2, 0, 0), (182, 0, 0, -1), (345, 2, 0, -1)], [(201, 2,
  0, 0), (18, 2, 0, 0), (344, 1, 0, -1), (22, 1, 0, 0)], [(21, 2, 0, 0), (20, 2, 0, 0), (23, 0, 0, 0), (24, 1, 0,
  0)], [(18, 1, 0, 0), (16, 2, 0, 0), (178, 0, 0, -1), (344, 2, 0, -1)], [(48, 1, 0, 0), (329, 4, 0, 0), (25, 0, 0,
  0), (27, 0, 0, 0)], [(28, 2, 0, 0), (27, 2, 0, 0), (35, 0, 1, 0), (33, 1, 1, 0)], [(45, 1, 0, 0), (49, 2, 0, 0),
  (28, 0, 0, 0), (29, 0, 0, 0)], [(30, 2, 0, 0), (32, 2, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0)], [(27, 1, -1, 0), (26,
  2, -1, 0), (343, 0, -1, -1), (177, 1, -1, -1)], [(330, 3, 0, 0), (50, 2, 0, 0), (0, 0, 0, 0), (2, 1, 0, 0)],
  [(54, 1, 0, 0), (52, 2, 0, 0), (327, 0, 0, 0), (38, 0, 0, 0)], [(38, 1, 0, 0), (327, 5, 0, 0), (11, 0, 0, 0),
  (13, 1, 0, 0)], [(60, 1, 0, 0), (59, 2, 0, 0), (328, 0, 0, 0), (40, 0, 0, 0)], [(41, 2, 0, 0), (40, 2, 0, 0),
  (42, 0, 0, 0), (329, 2, 0, 0)], [(63, 1, 0, 0), (61, 2, 0, 0), (41, 0, 0, 0), (329, 1, 0, 0)], [(40, 1, 0, 0),
  (328, 5, 0, 0), (19, 0, 0, 0), (21, 1, 0, 0)], [(43, 2, 0, 0), (329, 5, 0, 0), (48, 0, 0, 0), (49, 1, 0, 0)],
  [(71, 1, 1, 0), (331, 4, 0, 0), (44, 0, 0, 0), (46, 0, 0, 0)], [(47, 2, 0, 0), (46, 2, 0, 0), (50, 0, 1, 0),
  (330, 2, 1, 0)], [(74, 1, 1, 0), (72, 2, 1, 0), (47, 0, 0, 0), (330, 1, 1, 0)], [(329, 3, 0, 0), (42, 2, 0, 0),
  (24, 0, 0, 0), (25, 1, 0, 0)], [(46, 1, -1, 0), (45, 2, -1, 0), (31, 0, 0, 0), (30, 1, 0, 0)], [(51, 2, 0, 0),
  (330, 5, 0, 0), (36, 0, 0, 0), (37, 1, 0, 0)], [(69, 1, 0, 0), (67, 2, 0, 0), (37, 0, 0, 0), (327, 2, 0, 0)],
  [(76, 1, 0, 0), (333, 4, 0, 0), (53, 0, 0, 0), (55, 0, 0, 0)], [(56, 2, 0, 0), (55, 2, 0, 0), (328, 1, 0, 0),
  (59, 1, 0, 0)], [(332, 3, 0, 0), (77, 2, 0, 0), (56, 0, 0, 0), (57, 0, 0, 0)], [(332, 4, 0, 0), (57, 2, 0, 0),
  (60, 0, 0, 0), (61, 1, 0, 0)], [(58, 2, 0, 0), (64, 2, 0, 0), (65, 0, 0, 0), (331, 2, 0, 0)], [(83, 1, 0, 0),
  (81, 2, 0, 0), (58, 0, 0, 0), (331, 1, 0, 0)], [(55, 1, 0, 0), (54, 2, 0, 0), (39, 0, 0, 0), (328, 2, 0, 0)],
  [(80, 1, 0, 0), (85, 2, 0, 0), (62, 0, 0, 0), (64, 0, 0, 0)], [(66, 2, 0, 0), (331, 5, 0, 0), (71, 0, 1, 0), (72,
  1, 1, 0)], [(64, 1, 0, 0), (63, 2, 0, 0), (329, 0, 0, 0), (43, 1, 0, 0)], [(75, 1, 0, 0), (74, 2, 0, 0), (330, 0,
  0, 0), (51, 1, 0, 0)], [(70, 2, 0, 0), (69, 2, 0, 0), (327, 1, 0, 0), (52, 1, 0, 0)], [(331, 3, -1, 0), (65, 2,
  -1, 0), (49, 0, -1, 0), (44, 1, -1, 0)], [(334, 3, 0, 0), (91, 2, 0, 0), (73, 0, 0, 0), (75, 0, 0, 0)], [(334, 4,
  0, 0), (75, 2, 0, 0), (67, 0, 0, 0), (68, 1, 0, 0)], [(335, 4, 0, 0), (79, 2, 0, 0), (80, 0, 0, 0), (81, 1, 0,
  0)], [(333, 3, 0, 0), (89, 2, 0, 0), (52, 0, 0, 0), (53, 1, 0, 0)], [(244, 2, 0, 0), (95, 2, 0, 0), (332, 0, 0,
  0), (78, 0, 0, 0)], [(335, 3, 0, 0), (96, 2, 0, 0), (243, 0, 0, 0), (79, 0, 0, 0)], [(336, 3, 0, 0), (97, 2, 0,
  0), (82, 0, 0, 0), (84, 0, 0, 0)], [(336, 4, 0, 0), (84, 2, 0, 0), (86, 0, 0, 0), (87, 1, 0, 0)], [(78, 1, 0, 0),
  (332, 5, 0, 0), (61, 0, 0, 0), (62, 1, 0, 0)], [(84, 1, 0, 0), (83, 2, 0, 0), (331, 0, 0, 0), (66, 1, 0, 0)],
  [(92, 1, 0, 0), (334, 5, 0, 0), (68, 0, 0, 0), (70, 1, 0, 0)], [(90, 2, 0, 0), (333, 5, 0, 0), (76, 0, 0, 0),
  (77, 1, 0, 0)], [(88, 1, -1, 0), (86, 2, -1, 0), (72, 0, 0, 0), (73, 1, 0, 0)], [(105, 1, 0, 0), (104, 2, 0, 0),
  (334, 0, 0, 0), (92, 0, 0, 0)], [(93, 2, 0, 0), (92, 2, 0, 0), (89, 0, 0, 0), (333, 2, 0, 0)], [(108, 1, 0, 0),
  (106, 2, 0, 0), (93, 0, 0, 0), (333, 1, 0, 0)], [(117, 1, 0, 0), (114, 2, 0, 0), (335, 0, 0, 0), (94, 0, 0, 0)],
  [(101, 1, 0, 0), (99, 2, 0, 0), (77, 0, 0, 0), (332, 2, 0, 0)], [(94, 1, 0, 0), (335, 5, 0, 0), (81, 0, 0, 0),
  (82, 1, 0, 0)], [(121, 1, 0, 0), (120, 2, 0, 0), (336, 0, 0, 0), (98, 0, 0, 0)], [(109, 1, 0, 0), (108, 2, 0, 0),
  (333, 0, 0, 0), (90, 1, 0, 0)], [(102, 2, 0, 0), (101, 2, 0, 0), (332, 1, 0, 0), (95, 1, 0, 0)], [(124, 1, 0, 0),
  (128, 2, 0, 0), (102, 0, 0, 0), (103, 0, 0, 0)], [(111, 1, 0, 0), (265, 3, 0, 0), (91, 0, 0, 0), (334, 2, 0, 0)],
  [(337, 3, 0, 0), (129, 2, 0, 0), (107, 0, 0, 0), (109, 0, 0, 0)], [(337, 4, 0, 0), (109, 2, 0, 0), (99, 0, 0, 0),
  (100, 1, 0, 0)], [(98, 1, -1, 0), (336, 5, -1, 0), (87, 0, -1, 0), (262, 1, 0, 0)], [(112, 2, 0, 0), (111, 2, 0,
  0), (334, 1, 0, 0), (104, 1, 0, 0)], [(338, 3, 0, 0), (132, 2, 0, 0), (112, 0, 0, 0), (113, 0, 0, 0)], [(338, 4,
  0, 0), (113, 2, 0, 0), (105, 0, 0, 0), (106, 1, 0, 0)], [(126, 1, 0, 0), (124, 2, 0, 0), (96, 0, 0, 0), (335, 2,
  0, 0)], [(134, 1, 0, 0), (340, 4, 0, 0), (116, 0, 0, 0), (115, 0, 0, 0)], [(118, 2, 0, 0), (115, 2, 0, 0), (336,
  1, 0, 0), (120, 1, 0, 0)], [(339, 3, 0, 0), (135, 2, 0, 0), (118, 0, 0, 0), (119, 0, 0, 0)], [(339, 4, 0, 0),
  (119, 2, 0, 0), (121, 0, 0, 0), (122, 1, 0, 0)], [(115, 1, 0, 0), (117, 2, 0, 0), (97, 0, 0, 0), (336, 2, 0, 0)],
  [(127, 2, 0, 0), (126, 2, 0, 0), (335, 1, 0, 0), (114, 1, 0, 0)], [(130, 1, 0, 0), (337, 5, 0, 0), (100, 0, 0,
  0), (102, 1, 0, 0)], [(341, 4, 0, 0), (131, 2, 0, 0), (124, 0, 0, 0), (125, 1, 0, 0)], [(133, 1, 0, 0), (338, 5,
  0, 0), (106, 0, 0, 0), (107, 1, 0, 0)], [(280, 2, 0, 0), (141, 2, 0, 0), (337, 0, 0, 0), (130, 0, 0, 0)], [(341,
  3, 0, 0), (142, 2, 0, 0), (279, 0, 0, 0), (131, 0, 0, 0)], [(123, 1, -1, 0), (121, 2, -1, 0), (110, 0, 0, 0),
  (112, 1, 0, 0)], [(145, 1, 0, 0), (143, 2, 0, 0), (338, 0, 0, 0), (133, 0, 0, 0)], [(340, 3, 0, 0), (137, 2, 0,
  0), (114, 0, 0, 0), (116, 1, 0, 0)], [(154, 1, 0, 0), (152, 2, 0, 0), (339, 0, 0, 0), (136, 0, 0, 0)], [(139, 1,
  0, 0), (341, 5, 0, 0), (125, 0, 0, 0), (127, 1, 0, 0)], [(138, 2, 0, 0), (340, 5, 0, 0), (134, 0, 0, 0), (135, 1,
  0, 0)], [(162, 1, 0, 0), (161, 2, 0, 0), (341, 0, 0, 0), (139, 0, 0, 0)], [(140, 2, 0, 0), (139, 2, 0, 0), (137,
  0, 0, 0), (340, 2, 0, 0)], [(165, 1, 0, 0), (163, 2, 0, 0), (140, 0, 0, 0), (340, 1, 0, 0)], [(146, 1, 0, 0),
  (145, 2, 0, 0), (129, 0, 0, 0), (337, 2, 0, 0)], [(150, 1, 0, 0), (295, 3, 0, 0), (132, 0, 0, 0), (338, 2, 0,
  0)], [(172, 1, 0, 0), (342, 4, 0, 0), (144, 0, 0, 0), (146, 0, 0, 0)], [(147, 2, 0, 0), (146, 2, 0, 0), (337, 1,
  0, 0), (141, 1, 0, 0)], [(169, 1, 0, 0), (173, 2, 0, 0), (147, 0, 0, 0), (148, 0, 0, 0)], [(136, 1, -1, 0), (339,
  5, -1, 0), (122, 0, -1, 0), (291, 1, 0, 0)], [(151, 2, 0, 0), (150, 2, 0, 0), (338, 1, 0, 0), (143, 1, 0, 0)],
  [(159, 1, 0, 0), (157, 2, 0, 0), (135, 0, 0, 0), (339, 2, 0, 0)], [(187, 1, 1, 0), (343, 4, 0, 0), (153, 0, 0,
  0), (155, 0, 0, 0)], [(156, 2, 0, 0), (155, 2, 0, 0), (174, 0, 1, 0), (342, 2, 1, 0)], [(191, 1, 1, 0), (188, 2,
  1, 0), (156, 0, 0, 0), (342, 1, 1, 0)], [(166, 1, 0, 0), (165, 2, 0, 0), (340, 0, 0, 0), (138, 1, 0, 0)], [(160,
  2, 0, 0), (159, 2, 0, 0), (339, 1, 0, 0), (152, 1, 0, 0)], [(167, 1, 0, 0), (169, 2, 0, 0), (142, 0, 0, 0), (341,
  2, 0, 0)], [(344, 3, 0, 0), (178, 2, 0, 0), (164, 0, 0, 0), (166, 0, 0, 0)], [(344, 4, 0, 0), (166, 2, 0, 0),
  (157, 0, 0, 0), (158, 1, 0, 0)], [(181, 1, 0, 0), (346, 4, 0, 0), (168, 0, 0, 0), (167, 0, 0, 0)], [(170, 2, 0,
  0), (167, 2, 0, 0), (341, 1, 0, 0), (161, 1, 0, 0)], [(345, 3, 0, 0), (182, 2, 0, 0), (170, 0, 0, 0), (171, 0, 0,
  0)], [(345, 4, 0, 0), (171, 2, 0, 0), (162, 0, 0, 0), (163, 1, 0, 0)], [(342, 3, 0, 0), (174, 2, 0, 0), (143, 0,
  0, 0), (144, 1, 0, 0)], [(155, 1, -1, 0), (154, 2, -1, 0), (149, 0, 0, 0), (151, 1, 0, 0)], [(175, 2, 0, 0),
  (342, 5, 0, 0), (172, 0, 0, 0), (173, 1, 0, 0)], [(179, 1, 0, 0), (344, 5, 0, 0), (158, 0, 0, 0), (160, 1, 0,
  0)], [(177, 2, 0, 0), (343, 5, 0, 0), (187, 0, 1, 0), (188, 1, 1, 0)], [(183, 1, 0, 0), (345, 5, 0, 0), (163, 0,
  0, 0), (164, 1, 0, 0)], [(23, 1, 0, 1), (22, 2, 0, 1), (344, 0, 0, 0), (179, 0, 0, 0)], [(180, 2, 0, 0), (179, 2,
  0, 0), (176, 0, 0, 0), (343, 2, 0, 0)], [(26, 1, 0, 1), (24, 2, 0, 1), (180, 0, 0, 0), (343, 1, 0, 0)], [(346, 3,
  0, 0), (184, 2, 0, 0), (173, 0, 0, 0), (168, 1, 0, 0)], [(16, 1, 0, 1), (15, 2, 0, 1), (345, 0, 0, 0), (183, 0,
  0, 0)], [(185, 2, 0, 0), (346, 5, 0, 0), (181, 0, 0, 0), (182, 1, 0, 0)], [(189, 1, 0, 0), (191, 2, 0, 0), (342,
  0, 0, 0), (175, 1, 0, 0)], [(186, 2, 0, 0), (189, 2, 0, 0), (184, 0, 0, 0), (346, 2, 0, 0)], [(3, 1, 0, 1), (0,
  2, 0, 1), (186, 0, 0, 0), (346, 1, 0, 0)], [(343, 3, -1, 0), (176, 2, -1, 0), (152, 0, -1, 0), (153, 1, -1, 0)],
  [(1, 1, 0, 1), (7, 2, 0, 1), (190, 0, 0, 0), (189, 0, 0, 0)], [(212, 2, 0, 0), (237, 2, 0, 0), (225, 3, 0, 0),
  (194, 0, 0, 0), (195, 0, 0, 0), (213, 1, 0, 0)], [(214, 2, 0, 0), (227, 2, 0, 0), (232, 3, 0, 0), (200, 0, 0, 0),
  (201, 0, 0, 0), (217, 1, 0, 0)], [(235, 2, 0, 0), (216, 3, 0, 0), (215, 3, 0, 0), (222, 0, 0, 0), (206, 1, 0, 0),
  (218, 1, 0, 0)], [(236, 2, 0, 0), (221, 3, -1, 0), (220, 3, -1, 0), (211, 0, 0, 0), (192, 1, 0, 0), (224, 1, 0,
  0)], [(248, 2, 0, 0), (231, 3, 0, 0), (230, 3, 0, 0), (238, 0, 1, 0), (219, 1, 0, 0), (234, 1, 0, 0)], [(243, 2,
  0, 0), (260, 2, 0, 0), (256, 3, 0, 0), (228, 0, 0, 0), (229, 0, 0, 0), (247, 1, 0, 0)], [(259, 2, 0, 0), (254, 3,
  0, 0), (253, 3, 0, 0), (242, 0, 0, 0), (226, 1, 0, 0), (250, 1, 0, 0)], [(252, 2, 0, 0), (266, 2, 0, 0), (262, 3,
  0, 0), (239, 0, 0, 0), (240, 0, 0, 0), (249, 1, 0, 0)], [(255, 2, 0, 0), (275, 2, 0, 0), (269, 3, 0, 0), (244, 0,
  0, 0), (241, 0, 0, 0), (257, 1, 0, 0)], [(258, 2, 0, 0), (271, 2, 0, 0), (274, 3, 0, 0), (245, 0, 0, 0), (246, 0,
  0, 0), (265, 1, 1, 0)], [(279, 2, 0, 0), (293, 2, 0, 0), (290, 3, 0, 0), (263, 0, 0, 0), (264, 0, 0, 0), (276, 1,
  0, 0)], [(282, 2, 0, 0), (296, 2, 0, 0), (291, 3, 0, 0), (267, 0, 0, 0), (268, 0, 0, 0), (278, 1, 0, 0)], [(284,
  2, 0, 0), (302, 2, 0, 0), (297, 3, 0, 0), (272, 0, 0, 0), (273, 0, 0, 0), (295, 1, 1, 0)], [(301, 2, 0, 0), (289,
  3, 0, 0), (288, 3, 0, 0), (283, 0, 0, 0), (270, 1, 0, 0), (286, 1, 0, 0)], [(287, 2, 0, 0), (307, 2, 0, 0), (303,
  3, 0, 0), (280, 0, 0, 0), (277, 0, 0, 0), (285, 1, 0, 0)], [(322, 2, 0, 0), (300, 3, -1, 0), (299, 3, -1, 0),
  (310, 0, 0, 0), (292, 1, 0, 0), (312, 1, 0, 0)], [(210, 2, 1, 1), (318, 3, 0, 0), (317, 3, 0, 0), (325, 0, 1, 0),
  (298, 1, 0, 0), (314, 1, 0, 0)], [(316, 2, 0, 0), (203, 2, 0, 1), (205, 3, 0, 1), (304, 0, 0, 0), (305, 0, 0, 0),
  (313, 1, 0, 0)], [(320, 2, 0, 0), (198, 2, 0, 1), (202, 3, 0, 1), (308, 0, 0, 0), (309, 0, 0, 0), (315, 1, 0,
  0)], [(197, 2, 0, 1), (324, 3, 0, 0), (323, 3, 0, 0), (319, 0, 0, 0), (306, 1, 0, 0), (321, 1, 0, 0)]]⟩

/-- certificate for `J18` on `T347` -/
def cert_J18 : Cert where
  start := ⟨0, (0, 0), 0, 0⟩
  a := 1
  b := 0
  d := 1
  loop1 := [0, 0, 5, 3, 2, 3, 2, 2, 2, 0, 0, 0, 0, 1, 1, 4, 2, 3, 2, 3, 1, 2, 2, 3, 5, 3, 0, 0, 2, 3, 0, 0, 5, 3, 0, 3, 0, 3,
    2, 3, 4, 3, 1, 2, 2, 2, 2, 1, 0, 0, 0, 2, 3, 3, 2, 1, 1, 1, 0, 1, 0, 0, 2, 0, 0, 1]
  loop2 := [2, 2, 2, 1, 1, 2, 4, 3, 2, 3, 2, 0, 0, 2, 1, 1, 2, 2, 2, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 2, 1, 2, 1, 1, 3, 2, 1, 1,
    1, 2, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 5, 3, 2, 2, 1, 2, 1, 0, 1, 0, 1, 1, 1, 3, 2]
  loop3 := [0, 0, 5, 3, 0, 0, 2, 3, 0, 0, 5, 3, 0, 0, 2, 3, 2, 0, 0, 2, 1, 1, 2, 2, 2, 0, 0, 1, 0, 0, 2, 3, 0, 0, 1, 1, 0, 0,
    0, 1, 1, 0, 0, 3, 2, 2, 2, 2, 3, 1, 0, 1, 0, 1, 1, 1, 3, 2]
  loop4 := [0, 0, 5, 3, 2, 3, 2, 2, 2, 2, 1, 0, 0, 0, 0, 4, 2, 3, 2, 3, 1, 2, 2, 3, 3, 2, 1, 1, 1, 2, 2, 2, 2, 1, 0, 0, 0, 2,
    3, 3, 2, 1, 1, 1, 1, 2, 1, 1, 3, 2, 1, 1, 1, 2, 1, 1, 3, 2]
  tour := [0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 0, 1, 0, 3, 1, 3, 2, 3, 2, 3, 2, 3, 4, 1, 5, 3, 0, 0, 2, 3, 0, 0, 0, 2, 1, 1, 0, 0,
    0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 2, 3, 0, 2, 2, 2, 2, 1, 0, 1, 2, 3,
    1, 2, 1, 3, 2, 1, 0, 1, 1, 1, 0, 1, 2, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 3, 0, 2, 1, 2, 2, 0, 1, 3, 0, 1, 0, 2, 2,
    2, 2, 2, 3, 2, 0, 0, 4, 0, 5, 3, 2, 3, 2, 0, 2, 3, 3, 0, 4, 0, 5, 1, 0, 0, 0, 3, 0, 3, 1, 2, 2, 0, 1, 2, 0, 1, 1,
    2, 1, 2, 2, 1, 1, 1, 0, 1, 2, 3, 1, 2, 1, 0, 1, 1, 2, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 2, 3, 2, 3, 1, 2,
    1, 1, 1, 2, 1, 3, 2, 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0, 0, 3, 2, 2, 0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 1, 1, 1, 2, 1, 3,
    2, 1, 0, 1, 2, 2, 1, 2, 1, 1, 0, 2, 1, 1, 0, 1, 2, 2, 1, 0, 1, 2, 0, 3, 2, 1, 2, 3, 2, 3, 2, 3, 3, 2, 1, 1, 1, 2,
    1, 1, 3, 2, 1, 1, 1, 2, 2, 2, 2, 1, 0, 0, 0, 0, 1, 0, 3, 2, 2, 1, 1, 2, 2, 1, 0, 0, 3, 1, 3, 2, 2, 2, 3, 3, 2, 2,
    1, 0, 0, 0, 2, 1, 3, 1, 1, 1, 2, 5, 1, 2, 1, 0, 1, 1, 1, 2, 3, 1, 0, 2, 2, 2, 3, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0,
    0, 2, 3, 0, 0, 2, 0, 0, 0, 1, 2, 0, 3, 2, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0, 0, 1, 3, 2, 0, 2, 2, 0, 1, 1, 3, 2, 2, 3,
    2, 2, 1, 1, 1, 1, 2, 3, 2, 1, 1, 1, 1, 2, 2, 3, 2, 3, 0, 0, 1, 2, 2, 3, 5, 3, 0, 3, 0, 3, 1, 1, 1, 3, 0, 0, 2, 2,
    0, 0, 2, 3, 0, 0, 0, 1, 2, 3, 2, 3, 0, 0, 2, 3, 0, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 2, 0, 3, 1, 1, 1, 3, 0, 0, 2, 2,
    0, 0, 2, 3, 5, 1, 4, 3, 2, 3, 2, 0, 0, 2, 1, 1, 1, 0, 1, 2, 3, 1, 2, 1, 0, 2, 2, 0, 3, 2, 2, 2, 2, 4, 0, 3, 2, 1,
    2, 1, 2, 0, 3, 2, 0, 1, 2, 0, 1, 0, 3, 0, 0, 0, 0, 1, 2, 3, 2, 3, 0, 0, 2, 3, 4, 3, 1, 2, 2, 3, 1, 2, 0, 0, 2, 3,
    1, 1, 1, 2, 4, 3, 1, 3, 2, 1, 2, 3, 0, 1, 2, 2, 2, 3, 5, 3, 0, 0, 2, 3, 2, 3, 1, 2, 1, 1, 0, 1, 1, 1, 3, 2, 2, 3,
    0, 1, 0, 0, 5, 3, 0, 0, 2, 0, 0, 5, 3, 2, 2, 0, 3, 1, 0, 0, 3, 0, 2, 2, 2, 1, 2, 2, 1, 0, 1, 0, 2, 0, 3, 1, 1, 2,
    3, 1, 0, 2, 2, 2, 3, 4, 2, 1, 3, 1, 3, 1, 0, 2, 0, 2, 2, 0, 1, 1, 3, 2, 2, 5, 3, 0, 3, 1, 1, 2, 0, 0, 2, 1, 1, 1,
    0, 1, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 1, 0, 2, 0, 3, 1,
    1, 2, 3, 1, 0, 0, 2, 1, 1, 3, 2, 2, 1, 0, 0, 1, 3, 2, 0, 0, 0, 5, 3, 0, 3, 2, 2, 2, 3, 0, 0, 2, 3, 2, 2, 3, 2, 1,
    2, 0, 3, 0, 0, 2, 1, 2, 1, 1, 0, 1, 1, 1, 3, 2, 2, 3, 1, 2, 2, 3, 3, 2, 1, 2, 0, 3, 2, 2, 2, 3, 1, 1, 1, 2, 4, 3,
    2, 2, 0, 1, 0, 1, 2, 1, 0, 1, 1, 0, 0, 3, 2, 2, 1, 2, 2, 2, 3, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 0, 0,
    0, 4, 2, 1, 3, 0, 0, 0, 0, 3, 2, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 3, 2, 2, 0, 1, 0, 0, 5, 3, 0, 0, 2, 3, 0, 0, 1, 1,
    0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 2, 1, 1, 2, 1, 2, 2, 0, 0, 0, 3, 0, 3, 1, 2, 2, 0, 1, 1, 1, 0, 1, 1, 1,
    0, 0, 1, 0, 1, 0, 0, 2, 1, 1, 1, 0, 3, 1, 2, 2, 0, 2, 3, 4, 2, 2, 2, 1, 0, 2, 3, 2, 2, 2, 2, 4, 2, 1, 1, 2, 2, 3,
    1, 2, 2, 1, 0, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 2, 2, 3, 1, 3, 3, 1, 0, 1, 0, 0, 0, 1, 3, 2, 0, 2, 1, 1,
    1, 1, 2, 5, 3, 2, 2, 3, 2, 3, 2, 3, 5, 3, 0, 0, 2, 3, 2, 0, 0, 4, 2, 1, 3, 1, 3, 1, 0, 2, 2, 0, 1, 0, 0, 0, 0, 3,
    2, 3, 1, 2, 2, 3, 5, 3, 0, 3, 0, 3, 2, 3, 0, 0, 0, 1, 0, 1, 1, 4, 2, 2, 2, 1, 2, 0, 3, 2, 2]

/-! ### Results -/

set_option maxRecDepth 100000

theorem valid_J18 : J18.Valid := by decide +kernel

theorem valid_T347 : T347.Valid := by decide +kernel

theorem planeRoller_J18 : PlaneRoller J18 T347 :=
  planeRoller_of_check cert_J18 (by decide +kernel)

end GM67

#print axioms GM67.planeRoller_of_check
#print axioms GM67.valid_J18
#print axioms GM67.valid_T347
#print axioms GM67.planeRoller_J18
