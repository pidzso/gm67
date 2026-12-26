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

/-! ### Rolls can be reversed, and what a plane roller needs

By hand, for every solid and tiling. The first part of this file, up to here, is the text of
`gen/prelude.lean`. Section 2.2 of the paper says "Rolls can be reversed" and "In this case every tile has the shape of
a face of P". Both are proved here in the model. -/

theorem mod_sub_add {n r i : ℕ} (hr : r < n) (hi : i < n) : ((r + n - i) % n + i) % n = r := by
  rcases Nat.lt_or_ge (r + n - i) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    have e : r + n - i + i = r + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have h2 : (r + n - i) % n = r + n - i - n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    have e : r + n - i - n + i = r := by omega
    rw [e, Nat.mod_eq_of_lt hr]

theorem mod_add_sub {m b j : ℕ} (hb : b < m) (hj : j < m) : ((b + j) % m + m - j) % m = b := by
  rcases Nat.lt_or_ge (b + j) m with h | h
  · rw [Nat.mod_eq_of_lt h]
    have e : b + j + m - j = b + m := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have h2 : (b + j) % m = b + j - m := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    have e : b + j - m + m - j = b := by omega
    rw [e, Nat.mod_eq_of_lt hb]

theorem Placement.eq_of {p q : Placement} (h1 : p.tile = q.tile) (h2 : p.offset = q.offset) (h3 : p.face = q.face)
    (h4 : p.rot = q.rot) : p = q := by
  cases p; cases q; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

/-- **Rolls can be reversed** (Section 2.2). On a valid solid and a valid tiling the roll back over the same edge is a
valid roll and leads to the placement from which the solid came. Only the gluing of the edges in pairs is used. -/
theorem Roll.symm {S : Solid} {T : Tiling} (hS : S.Valid) (hT : T.Valid) {p q : Placement} (h : Roll S T p q) :
    Roll S T q p := by
  obtain ⟨hp, hq, i, hi, rfl⟩ := h
  obtain ⟨hpt, hpf, hpr, hps⟩ := hp
  have hi' : i < S.sides p.face := by rw [hps]; exact hi
  have hfe : p.faceEdge S i < S.sides p.face := Nat.mod_lt _ (by omega)
  have eT := hT.2.1 p.tile hpt i hi
  simp only [Tiling.EdgeOK] at eT
  obtain ⟨-, t2, -, t4⟩ := eT
  obtain ⟨-, s2, -, s4⟩ := hS.2.1 p.face hpf (p.faceEdge S i) hfe
  have hqs : S.sides (S.across p.face (p.faceEdge S i)).1 = T.sides (T.across p.tile i).1 := hq.2.2.2
  have fe : (rollOver S T p i).faceEdge S (T.across p.tile i).2.1 = (S.across p.face (p.faceEdge S i)).2 :=
    mod_add_sub s2 (by rw [hqs]; exact t2)
  have e2 : (p.faceEdge S i + i) % S.sides p.face = p.rot := mod_sub_add hpr hi'
  refine ⟨hq, ⟨hpt, hpf, hpr, hps⟩, (T.across p.tile i).2.1, t2, Placement.eq_of ?_ ?_ ?_ ?_⟩
  · show p.tile = (T.across (T.across p.tile i).1 (T.across p.tile i).2.1).1
    rw [t4]
  · show p.offset = (p.offset.1 + (T.across p.tile i).2.2.1 +
        (T.across (T.across p.tile i).1 (T.across p.tile i).2.1).2.2.1,
      p.offset.2 + (T.across p.tile i).2.2.2 + (T.across (T.across p.tile i).1 (T.across p.tile i).2.1).2.2.2)
    rw [t4]
    ext <;> simp
  · show p.face = (S.across (S.across p.face (p.faceEdge S i)).1
        ((rollOver S T p i).faceEdge S (T.across p.tile i).2.1)).1
    rw [fe, s4]
  · show p.rot = ((S.across (S.across p.face (p.faceEdge S i)).1
        ((rollOver S T p i).faceEdge S (T.across p.tile i).2.1)).2 +
        (T.across (T.across p.tile i).1 (T.across p.tile i).2.1).2.1) %
      S.sides (S.across (S.across p.face (p.faceEdge S i)).1
        ((rollOver S T p i).faceEdge S (T.across p.tile i).2.1)).1
    rw [fe, s4, t4]
    exact e2.symm

/-- Reachability by valid rolls is symmetric: the placements reached from `p` form a component of the rolling graph. -/
theorem reach_symm {S : Solid} {T : Tiling} (hS : S.Valid) (hT : T.Valid) {p q : Placement}
    (h : Relation.ReflTransGen (Roll S T) p q) : Relation.ReflTransGen (Roll S T) q p := by
  induction h with
  | refl => exact .refl
  | tail _ r ih => exact (Relation.ReflTransGen.single (r.symm hS hT)).trans ih

/-- A placement that is reached from a placement that fits also fits. -/
theorem fits_of_reach {S : Solid} {T : Tiling} {p q : Placement} (hp : Fits S T p)
    (h : Relation.ReflTransGen (Roll S T) p q) : Fits S T q := by
  induction h with
  | refl => exact hp
  | tail _ r _ => exact r.2.1

/-- The start does not matter inside a component: if every tile of the plane is reached from `p`, it is reached from
every placement `p'` that is reached from `p`. So `PlaneRoller S T` says that some component of the rolling graph
meets every tile, as in Section 2.2. -/
theorem reach_all_of_reach {S : Solid} {T : Tiling} (hS : S.Valid) (hT : T.Valid) {p p' : Placement}
    (h : Relation.ReflTransGen (Roll S T) p p')
    (H : ∀ t < T.count, ∀ v : ℤ × ℤ, ∃ q, Relation.ReflTransGen (Roll S T) p q ∧ q.tile = t ∧ q.offset = v) :
    ∀ t < T.count, ∀ v : ℤ × ℤ, ∃ q, Relation.ReflTransGen (Roll S T) p' q ∧ q.tile = t ∧ q.offset = v := by
  intro t ht v
  obtain ⟨q, hq, h1, h2⟩ := H t ht v
  exact ⟨q, (reach_symm hS hT h).trans hq, h1, h2⟩

/-- **Every tile has the shape of a face** (Section 2.2): on a tiling on which the solid is a plane roller every tile
class has as many sides as some face of the solid. -/
theorem PlaneRoller.tile_sides {S : Solid} {T : Tiling} (h : PlaneRoller S T) :
    ∀ t < T.count, ∃ f < S.count, S.sides f = T.sides t := by
  obtain ⟨p, hp, H⟩ := h
  intro t ht
  obtain ⟨q, hq, rfl, -⟩ := H t ht 0
  have hf := fits_of_reach hp hq
  exact ⟨q.face, hf.2.1, hf.2.2.2⟩

end GM67

#print axioms GM67.Roll.symm
#print axioms GM67.reach_symm
#print axioms GM67.reach_all_of_reach
#print axioms GM67.PlaneRoller.tile_sides
