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

/-! ### Checking that a solid is no plane roller -/

/-- `tab[t][f][r]`: a tile class that is never reached from face `f` with rotation `r` on tile class `t`. -/
def missed (tab : List (List (List ℕ))) (p : Placement) : ℕ := ((tab.getD p.tile []).getD p.face []).getD p.rot 0

/-- The table is constant along valid rolls, names existing tile classes, and never the class of the tile itself. -/
def missedB (S : Solid) (T : Tiling) (tab : List (List (List ℕ))) : Bool :=
  (List.range T.count).all fun t => (List.range S.count).all fun f =>
    !Nat.beq (S.sides f) (T.sides t) || (List.range (S.sides f)).all fun r =>
      Nat.blt (missed tab ⟨t, 0, f, r⟩) T.count && !Nat.beq (missed tab ⟨t, 0, f, r⟩) t &&
      (List.range (T.sides t)).all fun i =>
        !fitsB S T (rollOver S T ⟨t, 0, f, r⟩ i) ||
          Nat.beq (missed tab (rollOver S T ⟨t, 0, f, r⟩ i)) (missed tab ⟨t, 0, f, r⟩)

theorem fitsB_of_fits {S : Solid} {T : Tiling} {p : Placement} (h : Fits S T p) : fitsB S T p = true := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [fitsB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- A table that passes the check proves that from no placement every tile class is reached. -/
theorem not_planeRoller_of_missedB {S : Solid} {T : Tiling} (tab : List (List (List ℕ)))
    (h : missedB S T tab = true) : ¬ PlaneRoller S T := by
  have key : ∀ p, Fits S T p → missed tab p < T.count ∧ missed tab p ≠ p.tile ∧
      ∀ i < T.sides p.tile, Fits S T (rollOver S T p i) → missed tab (rollOver S T p i) = missed tab p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    simp only [missedB, List.all_eq_true, List.mem_range] at h
    have := h p.tile h1 p.face h2
    rw [h4, Bool.or_eq_true, List.all_eq_true] at this
    rcases this with h' | h'
    · simp at h'
    have := h' p.rot (List.mem_range.2 (h4 ▸ h3))
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq,
      Bool.not_eq_true'] at this
    obtain ⟨⟨a, b⟩, c⟩ := this
    refine ⟨a, fun e => ?_, fun i hi hf => ?_⟩
    · have e' : Nat.beq (missed tab p) p.tile = true := by rw [Nat.beq_eq]; exact e
      exact Bool.false_ne_true (b.symm.trans e')
    · rcases c i hi with c | c
      · exact absurd (fitsB_of_fits (S := S) (T := T) (p := rollOver S T ⟨p.tile, 0, p.face, p.rot⟩ i) hf) (by simp [c])
      · exact c
  rintro ⟨p, hp, H⟩
  obtain ⟨q, hq, hqt, -⟩ := H _ (key p hp).1 0
  have inv : Fits S T q ∧ missed tab q = missed tab p := by
    clear hqt
    induction hq with
    | refl => exact ⟨hp, rfl⟩
    | tail _ r ih =>
      obtain ⟨a, b, i, hi, rfl⟩ := r
      exact ⟨b, ((key _ a).2.2 i hi b).trans ih.2⟩
  exact (key q inv.1).2.1 (by rw [inv.2, hqt])

/-! ### Data
J35, the elongated triangular orthobicupola, on a tiling with 132 tiles per cell, on which J36 is no plane roller.
Written by `gen/generate.py`; do not edit by hand. -/

/-- face structure -/
def J35 : Solid := ⟨[
  [(9, 1), (10, 0), (16, 3)], [(11, 1), (9, 3), (13, 1)], [(14, 1), (13, 3), (16, 1)], [(10, 2), (17, 1), (19, 3)],
  [(17, 3), (11, 3), (18, 1)], [(18, 3), (14, 3), (19, 1)], [(19, 0), (17, 0), (18, 0)], [(9, 2), (16, 2), (13,
  2)], [(17, 2), (10, 1), (9, 0), (11, 0)], [(8, 2), (0, 0), (7, 0), (1, 1)], [(0, 1), (8, 1), (3, 0), (15, 2)],
  [(8, 3), (1, 0), (12, 0), (4, 1)], [(11, 2), (13, 0), (14, 0), (18, 2)], [(12, 1), (1, 2), (7, 2), (2, 1)], [(12,
  2), (2, 0), (15, 0), (5, 1)], [(14, 2), (16, 0), (10, 3), (19, 2)], [(15, 1), (2, 2), (7, 1), (0, 2)], [(6, 1),
  (3, 1), (8, 0), (4, 0)], [(6, 2), (4, 2), (12, 3), (5, 0)], [(6, 0), (5, 2), (15, 3), (3, 2)]]⟩

/-- face structure -/
def J36 : Solid := ⟨[
  [(8, 2), (10, 0), (12, 2)], [(13, 1), (12, 0), (15, 2)], [(16, 1), (15, 0), (10, 2)], [(9, 2), (17, 1), (19, 3)],
  [(17, 3), (11, 3), (18, 1)], [(18, 3), (14, 3), (19, 1)], [(19, 0), (17, 0), (18, 0)], [(12, 3), (10, 3), (15,
  3)], [(17, 2), (9, 1), (0, 0), (11, 0)], [(10, 1), (8, 1), (3, 0), (16, 2)], [(0, 1), (9, 0), (2, 2), (7, 1)],
  [(8, 3), (12, 1), (13, 0), (4, 1)], [(1, 1), (11, 1), (0, 2), (7, 0)], [(11, 2), (1, 0), (14, 0), (18, 2)], [(13,
  2), (15, 1), (16, 0), (5, 1)], [(2, 1), (14, 1), (1, 2), (7, 2)], [(14, 2), (2, 0), (9, 3), (19, 2)], [(6, 1),
  (3, 1), (8, 0), (4, 0)], [(6, 2), (4, 2), (13, 3), (5, 0)], [(6, 0), (5, 2), (16, 3), (3, 2)]]⟩

/-- 132 tiles per cell: 78 triangles, 54 squares, 0 hexagons -/
def T132 : Tiling := ⟨[
  [(1, 2, 0, 0), (2, 1, 0, 0), (3, 1, 0, 0)], [(4, 2, 0, 0), (5, 3, 0, 0), (0, 0, 0, 0), (6, 0, 0, 0)], [(7, 0, 0,
  0), (0, 1, 0, 0), (8, 2, 0, 0)], [(9, 2, 0, 0), (0, 2, 0, 0), (10, 2, 0, 0), (11, 2, 0, 0)], [(12, 0, 0, 0), (13,
  3, 0, 0), (1, 0, 0, 0), (14, 0, 0, 0)], [(13, 2, 0, 0), (15, 3, 0, 0), (8, 0, 0, 0), (1, 1, 0, 0)], [(1, 3, 0,
  0), (9, 1, 0, 0), (16, 2, 0, 0)], [(2, 0, 0, 0), (17, 3, 0, 0), (18, 0, 0, 0), (10, 0, 0, 0)], [(5, 2, 0, 0),
  (19, 1, 0, 0), (2, 2, 0, 0)], [(20, 1, 0, 0), (6, 1, 0, 0), (3, 0, 0, 0)], [(7, 3, 0, 0), (21, 1, 0, 0), (3, 2,
  0, 0)], [(22, 0, 0, 0), (23, 1, 0, 0), (3, 3, 0, 0)], [(4, 0, 0, 0), (24, 1, 0, 0), (25, 2, 0, 0)], [(26, 0, 0,
  0), (27, 3, 0, 0), (5, 0, 0, 0), (4, 1, 0, 0)], [(4, 3, 0, 0), (16, 1, 0, 0), (28, 2, 0, 0)], [(27, 2, 0, 0),
  (29, 0, 0, 0), (30, 0, 0, 0), (5, 1, 0, 0)], [(31, 1, 0, 0), (14, 1, 0, 0), (6, 2, 0, 0)], [(19, 0, 0, 0), (32,
  3, 0, 0), (33, 0, 0, 0), (7, 1, 0, 0)], [(7, 2, 0, 0), (33, 3, 0, 0), (34, 0, 0, 0), (35, 0, 0, 0)], [(17, 0, 0,
  0), (8, 1, 0, 0), (30, 2, 0, 0)], [(31, 2, 0, 0), (9, 0, 0, 0), (23, 0, 0, 0), (36, 1, 0, 0)], [(22, 1, 0, 0),
  (10, 1, 0, 0), (35, 2, 0, 0)], [(11, 0, 0, 0), (21, 0, 0, 0), (37, 0, 0, 0), (38, 1, 0, 0)], [(20, 2, 0, 0), (11,
  1, 0, 0), (39, 2, 0, 0)], [(40, 1, 0, 0), (12, 1, 0, 0), (28, 1, 0, 0), (41, 1, 0, 0)], [(42, 2, 0, 0), (26, 1,
  0, 0), (12, 2, 0, 0)], [(13, 0, 0, 0), (25, 1, 0, 0), (43, 2, 0, 0)], [(44, 0, 0, 0), (45, 0, 0, 0), (15, 0, 0,
  0), (13, 1, 0, 0)], [(46, 1, 0, 0), (24, 2, 0, 0), (14, 2, 0, 0)], [(15, 1, 0, 0), (47, 1, 0, 0), (48, 0, 0, 0)],
  [(15, 2, 0, 0), (49, 1, 0, 0), (19, 2, 0, 0)], [(46, 2, 0, 0), (16, 0, 0, 0), (20, 0, 0, 0), (50, 1, 0, 0)],
  [(49, 0, 0, 0), (51, 0, 0, 0), (52, 0, 0, 0), (17, 1, 0, 0)], [(17, 2, 0, 0), (52, 3, 0, 0), (53, 0, 0, 0), (18,
  1, 0, 0)], [(18, 2, 0, 0), (54, 1, 0, 0), (55, 1, 0, 0)], [(18, 3, 0, 0), (56, 1, 0, 0), (21, 2, 0, 0)], [(50, 2,
  0, 0), (20, 3, 0, 0), (57, 0, 0, 0), (58, 0, 0, 0)], [(22, 2, 0, 0), (56, 0, 0, 0), (59, 0, 0, 0), (60, 1, 0,
  0)], [(39, 0, 0, 0), (22, 3, 0, 0), (60, 0, 0, 0), (61, 1, 0, 0)], [(38, 0, 0, 0), (57, 1, 0, 0), (23, 2, 0, 0)],
  [(42, 3, 0, 0), (24, 0, 0, 0), (62, 2, 0, 0)], [(52, 2, 0, -1), (24, 3, 0, 0), (63, 2, 0, 0)], [(64, 2, 0, 0),
  (65, 3, 0, 0), (25, 0, 0, 0), (40, 0, 0, 0)], [(65, 2, 0, 0), (44, 1, 0, 0), (26, 2, 0, 0)], [(27, 0, 0, 0), (43,
  1, 0, 0), (66, 3, 0, 0)], [(27, 1, 0, 0), (67, 1, 0, 0), (47, 2, 0, 0)], [(63, 0, 0, 0), (28, 0, 0, 0), (31, 0,
  0, 0), (68, 1, 0, 0)], [(69, 3, 0, 0), (29, 1, 0, 0), (45, 2, 0, 0)], [(29, 2, 0, 0), (70, 2, 0, 0), (71, 2, 0,
  0), (49, 2, 0, 0)], [(32, 0, 0, 0), (30, 1, 0, 0), (48, 3, 0, 0)], [(68, 2, 0, 0), (31, 3, 0, 0), (36, 0, 0, 0),
  (72, 0, 0, 0)], [(32, 1, 0, 0), (71, 1, 0, 0), (73, 2, 0, 0)], [(32, 2, 0, 0), (62, 0, 0, 1), (41, 0, 0, 1), (33,
  1, 0, 0)], [(33, 2, 0, 0), (63, 1, 0, 1), (54, 2, 0, 0)], [(68, 0, 0, 1), (34, 1, 0, 0), (53, 2, 0, 0)], [(56, 2,
  0, 0), (34, 2, 0, 0), (74, 2, 0, 0), (75, 2, 0, 0)], [(37, 1, 0, 0), (35, 1, 0, 0), (55, 0, 0, 0)], [(36, 2, 0,
  0), (39, 1, 0, 0), (76, 2, 0, 0)], [(36, 3, 0, 0), (77, 0, 0, 0), (78, 2, 0, 0)], [(37, 2, 0, 0), (75, 1, 0, 0),
  (79, 2, 0, 0)], [(38, 2, 0, 0), (37, 3, 0, 0), (80, 0, 0, 0), (81, 1, 0, 0)], [(76, 0, 0, 0), (38, 3, 0, 0), (81,
  0, 0, 0), (82, 0, 0, 0)], [(52, 1, 0, -1), (73, 1, 0, -1), (40, 2, 0, 0)], [(46, 0, 0, 0), (53, 1, 0, -1), (41,
  2, 0, 0)], [(83, 2, 0, 0), (84, 3, 0, 0), (42, 0, 0, 0), (73, 0, 0, -1)], [(84, 2, 0, 0), (85, 0, 0, 0), (43, 0,
  0, 0), (42, 1, 0, 0)], [(85, 2, 0, 0), (86, 2, 0, 0), (67, 2, 0, 0), (44, 2, 0, 0)], [(87, 3, 0, 0), (45, 1, 0,
  0), (66, 2, 0, 0)], [(54, 0, 0, -1), (46, 3, 0, 0), (50, 0, 0, 0), (74, 0, 0, -1)], [(87, 2, 0, 0), (88, 3, 0,
  0), (70, 0, 0, 0), (47, 0, 0, 0)], [(69, 2, 0, 0), (89, 1, 0, 0), (48, 1, 0, 0)], [(83, 3, 0, 1), (51, 1, 0, 0),
  (48, 2, 0, 0)], [(50, 3, 0, 0), (78, 1, 0, 0), (90, 2, 0, 0)], [(64, 3, 0, 1), (62, 1, 0, 1), (51, 2, 0, 0)],
  [(68, 3, 0, 1), (90, 1, 0, 1), (55, 2, 0, 0)], [(91, 0, 0, 0), (59, 1, 0, 0), (55, 3, 0, 0)], [(61, 0, 0, 0),
  (77, 1, 0, 0), (57, 2, 0, 0)], [(58, 1, 0, 0), (76, 1, 0, 0), (92, 1, 0, 0), (93, 1, 0, 0)], [(94, 1, 0, 0), (72,
  1, 0, 0), (58, 2, 0, 0)], [(95, 0, 0, 0), (80, 1, 0, 0), (59, 2, 0, 0)], [(60, 2, 0, 0), (79, 1, 0, 0), (96, 2,
  0, 0)], [(61, 2, 0, 0), (60, 3, 0, 0), (97, 0, 0, 0), (98, 0, 0, 0)], [(61, 3, 0, 0), (99, 1, 0, 0), (92, 2, 0,
  0)], [(89, 0, 0, -1), (100, 3, 0, 0), (64, 0, 0, 0), (71, 0, 0, -1)], [(100, 2, 0, 0), (101, 0, 0, 0), (65, 0, 0,
  0), (64, 1, 0, 0)], [(65, 1, 0, 0), (102, 1, 0, 0), (66, 0, 0, 0)], [(103, 2, 0, 0), (104, 1, 0, 0), (66, 1, 0,
  0)], [(104, 0, 0, 0), (105, 3, 0, 0), (69, 0, 0, 0), (67, 0, 0, 0)], [(105, 2, 0, 0), (106, 0, 0, 0), (107, 0, 0,
  0), (69, 1, 0, 0)], [(83, 0, 0, 1), (70, 1, 0, 0), (107, 2, 0, 0)], [(91, 1, 0, -1), (74, 1, 0, -1), (72, 2, 0,
  0)], [(75, 0, 0, 0), (90, 0, 0, 1), (94, 0, 0, 1), (95, 1, 0, 0)], [(108, 1, 0, 0), (77, 2, 0, 0), (82, 2, 0,
  0)], [(94, 2, 0, 0), (77, 3, 0, 0), (109, 2, 0, 0)], [(91, 2, 0, -1), (78, 0, 0, 0), (93, 0, 0, 0), (110, 1, 0,
  0)], [(79, 0, 0, 0), (91, 3, 0, 0), (110, 0, 0, 1), (111, 1, 0, 0)], [(111, 0, 0, 0), (97, 1, 0, 0), (80, 2, 0,
  0)], [(81, 2, 0, 0), (96, 1, 0, 0), (112, 1, 0, 0)], [(81, 3, 0, 0), (113, 1, 0, 0), (99, 2, 0, 0)], [(114, 1, 0,
  0), (82, 1, 0, 0), (98, 2, 0, 0)], [(115, 0, 0, 0), (116, 0, 0, 0), (84, 0, 0, 0), (83, 1, 0, 0)], [(84, 1, 0,
  0), (117, 1, 0, 0), (102, 2, 0, 0)], [(103, 3, 0, 0), (85, 1, 0, 0), (101, 2, 0, 0)], [(118, 2, 0, 0), (119, 3,
  0, 0), (86, 0, 0, 0), (102, 0, 0, 0)], [(87, 0, 0, 0), (86, 1, 0, 0), (120, 2, 0, 0)], [(121, 0, 0, 0), (122, 0,
  0, 0), (88, 0, 0, 0), (87, 1, 0, 0)], [(88, 1, 0, 0), (123, 1, 0, 0), (124, 0, 0, 0)], [(88, 2, 0, 0), (115, 1,
  0, 1), (89, 2, 0, 0)], [(109, 0, 0, 0), (92, 0, 0, 0), (114, 0, 0, 0), (125, 1, 0, 0)], [(108, 0, 0, 0), (126, 1,
  0, 0), (93, 2, 0, 0)], [(95, 2, 0, -1), (94, 3, 0, 0), (126, 0, 0, 0), (127, 1, 0, 0)], [(96, 0, 0, 0), (95, 3,
  0, 0), (127, 0, 0, 1), (128, 0, 0, 0)], [(113, 2, 0, 0), (97, 2, 0, 0), (128, 2, 0, 0), (121, 2, -1, 1)], [(119,
  1, -1, 1), (98, 1, 0, 0), (112, 0, 0, 0)], [(108, 2, 0, 0), (99, 0, 0, 0), (119, 0, -1, 1), (118, 1, -1, 1)],
  [(100, 0, 0, 0), (107, 1, 0, -1), (124, 3, 0, -1)], [(100, 1, 0, 0), (129, 1, 0, 0), (117, 2, 0, 0)], [(118, 3,
  0, 0), (101, 1, 0, 0), (116, 2, 0, 0)], [(125, 2, 1, -1), (114, 3, 1, -1), (103, 0, 0, 0), (117, 0, 0, 0)],
  [(114, 2, 1, -1), (113, 0, 1, -1), (120, 0, 0, 0), (103, 1, 0, 0)], [(119, 2, 0, 0), (121, 1, 0, 0), (104, 2, 0,
  0)], [(105, 0, 0, 0), (120, 1, 0, 0), (112, 3, 1, -1)], [(105, 1, 0, 0), (128, 1, 1, -1), (123, 2, 0, 0)], [(127,
  3, 1, 0), (106, 1, 0, 0), (122, 2, 0, 0)], [(106, 2, 0, 0), (130, 2, 0, 0), (129, 2, 0, 1), (115, 2, 0, 1)],
  [(131, 0, 0, 0), (108, 3, 0, 0), (118, 0, -1, 1), (129, 0, -1, 1)], [(110, 2, 0, 0), (109, 1, 0, 0), (131, 2, 0,
  0)], [(111, 2, 0, -1), (110, 3, 0, 0), (130, 0, -1, 0), (123, 0, -1, 0)], [(111, 3, 0, 0), (122, 1, -1, 1), (112,
  2, 0, 0)], [(125, 3, 1, -1), (116, 1, 0, 0), (124, 2, 0, -1)], [(127, 2, 1, 0), (131, 1, 1, 0), (124, 1, 0, 0)],
  [(125, 0, 0, 0), (130, 1, -1, 0), (126, 2, 0, 0)]]⟩

/-- certificate for `J35` on `T132` -/
def cert_J35 : Cert where
  start := ⟨0, (0, 0), 0, 1⟩
  a := 1
  b := 0
  d := 1
  loop1 := [2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 2, 2, 3, 3, 1, 1, 0, 1, 1, 0, 2, 0, 0, 3, 0, 0, 1, 0, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1,
    1, 0, 2, 1]
  loop2 := [2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2, 2, 3, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3, 3, 0, 1, 0, 0, 1, 0, 0, 3, 3, 2, 3, 0, 3,
    3, 3, 2, 1]
  loop3 := [2, 2, 0, 1, 1, 0, 2, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 3, 2, 2, 2, 0, 0, 0, 3, 3, 2, 3, 0, 3, 3, 0,
    1, 2, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2, 2, 0, 0, 3, 0, 3, 2, 3, 0, 2, 3, 3, 0, 0, 1, 2, 0, 2,
    2, 1, 2, 1, 0, 0, 1, 1, 2, 1, 2, 2, 0, 2, 2, 3, 1, 2, 0, 2, 2, 1, 2, 3, 0, 2, 3, 3, 0, 0, 1, 2, 0, 2, 2, 1, 2, 1,
    0, 0, 1, 1, 2, 1, 2, 2, 0, 2, 2, 3, 1, 3, 0, 0, 3, 3, 2, 2, 2, 0, 0, 0, 3, 3, 2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2,
    2, 2, 0, 1, 2, 2, 3, 3, 1, 3, 0, 3, 3, 2, 2, 0, 0, 3, 0, 3, 2, 3, 0, 2, 3, 3, 0, 0, 1, 2, 0, 2, 2, 1, 2, 1, 0, 0,
    1, 1, 2, 1, 2, 2, 0, 2, 2, 3, 1, 2, 0, 2, 2, 1, 2, 3, 0, 2, 3, 3, 0, 0, 1, 2, 0, 2, 2, 1, 2, 1, 0, 0, 1, 1, 2, 1,
    2, 2, 0, 2, 2, 3, 1, 3, 0, 0, 3, 3, 2, 2, 2, 0, 0, 0, 3, 3, 2, 3, 0, 3, 3, 0, 1, 2, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3,
    3, 0, 1, 3, 0, 3, 3, 2, 2, 0, 0, 3, 0, 3, 2, 3, 0, 2, 3, 3, 0, 0, 1, 0, 0, 0, 0, 3, 2, 1, 0, 0, 1, 0, 2, 1, 0, 1,
    1, 1, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0, 2, 0, 0, 3, 0, 0, 1, 0, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1,
    1, 0, 2, 2, 0, 1, 2, 2, 3, 3, 1, 1, 0, 1, 1, 0, 2, 0, 0, 3, 0, 0, 1, 0, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2,
    0, 1, 1, 0, 2, 2, 0, 1, 2, 2, 3, 3, 1, 1, 0, 1, 1, 0, 2, 0, 0, 3, 0, 0, 1, 0, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0,
    2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 2, 2, 3, 3, 1, 1, 0, 1, 1, 0, 2, 0, 0, 3, 0, 0, 1, 0, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1,
    1, 0, 2, 1]
  loop4 := [2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2, 2, 3, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3, 3, 0, 1, 0, 0, 1, 0, 0, 3, 3, 2, 3, 0, 3,
    3, 3, 2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2, 2, 3, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3, 3, 0, 1, 0, 0, 1, 0, 0, 3, 3, 2, 3,
    0, 3, 3, 3, 2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2, 2, 3, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3, 3, 0, 1, 0, 0, 1, 0, 0, 3, 3,
    2, 3, 0, 3, 3, 3, 2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2, 2, 3, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3, 3, 0, 1, 3, 0, 3, 3, 2,
    2, 0, 0, 3, 3, 2, 2, 3, 0, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 0, 2, 1, 1, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1, 0, 1, 1, 2,
    1, 1, 0, 1, 1, 0, 2, 0, 0, 3, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 2, 1, 2, 1, 0, 0, 1, 1, 2, 2, 1, 0, 0, 0,
    0, 3, 2, 0, 0, 0, 3, 3, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 3, 2, 0,
    0, 0, 3, 3, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1, 0, 1, 1, 2, 1, 0, 0, 1, 0, 0,
    3, 3, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 2, 1, 2, 1, 0, 0, 1, 1, 2, 2, 1, 0, 0, 0, 0, 3, 2, 0, 0, 0,
    3, 3, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 3, 2, 0, 0, 0, 3, 3, 2, 2,
    2, 0, 0, 0, 0, 1, 1, 1, 0, 2, 1, 1, 0, 0, 2, 2, 0, 2, 1, 1, 2, 1, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0, 2, 0, 0, 3, 0, 0,
    1, 1, 1, 1, 0, 1, 1, 0, 2, 2, 0, 1, 2, 1, 2, 1, 0, 0, 1, 1, 2, 2, 1, 2, 0, 2, 2, 1, 2, 3, 0, 2, 3, 2, 2, 3, 0, 3,
    3, 3, 2, 1]
  tour := [0, 1, 0, 0, 0, 2, 1, 2, 0, 3, 3, 2, 2, 2, 0, 0, 0, 1, 1, 0, 2, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 3, 2, 0, 0, 0, 3, 0, 0, 3, 2, 2, 0, 3, 0, 2, 2, 2, 0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 0, 2, 3, 2, 0, 1, 0, 0, 2, 0,
    0, 2, 0, 1, 2, 2, 0, 2, 1, 1, 0, 3, 2, 3, 1, 3, 0, 1, 0, 0, 3, 0, 0, 3, 2, 2, 2, 0, 2, 2, 0, 0, 0, 2, 2, 2, 2, 0,
    0, 0, 0, 1, 0, 2, 3, 3, 0, 1, 2, 1, 2, 2, 0, 0, 0, 2, 1, 2, 0, 3, 0, 3, 2, 1, 0, 3, 0, 0, 0, 3, 2, 1, 0, 3, 0, 2,
    2, 0, 0, 0, 3, 3, 2, 3, 0, 1, 0, 3, 3, 0, 1, 2, 0, 0, 0, 1, 1, 3, 0, 3, 3, 2, 0, 1, 0, 0, 0, 2, 1, 2, 1, 1, 0, 3,
    0, 0, 1, 2, 0, 3, 2, 3, 0, 2, 1, 1, 0, 2, 0, 1, 2, 3, 0, 3, 2, 2, 0, 0, 3, 0, 1, 0, 0, 2, 0, 1, 0, 0, 3, 0, 0, 3,
    2, 3, 0, 3, 3, 3, 2, 3, 0, 1, 0, 3, 2, 3, 0, 0, 1, 0, 2, 2, 0, 1, 1, 0, 2, 2, 0, 1, 2, 2, 3, 3, 1, 3, 0, 3, 3, 2,
    2, 3, 0, 3, 1, 0, 2, 0, 0, 3, 0, 3, 2, 0, 0, 2, 0, 1, 2, 3, 0, 2, 3, 2, 0, 3, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 3,
    2, 0, 2, 1, 0, 0, 1, 0, 2, 0, 0, 2, 0, 3, 0, 3, 0, 0, 1, 1, 1, 1, 0, 3, 0, 1, 1, 1, 0, 0, 2, 2, 0, 1, 1, 1, 0, 0,
    2, 2, 0, 1, 2, 1, 0, 2, 3, 3, 1, 3, 0, 1, 0, 3, 3, 3, 0, 1, 1, 2, 1, 1, 0, 1, 1, 0, 2, 1, 0, 1, 0, 1, 0, 0, 3, 3,
    2, 1, 0, 1, 1, 2, 1, 2, 0, 3, 2, 2, 1, 1, 2, 3, 0, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 2, 0, 2, 2, 1, 2, 1, 0, 3, 0, 2,
    2, 2, 0, 2, 1, 2]

/-- for each tile class, face and rotation a tile class that `J36` never reaches on `T132` -/
def missed_J36 : List (List (List ℕ)) := [
  [[16, 16, 16], [16, 16, 16], [16, 16, 16], [16, 16, 16], [16, 16, 16], [16, 16, 16], [16, 16, 16], [16, 16, 16],
  [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 0, 0, 0], [16, 0, 0, 0],
  [16, 16, 16, 0], [0, 16, 0, 0], [16, 16, 16, 0], [0, 0, 0, 16], [0, 16, 0, 0], [16, 16, 16, 0], [0, 0, 0, 16],
  [0, 16, 16, 16], [0, 16, 16, 16], [0, 16, 16, 16]], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16,
  0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [],
  [], [], [], [], [0, 0, 0, 16], [0, 0, 0, 16], [16, 16, 16, 16], [16, 0, 0, 0], [16, 16, 16, 16], [0, 0, 16, 0],
  [16, 0, 0, 0], [16, 16, 16, 16], [0, 0, 16, 0], [16, 16, 16, 16], [16, 16, 16, 16], [16, 16, 16, 16]], [[], [],
  [], [], [], [], [], [], [0, 0, 16, 0], [0, 0, 16, 0], [0, 0, 16, 16], [0, 0, 0, 16], [0, 0, 16, 16], [0, 16, 0,
  0], [0, 0, 0, 16], [0, 0, 16, 16], [0, 16, 0, 0], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16]], [[], [], [],
  [], [], [], [], [], [0, 16, 16, 16], [0, 16, 16, 16], [0, 0, 16, 0], [16, 0, 16, 16], [0, 0, 16, 0], [16, 16, 16,
  0], [16, 0, 16, 16], [0, 0, 16, 0], [16, 16, 16, 0], [0, 0, 0, 16], [0, 0, 0, 16], [0, 0, 0, 16]], [[0, 0, 16],
  [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [],
  [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 16, 16, 0], [0, 16, 16, 0], [0, 0, 16, 16], [0, 0,
  16, 16], [0, 0, 16, 16], [16, 16, 0, 0], [0, 0, 16, 16], [0, 0, 16, 16], [16, 16, 0, 0], [16, 0, 0, 16], [16, 0,
  0, 16], [16, 0, 0, 16]], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [0, 0, 0], [0,
  0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0,
  16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 16, 0],
  [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [],
  [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16,
  16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 0, 16], [16, 0, 16], [16, 0, 16],
  [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [],
  []], [[], [], [], [], [], [], [], [], [16, 16, 0, 16], [16, 16, 0, 16], [0, 0, 0, 0], [16, 16, 16, 0], [0, 0, 0,
  0], [16, 0, 16, 16], [16, 16, 16, 0], [0, 0, 0, 0], [16, 0, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [16, 16, 16], [16, 16, 16], [], [], [],
  [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 0, 0, 16], [16, 0, 0, 16], [16, 16, 0,
  0], [16, 16, 0, 0], [16, 16, 0, 0], [0, 0, 16, 16], [16, 16, 0, 0], [16, 16, 0, 0], [0, 0, 16, 16], [0, 16, 16,
  0], [0, 16, 16, 0], [0, 16, 16, 0]], [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0,
  0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 16, 0, 16],
  [16, 16, 0, 16], [16, 0, 0, 0], [16, 16, 16, 0], [16, 0, 0, 0], [16, 0, 16, 16], [16, 16, 16, 0], [16, 0, 0, 0],
  [16, 0, 16, 16], [0, 16, 0, 0], [0, 16, 0, 0], [0, 16, 0, 0]], [[], [], [], [], [], [], [], [], [16, 0, 0, 16],
  [16, 0, 0, 16], [0, 16, 16, 0], [16, 16, 0, 0], [0, 16, 16, 0], [0, 0, 16, 16], [16, 16, 0, 0], [0, 16, 16, 0],
  [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16]], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0],
  [0, 0, 16], [0, 0, 16], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [],
  [], [], [], [], [0, 0, 0, 16], [0, 0, 0, 16], [16, 16, 0, 0], [16, 0, 0, 0], [16, 16, 0, 0], [0, 0, 16, 0], [16,
  0, 0, 0], [16, 16, 0, 0], [0, 0, 16, 0], [0, 16, 16, 0], [0, 16, 16, 0], [0, 16, 16, 0]], [[0, 0, 16], [0, 0,
  16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [],
  [], [], [], []], [[], [], [], [], [], [], [], [], [0, 16, 16, 0], [0, 16, 16, 0], [16, 0, 0, 16], [0, 0, 16, 16],
  [16, 0, 0, 16], [16, 16, 0, 0], [0, 0, 16, 16], [16, 0, 0, 16], [16, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0, 0],
  [16, 16, 0, 0]], [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16,
  16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 0, 0, 0], [0, 0, 0,
  0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0],
  [16, 16, 16, 16], [16, 16, 16, 16], [16, 16, 16, 16]], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0,
  16], [0, 0, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 0, 0], [0, 0,
  0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [],
  []], [[], [], [], [], [], [], [], [], [0, 16, 16, 0], [0, 16, 16, 0], [16, 0, 0, 16], [0, 0, 16, 16], [16, 0, 0,
  16], [16, 16, 0, 0], [0, 0, 16, 16], [16, 0, 0, 16], [16, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0,
  0]], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16],
  [], [], [], [], [], [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16,
  16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 0, 16], [16,
  0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [],
  [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 16, 16, 0], [16, 16, 16, 0], [0, 0, 0, 0], [0, 16,
  16, 16], [0, 0, 0, 0], [16, 16, 0, 16], [0, 16, 16, 16], [0, 0, 0, 0], [16, 16, 0, 16], [0, 0, 0, 0], [0, 0, 0,
  0], [0, 0, 0, 0]], [[], [], [], [], [], [], [], [], [0, 0, 16, 0], [0, 0, 16, 0], [16, 0, 0, 16], [0, 0, 0, 16],
  [16, 0, 0, 16], [0, 16, 0, 0], [0, 0, 0, 16], [16, 0, 0, 16], [0, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0, 0], [16,
  16, 0, 0]], [[], [], [], [], [], [], [], [], [0, 16, 16, 16], [0, 16, 16, 16], [0, 0, 0, 0], [16, 0, 16, 16], [0,
  0, 0, 0], [16, 16, 16, 0], [16, 0, 16, 16], [0, 0, 0, 0], [16, 16, 16, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0,
  0]], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16],
  [], [], [], [], [], [], [], [], [], [], [], []], [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0],
  [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [],
  [], [], [0, 16, 0, 0], [0, 16, 0, 0], [0, 16, 16, 0], [0, 0, 16, 0], [0, 16, 16, 0], [16, 0, 0, 0], [0, 0, 16,
  0], [0, 16, 16, 0], [16, 0, 0, 0], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16]], [[], [], [], [], [], [], [],
  [], [16, 0, 0, 16], [16, 0, 0, 16], [16, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0, 0], [0, 0, 16, 16], [16, 16, 0,
  0], [16, 16, 0, 0], [0, 0, 16, 16], [0, 16, 16, 0], [0, 16, 16, 0], [0, 16, 16, 0]], [[], [], [], [], [], [], [],
  [], [16, 16, 0, 16], [16, 16, 0, 16], [0, 0, 0, 0], [16, 16, 16, 0], [0, 0, 0, 0], [16, 0, 16, 16], [16, 16, 16,
  0], [0, 0, 0, 0], [16, 0, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 0], [0, 0, 0], [0, 0, 0],
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 0,
  16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [],
  [], [], [], [], [], [], [], []], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0],
  [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0,
  16, 0, 0], [0, 16, 0, 0], [0, 16, 16, 0], [0, 0, 16, 0], [0, 16, 16, 0], [16, 0, 0, 0], [0, 0, 16, 0], [0, 16,
  16, 0], [16, 0, 0, 0], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16]], [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0,
  0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []],
  [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [],
  [], [], [], [], [], [], [], [], [], [], []], [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0,
  0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [],
  [0, 0, 0, 16], [0, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 0], [16, 0, 0, 16], [0, 0, 16, 0], [16, 0, 0, 0], [16,
  0, 0, 16], [0, 0, 16, 0], [16, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0, 0]], [[16, 0, 16], [16, 0, 16], [16, 0,
  16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [],
  [], []], [[], [], [], [], [], [], [], [], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16,
  16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16, 16, 16], [16, 16, 16, 16], [16, 16,
  16, 16]], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16,
  16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 0, 16, 16], [16, 0,
  16, 16], [0, 0, 0, 0], [16, 16, 0, 16], [0, 0, 0, 0], [0, 16, 16, 16], [16, 16, 0, 16], [0, 0, 0, 0], [0, 16, 16,
  16], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16,
  0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [],
  [], [16, 0, 0, 0], [16, 0, 0, 0], [16, 16, 0, 0], [0, 16, 0, 0], [16, 16, 0, 0], [0, 0, 0, 16], [0, 16, 0, 0],
  [16, 16, 0, 0], [0, 0, 0, 16], [0, 16, 16, 0], [0, 16, 16, 0], [0, 16, 16, 0]], [[0, 0, 0], [0, 0, 0], [0, 0, 0],
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 0,
  16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [],
  [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0,
  0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16, 16, 16], [16,
  16, 16, 16], [16, 16, 16, 16]], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16],
  [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 16, 0], [0, 16, 0], [0, 16, 0],
  [0, 16, 0], [0, 0, 16], [0, 0, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []],
  [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [],
  [], [], [], [], [], [], [], [], [], [], []], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0],
  [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [],
  [], [], [], [0, 16, 16, 16], [0, 16, 16, 16], [0, 0, 16, 0], [16, 0, 16, 16], [0, 0, 16, 0], [16, 16, 16, 0],
  [16, 0, 16, 16], [0, 0, 16, 0], [16, 16, 16, 0], [0, 0, 0, 16], [0, 0, 0, 16], [0, 0, 0, 16]], [[], [], [], [],
  [], [], [], [], [0, 0, 16, 0], [0, 0, 16, 0], [0, 0, 16, 16], [0, 0, 0, 16], [0, 0, 16, 16], [0, 16, 0, 0], [0,
  0, 0, 16], [0, 0, 16, 16], [0, 16, 0, 0], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16]], [[0, 16, 0], [0, 16,
  0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [],
  [], [], [], []], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [16, 16, 16], [16, 16,
  16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 0, 16, 16], [16, 0,
  16, 16], [0, 0, 0, 0], [16, 16, 0, 16], [0, 0, 0, 0], [0, 16, 16, 16], [16, 16, 0, 16], [0, 0, 0, 0], [0, 16, 16,
  16], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[], [], [], [], [], [], [], [], [0, 0, 0, 16], [0, 0, 0, 16],
  [16, 16, 0, 0], [16, 0, 0, 0], [16, 16, 0, 0], [0, 0, 16, 0], [16, 0, 0, 0], [16, 16, 0, 0], [0, 0, 16, 0], [0,
  16, 16, 0], [0, 16, 16, 0], [0, 16, 16, 0]], [[], [], [], [], [], [], [], [], [0, 0, 0, 0], [0, 0, 0, 0], [16,
  16, 16, 16], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16,
  16, 16], [16, 16, 16, 16], [16, 16, 16, 16]], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16],
  [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [],
  [], [], [], [0, 16, 0, 0], [0, 16, 0, 0], [0, 0, 16, 16], [0, 0, 16, 0], [0, 0, 16, 16], [16, 0, 0, 0], [0, 0,
  16, 0], [0, 0, 16, 16], [16, 0, 0, 0], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16]], [[], [], [], [], [], [],
  [], [], [16, 16, 16, 16], [16, 16, 16, 16], [0, 16, 16, 0], [16, 16, 16, 16], [0, 16, 16, 0], [16, 16, 16, 16],
  [16, 16, 16, 16], [0, 16, 16, 0], [16, 16, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16]], [[16, 16,
  0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [],
  [], [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16],
  [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 0, 0], [0, 0, 0], [0, 0, 0],
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 0,
  0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [],
  [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16],
  [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16,
  0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16,
  0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [],
  [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16,
  16], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16, 16,
  16], [16, 16, 16, 16], [16, 16, 16, 16]], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0,
  16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 16, 0], [0, 16, 0], [0,
  16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [],
  []], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [0, 0, 0], [0, 0, 0], [], [], [],
  [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 0, 0, 0], [16, 0, 0, 0], [0, 16, 16,
  0], [0, 16, 0, 0], [0, 16, 16, 0], [0, 0, 0, 16], [0, 16, 0, 0], [0, 16, 16, 0], [0, 0, 0, 16], [0, 0, 16, 16],
  [0, 0, 16, 16], [0, 0, 16, 16]], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [16,
  16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 16,
  0, 0], [16, 16, 0, 0], [0, 0, 16, 16], [0, 16, 16, 0], [0, 0, 16, 16], [16, 0, 0, 16], [0, 16, 16, 0], [0, 0, 16,
  16], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16]], [[], [], [], [], [], [], [], [], [16, 16,
  16, 0], [16, 16, 16, 0], [0, 16, 0, 0], [0, 16, 16, 16], [0, 16, 0, 0], [16, 16, 0, 16], [0, 16, 16, 16], [0, 16,
  0, 0], [16, 16, 0, 16], [0, 0, 16, 0], [0, 0, 16, 0], [0, 0, 16, 0]], [[16, 16, 0], [16, 16, 0], [16, 16, 0],
  [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [],
  []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16],
  [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 16, 16, 16], [16, 16, 16,
  16], [0, 0, 16, 16], [16, 16, 16, 16], [0, 0, 16, 16], [16, 16, 16, 16], [16, 16, 16, 16], [0, 0, 16, 16], [16,
  16, 16, 16], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16]], [[], [], [], [], [], [], [], [], [16, 16, 16, 16],
  [16, 16, 16, 16], [16, 16, 0, 0], [16, 16, 16, 16], [16, 16, 0, 0], [16, 16, 16, 16], [16, 16, 16, 16], [16, 16,
  0, 0], [16, 16, 16, 16], [0, 16, 16, 0], [0, 16, 16, 0], [0, 16, 16, 0]], [[0, 0, 16], [0, 0, 16], [0, 0, 16],
  [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []],
  [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [],
  [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 0, 16, 0], [0, 0, 16, 0], [16, 0, 0,
  16], [0, 0, 0, 16], [16, 0, 0, 16], [0, 16, 0, 0], [0, 0, 0, 16], [16, 0, 0, 16], [0, 16, 0, 0], [16, 16, 0, 0],
  [16, 16, 0, 0], [16, 16, 0, 0]], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0],
  [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 0, 16], [16, 0, 16], [16, 0,
  16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [],
  [], []], [[], [], [], [], [], [], [], [], [16, 0, 0, 0], [16, 0, 0, 0], [16, 16, 0, 0], [0, 16, 0, 0], [16, 16,
  0, 0], [0, 0, 0, 16], [0, 16, 0, 0], [16, 16, 0, 0], [0, 0, 0, 16], [0, 16, 16, 0], [0, 16, 16, 0], [0, 16, 16,
  0]], [[], [], [], [], [], [], [], [], [16, 16, 0, 16], [16, 16, 0, 16], [16, 0, 0, 0], [16, 16, 16, 0], [16, 0,
  0, 0], [16, 0, 16, 16], [16, 16, 16, 0], [16, 0, 0, 0], [16, 0, 16, 16], [0, 16, 0, 0], [0, 16, 0, 0], [0, 16, 0,
  0]], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16],
  [], [], [], [], [], [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16,
  16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 0, 16], [0,
  0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [],
  [], [], [], [], []], [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [],
  [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 0, 16, 16], [0, 0, 16, 16],
  [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16], [0, 16, 16, 0], [16, 0, 0, 16], [16, 0, 0, 16], [0, 16, 16, 0],
  [16, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0, 0]], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0,
  0, 16], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 0, 16], [16, 0, 16], [16, 0,
  16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [],
  [], []], [[], [], [], [], [], [], [], [], [16, 16, 0, 0], [16, 16, 0, 0], [0, 16, 16, 0], [0, 16, 16, 0], [0, 16,
  16, 0], [16, 0, 0, 16], [0, 16, 16, 0], [0, 16, 16, 0], [16, 0, 0, 16], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0,
  16, 16]], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16,
  16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [16, 16, 16, 16], [16, 16,
  16, 16], [16, 0, 0, 16], [16, 16, 16, 16], [16, 0, 0, 16], [16, 16, 16, 16], [16, 16, 16, 16], [16, 0, 0, 16],
  [16, 16, 16, 16], [16, 16, 0, 0], [16, 16, 0, 0], [16, 16, 0, 0]], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16,
  16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []],
  [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [],
  [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 0, 0, 16], [0, 0, 0, 16], [16,
  0, 0, 16], [16, 0, 0, 0], [16, 0, 0, 16], [0, 0, 16, 0], [16, 0, 0, 0], [16, 0, 0, 16], [0, 0, 16, 0], [16, 16,
  0, 0], [16, 16, 0, 0], [16, 16, 0, 0]], [[0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16],
  [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0,
  16, 16, 16], [0, 16, 16, 16], [0, 0, 0, 0], [16, 0, 16, 16], [0, 0, 0, 0], [16, 16, 16, 0], [16, 0, 16, 16], [0,
  0, 0, 0], [16, 16, 16, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[], [], [], [], [], [], [], [], [0, 16,
  16, 0], [0, 16, 16, 0], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16], [16, 16, 0, 0], [0, 0, 16, 16], [0, 0,
  16, 16], [16, 16, 0, 0], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16]], [[], [], [], [], [], [], [], [], [0, 0,
  0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16,
  16], [0, 0, 0, 0], [16, 16, 16, 16], [16, 16, 16, 16], [16, 16, 16, 16]], [[16, 16, 0], [16, 16, 0], [16, 16, 0],
  [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [],
  []], [[], [], [], [], [], [], [], [], [16, 16, 16, 0], [16, 16, 16, 0], [0, 0, 0, 0], [0, 16, 16, 16], [0, 0, 0,
  0], [16, 16, 0, 16], [0, 16, 16, 16], [0, 0, 0, 0], [16, 16, 0, 16], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
  [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [],
  [], [], [], [], [], [], [], [], [], [], []], [[16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0],
  [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[0, 16, 0], [0, 16,
  0], [0, 16, 0], [0, 16, 0], [0, 0, 16], [0, 0, 16], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [],
  [], []], [[], [], [], [], [], [], [], [], [16, 0, 16, 16], [16, 0, 16, 16], [0, 0, 0, 16], [16, 16, 0, 16], [0,
  0, 0, 16], [0, 16, 16, 16], [16, 16, 0, 16], [0, 0, 0, 16], [0, 16, 16, 16], [16, 0, 0, 0], [16, 0, 0, 0], [16,
  0, 0, 0]], [[], [], [], [], [], [], [], [], [0, 0, 16, 16], [0, 0, 16, 16], [16, 16, 0, 0], [16, 0, 0, 16], [16,
  16, 0, 0], [0, 16, 16, 0], [16, 0, 0, 16], [16, 16, 0, 0], [0, 16, 16, 0], [0, 16, 16, 0], [0, 16, 16, 0], [0,
  16, 16, 0]], [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16],
  [], [], [], [], [], [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16,
  16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 0, 16], [16,
  0, 16], [16, 0, 16], [16, 0, 16], [16, 16, 0], [16, 16, 0], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [],
  [], [], [], [], [], []], [[0, 0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16],
  [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [], [], [0, 0, 0, 0], [0,
  0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0, 0, 0], [0, 0, 0, 0], [16, 16, 16, 16], [0, 0,
  0, 0], [16, 16, 16, 16], [16, 16, 16, 16], [16, 16, 16, 16]], [[], [], [], [], [], [], [], [], [0, 16, 0, 0], [0,
  16, 0, 0], [0, 0, 16, 16], [0, 0, 16, 0], [0, 0, 16, 16], [16, 0, 0, 0], [0, 0, 16, 0], [0, 0, 16, 16], [16, 0,
  0, 0], [16, 0, 0, 16], [16, 0, 0, 16], [16, 0, 0, 16]], [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0],
  [0, 0, 0], [0, 0, 0], [0, 0, 0], [], [], [], [], [], [], [], [], [], [], [], []], [[], [], [], [], [], [], [],
  [], [16, 0, 0, 16], [16, 0, 0, 16], [0, 16, 16, 0], [16, 16, 0, 0], [0, 16, 16, 0], [0, 0, 16, 16], [16, 16, 0,
  0], [0, 16, 16, 0], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16], [0, 0, 16, 16]], [[16, 16, 0], [16, 16, 0],
  [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [],
  [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16, 0], [0, 16, 16], [0, 16, 16], [16, 16, 16],
  [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[16, 16, 0], [16, 16, 0], [16, 16, 0], [16, 16,
  0], [0, 16, 16], [0, 16, 16], [16, 16, 16], [16, 16, 16], [], [], [], [], [], [], [], [], [], [], [], []], [[0,
  0, 16], [0, 0, 16], [0, 0, 16], [0, 0, 16], [16, 0, 0], [16, 0, 0], [16, 16, 16], [16, 16, 16], [], [], [], [],
  [], [], [], [], [], [], [], []]]

/-! ### Results -/

set_option maxRecDepth 100000

theorem valid_J35 : J35.Valid := by decide +kernel

theorem valid_J36 : J36.Valid := by decide +kernel

theorem valid_T132 : T132.Valid := by decide +kernel

theorem planeRoller_J35 : PlaneRoller J35 T132 :=
  planeRoller_of_check cert_J35 (by decide +kernel)

theorem not_planeRoller_J36_T132 : ¬ PlaneRoller J36 T132 :=
  not_planeRoller_of_missedB missed_J36 (by decide +kernel)

end GM67

#print axioms GM67.planeRoller_of_check
#print axioms GM67.not_planeRoller_of_missedB
#print axioms GM67.valid_J35
#print axioms GM67.valid_J36
#print axioms GM67.valid_T132
#print axioms GM67.planeRoller_J35
#print axioms GM67.not_planeRoller_J36_T132
