import Mathlib

/-!
Arithmetic steps of the proofs by hand of the paper, for all values of the parameters.
Each theorem names the statement of the paper whose step it is. The geometry of the paper (tilings, zones, blocks,
states) is not in this file: a theorem here says only what its statement says about natural numbers and integers.
-/

namespace GM67

/-! ### Lemma 2.3 and Proposition 2.4(i): the tiles at a vertex

`a3, a4, a5, a6, a8, a10, a12` are the numbers of tiles with 3, 4, 5, 6, 8, 10, 12 sides at a vertex; their angles are
60, 90, 108, 120, 135, 144, 150 degrees and add up to 360. -/

/-- Lemma 2.3(i), first step: a vertex has no pentagon and no decagon, or two pentagons, one decagon and nothing else. -/
theorem vertex_pentagon_decagon (a3 a4 a5 a6 a8 a10 a12 : ℕ)
    (h : 60 * a3 + 90 * a4 + 108 * a5 + 120 * a6 + 135 * a8 + 144 * a10 + 150 * a12 = 360) :
    (a5 = 0 ∧ a10 = 0) ∨ (a5 = 2 ∧ a10 = 1 ∧ a3 = 0 ∧ a4 = 0 ∧ a6 = 0 ∧ a8 = 0 ∧ a12 = 0) := by
  have h5 : a5 ≤ 3 := by omega
  have h10 : a10 ≤ 2 := by omega
  interval_cases a5 <;> interval_cases a10 <;> omega

/-- Lemma 2.3(ii), first step: a vertex without pentagon and decagon has no octagon, or it has type 4.8.8. -/
theorem vertex_octagon (a3 a4 a6 a8 a12 : ℕ) (h : 60 * a3 + 90 * a4 + 120 * a6 + 135 * a8 + 150 * a12 = 360) :
    a8 = 0 ∨ (a8 = 2 ∧ a4 = 1 ∧ a3 = 0 ∧ a6 = 0 ∧ a12 = 0) := by
  omega

/-- Lemma 2.3(iii), sizes 4 and 6: the types are 4^4 and 6^3. -/
theorem vertex_46 (a4 a6 : ℕ) (h : 90 * a4 + 120 * a6 = 360) : (a4 = 4 ∧ a6 = 0) ∨ (a4 = 0 ∧ a6 = 3) := by
  omega

/-- Lemma 2.3(iii), sizes 4 and 12: the type is 4^4. -/
theorem vertex_412 (a4 a12 : ℕ) (h : 90 * a4 + 150 * a12 = 360) : a4 = 4 ∧ a12 = 0 := by
  omega

/-- Lemma 2.3(iii), sizes 3 and 12: the types are 3^6 and 3.12.12. -/
theorem vertex_312 (a3 a12 : ℕ) (h : 60 * a3 + 150 * a12 = 360) : (a3 = 6 ∧ a12 = 0) ∨ (a3 = 1 ∧ a12 = 2) := by
  omega

/-- Lemma 2.3(iii), sizes 3 and 8: without a square there is no octagon, and the type is 3^6. -/
theorem vertex_38 (a3 a8 : ℕ) (h : 60 * a3 + 135 * a8 = 360) : a3 = 6 ∧ a8 = 0 := by
  omega

/-- Proposition 2.4(i): at a vertex of a tiling by triangles and squares there are 6 triangles, or 3 triangles and
2 squares, or 4 squares. -/
theorem vertex_34 (a3 a4 : ℕ) (h : 60 * a3 + 90 * a4 = 360) :
    (a3 = 6 ∧ a4 = 0) ∨ (a3 = 3 ∧ a4 = 2) ∨ (a3 = 0 ∧ a4 = 4) := by
  omega

/-- Section 9.1: at a vertex of a tiling by triangles, squares and hexagons the numbers of tiles are those of the ten
types 3^6, 4^4, 6^3, 3^3.4^2 and 3^2.4.3.4, 3^4.6, 3^2.6^2 and 3.6.3.6, 3.4.6.4 and 3.4^2.6. -/
theorem vertex_346 (a3 a4 a6 : ℕ) (h : 60 * a3 + 90 * a4 + 120 * a6 = 360) :
    (a3 = 6 ∧ a4 = 0 ∧ a6 = 0) ∨ (a3 = 0 ∧ a4 = 4 ∧ a6 = 0) ∨ (a3 = 0 ∧ a4 = 0 ∧ a6 = 3) ∨
    (a3 = 3 ∧ a4 = 2 ∧ a6 = 0) ∨ (a3 = 4 ∧ a4 = 0 ∧ a6 = 1) ∨ (a3 = 2 ∧ a4 = 0 ∧ a6 = 2) ∨
    (a3 = 1 ∧ a4 = 2 ∧ a6 = 1) := by
  have h6 : a6 ≤ 3 := by omega
  have h4 : a4 ≤ 4 := by omega
  interval_cases a6 <;> interval_cases a4 <;> omega

/-! ### Theorem B: the induction -/

/-- The induction of the proof of Theorem B: a statement that holds for 6 ≤ b ≤ 24 and passes from b ≥ 11 to b + 7
holds for all b ≥ 6. (The base cases 6, ..., 17 would be enough.) -/
theorem thmB_induction (P : ℕ → Prop) (base : ∀ b, 6 ≤ b → b ≤ 24 → P b) (step : ∀ b, 11 ≤ b → P b → P (b + 7)) :
    ∀ b, 6 ≤ b → P b := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb
    by_cases h : b ≤ 24
    · exact base b hb h
    · have h1 := step (b - 7) (by omega) (ih (b - 7) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega)] at h1

/-- The rows used in the proof of Theorem B exist: a walk from row `2 + r`, `r ≤ 6`, to its translate by seven rows
uses the rows `r, ..., r + 11`, and `T_{b+7}` has the rows `0, ..., b + 6`. -/
theorem thmB_rows (b r : ℕ) (hb : 11 ≤ b) (hr : r ≤ 6) : r + 11 ≤ b + 6 := by
  omega

/-! ### Theorem 7.1, Step 2: the list of blocks

A block has `p × q` squares, `p ≤ q`, `p ≤ 2`; its squares along the long side are `y = 1, ..., q`. `Met t p q y` is
the condition of the paper under which a state `E` of index `t` can stand on the square `y`: up is along the long side
and `y = t` or `y = q + 1 - t`; or up is across, `t ≤ p` and `y` is `1` or `q`; or up is across, `t = p`, and the state
stands over a belt along the long side, so that `y` is odd or `q` is even. Infinite blocks are not covered here. -/

def Met (t p q y : ℕ) : Prop :=
  y = t ∨ y + t = q + 1 ∨ (t ≤ p ∧ (y = 1 ∨ y = q)) ∨ (t = p ∧ (y % 2 = 1 ∨ q % 2 = 0))

/-- "Let t ≥ 3 ... So there is no block": for `t ≥ 3` no finite block has all its squares met. -/
theorem step2_index_ge_3 (t p q : ℕ) (ht : 3 ≤ t) (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p ≤ q)
    (h : ∀ y, 1 ≤ y → y ≤ q → Met t p q y) : False := by
  have h1 := h 1 le_rfl (by omega)
  unfold Met at h1
  by_cases hq : 2 ≤ q
  · have h2 := h 2 (by omega) hq
    unfold Met at h2
    omega
  · omega

/-- "Let t = 2 ... the block has size 1 × 2, 2 × 3 or 2 × 5": the finite blocks with a side of odd length. -/
theorem step2_index_2 (p q : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p ≤ q) (hodd : p % 2 = 1 ∨ q % 2 = 1)
    (h : ∀ y, 1 ≤ y → y ≤ q → Met 2 p q y) : (p = 1 ∧ q = 2) ∨ (p = 2 ∧ (q = 3 ∨ q = 5)) := by
  have h1 := h 1 le_rfl (by omega)
  unfold Met at h1
  by_cases hq : 4 ≤ q
  · have h4 := h 4 (by omega) hq
    unfold Met at h4
    omega
  · omega

/-- "Let t = 1": by `Met` alone a finite block has size 1 × 1, 1 × 2, 2 × 2, or 1 × q with q even. The paper excludes
1 × q with q ≥ 4 by a further argument (two belts with exactly one live neighbour each), which is not formalized. -/
theorem step2_index_1 (p q : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2) (hpq : p ≤ q)
    (h : ∀ y, 1 ≤ y → y ≤ q → Met 1 p q y) : (p = 1 ∧ (q ≤ 2 ∨ q % 2 = 0)) ∨ (p = 2 ∧ q = 2) := by
  by_cases hq : 2 ≤ q
  · have h2 := h 2 (by omega) hq
    unfold Met at h2
    omega
  · omega

/-- The sizes 1 × 2, 2 × 3 and 2 × 5 do have all squares met for `t = 2`, and 1 × 1, 1 × 2, 2 × 2 for `t = 1`. -/
theorem step2_examples :
    (∀ y, 1 ≤ y → y ≤ 2 → Met 2 1 2 y) ∧ (∀ y, 1 ≤ y → y ≤ 3 → Met 2 2 3 y) ∧ (∀ y, 1 ≤ y → y ≤ 5 → Met 2 2 5 y) ∧
    (∀ y, 1 ≤ y → y ≤ 1 → Met 1 1 1 y) ∧ (∀ y, 1 ≤ y → y ≤ 2 → Met 1 1 2 y) ∧ (∀ y, 1 ≤ y → y ≤ 2 → Met 1 2 2 y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y h1 h2 <;> unfold Met <;> omega

/-! ### Lemma 9.1: sections of the sequence hexagon, triangle, triangle, square -/

/-- angles of the periodic sequence hexagon, triangle, triangle, square -/
def ang (i : ℕ) : ℕ := [120, 60, 60, 90].getD (i % 4) 0

/-- sum of the angles of the `n` tiles of the sequence that begin at place `s` -/
def secSum (s n : ℕ) : ℕ := ((List.range n).map fun i => ang (s + i)).sum

theorem secSum_succ (s n : ℕ) : secSum s (n + 1) = secSum s n + ang (s + n) := by
  simp [secSum, List.range_succ]

theorem secSum_mono (s : ℕ) {n m : ℕ} (h : n ≤ m) : secSum s n ≤ secSum s m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [secSum_succ]; omega

/-- Lemma 9.1, last step: no section of the periodic sequence hexagon, triangle, triangle, square has the angle sum
360 degrees: four tiles have 330 degrees and five have at least 390. -/
theorem section_ne_360 (s : Fin 4) (n : ℕ) : secSum s n ≠ 360 := by
  rcases Nat.lt_or_ge n 5 with h | h
  · have h1 := secSum_mono s (show n ≤ 4 by omega)
    have h2 : secSum s 4 = 330 := by fin_cases s <;> decide
    omega
  · have h1 := secSum_mono s h
    have h2 : 390 ≤ secSum s 5 := by fin_cases s <;> decide
    omega

/-! ### Theorem D(a), tilings by triangles and hexagons: the lattice modulo 3

The triangular lattice is `ℤ × ℤ` with the basis `u 0`, `u 1`; `u d` are the six unit vectors and
`w d = u d + u (d + 1)`. A vector lies in `3Λ` if both coordinates are divisible by 3. -/

def u : Fin 6 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | 5 => (1, -1)

def w (d : Fin 6) : ℤ × ℤ := u d + u (d + 1)

/-- in `3Λ` -/
def In3 (v : ℤ × ℤ) : Prop := (3 : ℤ) ∣ v.1 ∧ (3 : ℤ) ∣ v.2

instance (v : ℤ × ℤ) : Decidable (In3 v) := by unfold In3; infer_instance

/-- `u (d + 3) = - u d`, `u (d + 2) = u (d + 1) - u d`, `w (d + 3) = - w d` and the displayed formula
`w (d + 2) - w d = -3 u d`. -/
theorem lattice_identities : ∀ d : Fin 6,
    u (d + 3) = -u d ∧ u (d + 2) = u (d + 1) - u d ∧ w (d + 3) = -w d ∧ w (d + 2) - w d = (-3 : ℤ) • u d := by
  decide

/-- Hexagon centres stay in one class modulo `3Λ`: if `e ≡ d + 3` modulo 2, then `w e - w (d + 3)` lies in `3Λ`. -/
theorem centre_step : ∀ d e : Fin 6, (e.val + d.val + 3) % 2 = 0 → In3 (w e - w (d + 3)) := by
  decide

/-- The nine classes of `Λ/3Λ` are `0`, the six classes of the `u d`, and the classes of `w 0` and `-w 0`. -/
theorem nine_classes (v : ℤ × ℤ) : In3 v ∨ (∃ d : Fin 6, In3 (v - u d)) ∨ In3 (v - w 0) ∨ In3 (v + w 0) := by
  unfold In3
  have h1 : v.1 % 3 = 0 ∨ v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
  have h2 : v.2 % 3 = 0 ∨ v.2 % 3 = 1 ∨ v.2 % 3 = 2 := by omega
  rcases h1 with a | a | a <;> rcases h2 with b | b | b
  · left; constructor <;> omega
  · right; left; exact ⟨1, by constructor <;> simp [u] <;> omega⟩
  · right; left; exact ⟨4, by constructor <;> simp [u] <;> omega⟩
  · right; left; exact ⟨0, by constructor <;> simp [u] <;> omega⟩
  · right; right; left; constructor <;> simp [w, u] <;> omega
  · right; left; exact ⟨5, by constructor <;> simp [u] <;> omega⟩
  · right; left; exact ⟨3, by constructor <;> simp [u] <;> omega⟩
  · right; left; exact ⟨2, by constructor <;> simp [u] <;> omega⟩
  · right; right; right; constructor <;> simp [w, u] <;> omega

/-- The last step of the proof of Theorem D(a): with `z = h₀ - w s` and `v₀ = h₀ + w s`, neither `z` nor any
`z + u d` lies in `h₀ + 3Λ` (so the six triangles at `z` are tiles), and neither lies in `v₀ + 3Λ` (so the solid never
turns round a vertex of these triangles). -/
theorem missed_triangles : ∀ s d : Fin 6,
    ¬ In3 (-w s) ∧ ¬ In3 (-w s + u d) ∧ ¬ In3 (-w s - w s) ∧ ¬ In3 (-w s + u d - w s) := by
  decide

end GM67

#print axioms GM67.vertex_pentagon_decagon
#print axioms GM67.vertex_octagon
#print axioms GM67.vertex_46
#print axioms GM67.vertex_412
#print axioms GM67.vertex_312
#print axioms GM67.vertex_38
#print axioms GM67.vertex_34
#print axioms GM67.vertex_346
#print axioms GM67.thmB_induction
#print axioms GM67.thmB_rows
#print axioms GM67.step2_index_ge_3
#print axioms GM67.step2_index_2
#print axioms GM67.step2_index_1
#print axioms GM67.step2_examples
#print axioms GM67.section_ne_360
#print axioms GM67.lattice_identities
#print axioms GM67.centre_step
#print axioms GM67.nine_classes
#print axioms GM67.missed_triangles
