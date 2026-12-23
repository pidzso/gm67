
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
