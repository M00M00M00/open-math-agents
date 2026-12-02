import OMAStatements.S_oeis_a163874
import Mathlib

open OMA.S_oeis_a163874

namespace A163874Sol

theorem a_small (n : ℕ) (h : n < 3) : a n = 0 := by
  unfold a
  rw [aAux]
  simp [h]

theorem a_rec (n : ℕ) (h : 3 ≤ n) : a n = n - a (a (n - 3)) := by
  have h' : ¬ n < 3 := Nat.not_lt.mpr h
  unfold a
  rw [aAux]
  simp [h']

theorem a0 : a 0 = 0 := a_small 0 (by norm_num)
theorem a1 : a 1 = 0 := a_small 1 (by norm_num)
theorem a2 : a 2 = 0 := a_small 2 (by norm_num)

theorem a3 : a 3 = 3 := by
  have h := a_rec 3 (by norm_num)
  norm_num [a0] at h
  exact h

theorem a4 : a 4 = 4 := by
  have h := a_rec 4 (by norm_num)
  norm_num [a0, a1] at h
  exact h

theorem a5 : a 5 = 5 := by
  have h := a_rec 5 (by norm_num)
  norm_num [a0, a2] at h
  exact h

theorem a6 : a 6 = 3 := by
  have h := a_rec 6 (by norm_num)
  norm_num [a3] at h
  exact h

theorem a7 : a 7 = 3 := by
  have h := a_rec 7 (by norm_num)
  norm_num [a4] at h
  exact h

theorem a8 : a 8 = 3 := by
  have h := a_rec 8 (by norm_num)
  norm_num [a5] at h
  exact h

theorem a9 : a 9 = 6 := by
  have h := a_rec 9 (by norm_num)
  norm_num [a6, a3] at h
  exact h

/-- The structure of the sequence on blocks of three consecutive indices starting at a multiple
of three: the value at the start is a multiple of three, it either repeats the previous start value
or exceeds it by three, and the two following values are determined by which case holds. -/
theorem key (n : ℕ) : 3 ∣ n → 3 ≤ n →
    (3 ∣ a n ∧ 3 ≤ a n ∧ a n ≤ n ∧ (a n = a (n - 3) ∨ a n = a (n - 3) + 3) ∧
      (a n = a (n - 3) + 3 → a (n + 1) = a n + 1 ∧ a (n + 2) = a n + 2) ∧
      (a n = a (n - 3) → a (n + 1) = a n ∧ a (n + 2) = a n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hd hn
    rcases Nat.lt_or_ge n 6 with h6 | h6
    · have h3 : n = 3 := by omega
      subst h3
      have e0 : a (3 - 3) = 0 := by
        have : (3 : ℕ) - 3 = 0 := by norm_num
        rw [this]; exact a0
      have e4 : a (3 + 1) = 4 := a4
      have e5 : a (3 + 2) = 5 := a5
      rw [e0, e4, e5, a3]
      refine ⟨dvd_refl 3, le_refl 3, le_refl 3, Or.inr (by norm_num), ?_, ?_⟩
      · intro _; exact ⟨by norm_num, by norm_num⟩
      · intro h; norm_num at h
    · -- facts at n - 3
      obtain ⟨hd1, hl1, hu1, hs1, hD1, hX1⟩ := ih (n - 3) (by omega) (by omega) (by omega)
      -- facts at p = a (n - 3)
      obtain ⟨hdp, hlp, hup, hsp, hDp, hXp⟩ := ih (a (n - 3)) (by omega) hd1 hl1
      have e0 : a n = n - a (a (n - 3)) := a_rec n (by omega)
      have e1 : a (n + 1) = n + 1 - a (a (n - 3 + 1)) := by
        have h := a_rec (n + 1) (by omega)
        have i : n + 1 - 3 = n - 3 + 1 := by omega
        rw [i] at h; exact h
      have e2 : a (n + 2) = n + 2 - a (a (n - 3 + 2)) := by
        have h := a_rec (n + 2) (by omega)
        have i : n + 2 - 3 = n - 3 + 2 := by omega
        rw [i] at h; exact h
      have e3 : a (n - 3) = n - 3 - a (a (n - 3 - 3)) := a_rec (n - 3) (by omega)
      rcases hs1 with hx | hdcc
      · -- the previous block repeats: this block steps up
        obtain ⟨f1, f2⟩ := hX1 hx
        rw [f1] at e1
        rw [f2] at e2
        rw [← hx] at e3
        refine ⟨by omega, by omega, by omega, Or.inr (by omega), ?_, ?_⟩
        · intro _; exact ⟨by omega, by omega⟩
        · intro h; omega
      · -- the previous block steps up
        obtain ⟨f1, f2⟩ := hD1 hdcc
        rw [f1] at e1
        rw [f2] at e2
        have iq : a (n - 3) - 3 = a (n - 3 - 3) := by omega
        rw [iq] at hsp hDp hXp
        rcases hsp with hpx | hpd
        · obtain ⟨g1, g2⟩ := hXp hpx
          rw [g1] at e1
          rw [g2] at e2
          refine ⟨by omega, by omega, by omega, Or.inr (by omega), ?_, ?_⟩
          · intro _; exact ⟨by omega, by omega⟩
          · intro h; omega
        · obtain ⟨g1, g2⟩ := hDp hpd
          rw [g1] at e1
          rw [g2] at e2
          refine ⟨by omega, by omega, by omega, Or.inl (by omega), ?_, ?_⟩
          · intro h; omega
          · intro _; exact ⟨by omega, by omega⟩

/-- A block at start `u` has the kind recorded in the block list. -/
def kindOK : BlockKind → ℕ → Prop
  | BlockKind.dcc, u => a u = a (u - 3) + 3
  | BlockKind.xxx, u => a u = a (u - 3)

/-- All blocks of a list laid out from `u` have the recorded kinds. -/
def Good : List BlockKind → ℕ → Prop
  | [], _ => True
  | k :: rest, u => kindOK k u ∧ Good rest (u + 3)

theorem expand_nil (u v : ℕ) : expandBlocks [] u v = ([], [], v) := rfl

theorem expand_xxx (rest : List BlockKind) (u v : ℕ) :
    expandBlocks (BlockKind.xxx :: rest) u v =
      (BlockKind.dcc :: (expandBlocks rest (u + 3) (v + 3)).1,
        (v, u) :: (v + 1, u + 1) :: (v + 2, u + 2) :: (expandBlocks rest (u + 3) (v + 3)).2.1,
        (expandBlocks rest (u + 3) (v + 3)).2.2) := rfl

theorem expand_dcc (rest : List BlockKind) (u v : ℕ) :
    expandBlocks (BlockKind.dcc :: rest) u v =
      (BlockKind.dcc :: BlockKind.xxx :: (expandBlocks rest (u + 3) (v + 6)).1,
        (v, u) :: (v + 1, u + 1) :: (v + 2, u + 2) ::
          (v + 3, u) :: (v + 4, u) :: (v + 5, u) :: (expandBlocks rest (u + 3) (v + 6)).2.1,
        (expandBlocks rest (u + 3) (v + 6)).2.2) := rfl

theorem expand_ok (bs : List BlockKind) : ∀ u v : ℕ, 3 ∣ u → 3 ≤ u → 3 ∣ v → 3 ≤ v →
    Good bs u → a v = u → a (v - 3) = u - 3 →
    ((∀ e ∈ (expandBlocks bs u v).2.1, a e.1 = e.2) ∧
      Good (expandBlocks bs u v).1 v ∧
      (expandBlocks bs u v).2.2 = v + 3 * (expandBlocks bs u v).1.length ∧
      a (expandBlocks bs u v).2.2 = u + 3 * bs.length ∧
      a ((expandBlocks bs u v).2.2 - 3) = u + 3 * bs.length - 3) := by
  induction bs with
  | nil =>
    intro u v _ _ _ _ _ hv hv3
    rw [expand_nil]
    refine ⟨?_, trivial, ?_, ?_, ?_⟩
    · intro e he; simp at he
    · simp
    · simpa using hv
    · simpa using hv3
  | cons k rest ih =>
    intro u v hdu hu hdv hv3le hG hv hv3
    obtain ⟨hk, hrest⟩ := hG
    -- facts at the cursor
    obtain ⟨_, _, _, _, hDv, _⟩ := key v hdv hv3le
    have hvd : a v = a (v - 3) + 3 := by omega
    obtain ⟨c1, c2⟩ := hDv hvd
    have ev : a v = v - a (a (v - 3)) := a_rec v hv3le
    rw [hv3] at ev
    have ev3 : a (v + 3) = v + 3 - a u := by
      have h := a_rec (v + 3) (by omega)
      have i : v + 3 - 3 = v := by omega
      rw [i, hv] at h; exact h
    cases k with
    | xxx =>
      have hk' : a u = a (u - 3) := hk
      have n1 : a (v + 3) = u + 3 := by omega
      have n2 : a (v + 3 - 3) = u + 3 - 3 := by
        have i : v + 3 - 3 = v := by omega
        rw [i, hv]; omega
      obtain ⟨r1, r2, r3, r4, r5⟩ :=
        ih (u + 3) (v + 3) (by omega) (by omega) (by omega) (by omega) hrest n1 n2
      rw [expand_xxx]
      refine ⟨?_, ⟨hvd, r2⟩, ?_, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | he
        · exact hv
        · show a (v + 1) = u + 1
          omega
        · show a (v + 2) = u + 2
          omega
        · exact r1 e he
      · show (expandBlocks rest (u + 3) (v + 3)).2.2 =
          v + 3 * ((expandBlocks rest (u + 3) (v + 3)).1.length + 1)
        omega
      · show a (expandBlocks rest (u + 3) (v + 3)).2.2 = u + 3 * (rest.length + 1)
        omega
      · show a ((expandBlocks rest (u + 3) (v + 3)).2.2 - 3) = u + 3 * (rest.length + 1) - 3
        omega
    | dcc =>
      have hk' : a u = a (u - 3) + 3 := hk
      have m3 : a (v + 3) = u := by omega
      have ev6 : a (v + 6) = v + 6 - a u := by
        have h := a_rec (v + 6) (by omega)
        have i : v + 6 - 3 = v + 3 := by omega
        rw [i, m3] at h; exact h
      have n1 : a (v + 6) = u + 3 := by omega
      have n2 : a (v + 6 - 3) = u + 3 - 3 := by
        have i : v + 6 - 3 = v + 3 := by omega
        rw [i, m3]; omega
      -- the block at v + 3 repeats the value at v
      obtain ⟨_, _, _, _, _, hXv3⟩ := key (v + 3) (by omega) (by omega)
      have hx3 : a (v + 3) = a (v + 3 - 3) := by
        have i : v + 3 - 3 = v := by omega
        rw [i, hv, m3]
      obtain ⟨d1, d2⟩ := hXv3 hx3
      have d1' : a (v + 4) = u := by
        have i : v + 4 = v + 3 + 1 := by omega
        rw [i, d1, m3]
      have d2' : a (v + 5) = u := by
        have i : v + 5 = v + 3 + 2 := by omega
        rw [i, d2, m3]
      obtain ⟨r1, r2, r3, r4, r5⟩ :=
        ih (u + 3) (v + 6) (by omega) (by omega) (by omega) (by omega) hrest n1 n2
      have r2' : Good (expandBlocks rest (u + 3) (v + 6)).1 (v + 3 + 3) := by
        have i : v + 3 + 3 = v + 6 := by omega
        rw [i]; exact r2
      rw [expand_dcc]
      refine ⟨?_, ⟨hvd, hx3, r2'⟩, ?_, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | he
        · exact hv
        · show a (v + 1) = u + 1
          omega
        · show a (v + 2) = u + 2
          omega
        · exact m3
        · exact d1'
        · exact d2'
        · exact r1 e he
      · show (expandBlocks rest (u + 3) (v + 6)).2.2 =
          v + 3 * ((expandBlocks rest (u + 3) (v + 6)).1.length + 1 + 1)
        omega
      · show a (expandBlocks rest (u + 3) (v + 6)).2.2 = u + 3 * (rest.length + 1)
        omega
      · show a ((expandBlocks rest (u + 3) (v + 6)).2.2 - 3) = u + 3 * (rest.length + 1) - 3
        omega

/-- The invariant carried from one level of the generated tree to the next. -/
def Inv (L : Level) : Prop :=
  3 ∣ L.start ∧ 3 ≤ L.start ∧ Good L.blocks L.start ∧
    a (L.start + 3 * L.blocks.length) = L.start ∧
    a (L.start + 3 * L.blocks.length - 3) = L.start - 3 ∧
    ∀ e ∈ L.edges, a e.1 = e.2

theorem treeLevel_succ (d : ℕ) :
    treeLevel (d + 1) =
      { blocks := (expandBlocks (treeLevel d).blocks (treeLevel d).start
            ((treeLevel d).start + 3 * (treeLevel d).blocks.length)).1
        start := (treeLevel d).start + 3 * (treeLevel d).blocks.length
        edges := (expandBlocks (treeLevel d).blocks (treeLevel d).start
            ((treeLevel d).start + 3 * (treeLevel d).blocks.length)).2.1 } := rfl

theorem inv_all (d : ℕ) : Inv (treeLevel d) := by
  induction d with
  | zero =>
    show Inv { blocks := [BlockKind.xxx], start := 6, edges := [(6, 3), (7, 3), (8, 3)] }
    refine ⟨by norm_num, by norm_num, ⟨?_, trivial⟩, ?_, ?_, ?_⟩
    · show a 6 = a (6 - 3)
      have i : (6 : ℕ) - 3 = 3 := by norm_num
      rw [i, a6, a3]
    · show a (6 + 3 * 1) = 6
      exact a9
    · show a (6 + 3 * 1 - 3) = 6 - 3
      exact a6
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact a6
      · exact a7
      · exact a8
  | succ d ih =>
    obtain ⟨hd, hl, hG, hc, hc3, _⟩ := ih
    obtain ⟨r1, r2, r3, r4, r5⟩ :=
      expand_ok (treeLevel d).blocks (treeLevel d).start
        ((treeLevel d).start + 3 * (treeLevel d).blocks.length) hd hl (by omega) (by omega) hG hc hc3
    rw [treeLevel_succ]
    refine ⟨?_, ?_, r2, ?_, ?_, r1⟩
    · show 3 ∣ (treeLevel d).start + 3 * (treeLevel d).blocks.length
      omega
    · show 3 ≤ (treeLevel d).start + 3 * (treeLevel d).blocks.length
      omega
    · show a ((treeLevel d).start + 3 * (treeLevel d).blocks.length +
          3 * (expandBlocks (treeLevel d).blocks (treeLevel d).start
            ((treeLevel d).start + 3 * (treeLevel d).blocks.length)).1.length) =
        (treeLevel d).start + 3 * (treeLevel d).blocks.length
      rw [← r3]; exact r4
    · show a ((treeLevel d).start + 3 * (treeLevel d).blocks.length +
          3 * (expandBlocks (treeLevel d).blocks (treeLevel d).start
            ((treeLevel d).start + 3 * (treeLevel d).blocks.length)).1.length - 3) =
        (treeLevel d).start + 3 * (treeLevel d).blocks.length - 3
      rw [← r3]; exact r5

end A163874Sol

theorem OMA.solution : type_of% @OMA.S_oeis_a163874.main := by
  intro d e he
  exact (A163874Sol.inv_all d).2.2.2.2.2 e he
