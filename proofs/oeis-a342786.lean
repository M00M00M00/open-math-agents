import OMAStatements.S_oeis_a342786
import Mathlib

namespace OMA.S_oeis_a342786

/-! Unfolding the definitions -/

theorem tp_succ (n : ℕ) : tp (n + 1) = tp n + if tMem n then 1 else 0 := by
  unfold tp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem sp_succ (n : ℕ) : sp (n + 1) = sp n + if sMem n then 1 else 0 := by
  unfold sp
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem tp_eq (n : ℕ) : tp n = (n - 1) / 3 := by
  induction n with
  | zero => simp [tp]
  | succ n ih =>
    rw [tp_succ, ih]
    by_cases h : tMem n
    · rw [if_pos h]
      unfold tMem at h
      omega
    · rw [if_neg h]
      unfold tMem at h
      omega

theorem sp_eq (n : ℕ) : sp n = (n - 1) - (n - 1) / 3 := by
  induction n with
  | zero => simp [sp]
  | succ n ih =>
    rw [sp_succ, ih]
    by_cases h : sMem n
    · rw [if_pos h]
      unfold sMem at h
      omega
    · rw [if_neg h]
      unfold sMem at h
      omega

theorem w_zero : w 0 = [] := by rw [w]

theorem w_one : w 1 = [0] := by rw [w]

theorem w_add_two (n : ℕ) : w (n + 2) = if n + 2 = 3 then [1] else
    if sMem (n + 2) then 0 :: w (sp (n + 2)) else 1 :: w (tp (n + 2)) := by
  rw [w]

/-- Uniform recursion on multiples of 3 (uses the junk value `w 0 = []` for `m = 3`). -/
theorem w_of_mod3_eq (m : ℕ) (hm : 1 ≤ m) (h3 : m % 3 = 0) : w m = 1 :: w (m / 3 - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [w_add_two]
  by_cases h : n + 2 = 3
  · rw [if_pos h]
    have h0 : (n + 2) / 3 - 1 = 0 := by omega
    rw [h0, w_zero]
  · have hs : ¬ sMem (n + 2) := by unfold sMem; omega
    rw [if_neg h, if_neg hs, tp_eq]
    have h0 : (n + 2 - 1) / 3 = (n + 2) / 3 - 1 := by omega
    rw [h0]

/-- Uniform recursion on non-multiples of 3 (uses the junk value `w 0 = []` for `m = 1`). -/
theorem w_of_mod3_ne (m : ℕ) (hm : 1 ≤ m) (h3 : m % 3 ≠ 0) :
    w m = 0 :: w (m - 1 - (m - 1) / 3) := by
  by_cases h1 : m = 1
  · subst h1
    rw [w_one]
    have h0 : 1 - 1 - (1 - 1) / 3 = 0 := by omega
    rw [h0, w_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have h : ¬ (n + 2 = 3) := by omega
    have hs : sMem (n + 2) := by unfold sMem; omega
    rw [w_add_two, if_neg h, if_pos hs, sp_eq]

/-! `w` is a bijection from `ℕ` onto the 01-words -/

theorem w_lt_two : ∀ m : ℕ, ∀ x ∈ w m, x < 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [w_zero] at hx
      simp at hx
    · by_cases h3 : m % 3 = 0
      · rw [w_of_mod3_eq m hpos h3] at hx
        rcases List.mem_cons.mp hx with h | h
        · omega
        · exact ih _ (by omega) x h
      · rw [w_of_mod3_ne m hpos h3] at hx
        rcases List.mem_cons.mp hx with h | h
        · omega
        · exact ih _ (by omega) x h

theorem w_ne_nil (m : ℕ) (hm : 1 ≤ m) : w m ≠ [] := by
  by_cases h3 : m % 3 = 0
  · rw [w_of_mod3_eq m hm h3]; simp
  · rw [w_of_mod3_ne m hm h3]; simp

/-- The map `m ↦ (m - 1) - (m - 1) / 3` is injective on the non-multiples of 3
(it sends `3 q + 1` to `2 q` and `3 q + 2` to `2 q + 1`). -/
theorem sidx_inj (m n : ℕ) (hm : m % 3 ≠ 0) (hn : n % 3 ≠ 0)
    (h : m - 1 - (m - 1) / 3 = n - 1 - (n - 1) / 3) : m = n := by
  obtain ⟨p, hp⟩ : ∃ p, m = 3 * p + 1 ∨ m = 3 * p + 2 := ⟨m / 3, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

theorem w_inj : ∀ m n : ℕ, w m = w n → m = n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n h
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · rcases Nat.eq_zero_or_pos n with hn0 | hn
      · omega
      · exfalso
        rw [hm0, w_zero] at h
        exact w_ne_nil n hn h.symm
    · rcases Nat.eq_zero_or_pos n with hn0 | hn
      · exfalso
        rw [hn0, w_zero] at h
        exact w_ne_nil m hm h
      · by_cases hm3 : m % 3 = 0 <;> by_cases hn3 : n % 3 = 0
        · rw [w_of_mod3_eq m hm hm3, w_of_mod3_eq n hn hn3] at h
          injection h with _ h2
          have h' := ih (m / 3 - 1) (by omega) (n / 3 - 1) h2
          omega
        · rw [w_of_mod3_eq m hm hm3, w_of_mod3_ne n hn hn3] at h
          simp at h
        · rw [w_of_mod3_ne m hm hm3, w_of_mod3_eq n hn hn3] at h
          simp at h
        · rw [w_of_mod3_ne m hm hm3, w_of_mod3_ne n hn hn3] at h
          injection h with _ h2
          have h' := ih (m - 1 - (m - 1) / 3) (by omega) (n - 1 - (n - 1) / 3) h2
          exact sidx_inj m n hm3 hn3 h'

theorem w_surj : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → ∃ m, w m = l := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, w_zero⟩
  | cons x l ih =>
    intro hl
    obtain ⟨k, hk⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hx : x < 2 := hl x (by simp)
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl
    · refine ⟨k + k / 2 + 1, ?_⟩
      rw [w_of_mod3_ne _ (by omega) (by omega)]
      have h0 : k + k / 2 + 1 - 1 - (k + k / 2 + 1 - 1) / 3 = k := by omega
      rw [h0, hk]
    · refine ⟨3 * (k + 1), ?_⟩
      rw [w_of_mod3_eq _ (by omega) (by omega)]
      have h0 : 3 * (k + 1) / 3 - 1 = k := by omega
      rw [h0, hk]

/-! Binary words of positive integers start with the letter 1 -/

theorem digits_rev_head : ∀ n : ℕ, 1 ≤ n → ∃ u, (Nat.digits 2 n).reverse = 1 :: u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [Nat.digits_eq_cons_digits_div (by norm_num) (by omega), List.reverse_cons]
    rcases Nat.eq_zero_or_pos (n / 2) with h0 | hpos
    · have h1 : n = 1 := by omega
      subst h1
      exact ⟨[], by simp⟩
    · obtain ⟨u, hu⟩ := ih (n / 2) (by omega) hpos
      have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
      exact ⟨u ++ [n % 2], by rw [hu]; rfl⟩

theorem getLast_reverse_cons (x : ℕ) (u : List ℕ) (h : (x :: u).reverse ≠ []) :
    (x :: u).reverse.getLast h = x := by
  simp

/-! The sequence `a` -/

theorem a_spec (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n ∧ w (a n) = (Nat.digits 2 n).reverse := by
  have hne : {m : ℕ | 1 ≤ m ∧ w m = (Nat.digits 2 n).reverse}.Nonempty := by
    obtain ⟨m, hm⟩ := w_surj (Nat.digits 2 n).reverse (by
      intro x hx
      exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx))
    refine ⟨m, ?_, hm⟩
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exfalso
      obtain ⟨u, hu⟩ := digits_rev_head n hn
      rw [h0, w_zero, hu] at hm
      simp at hm
    · exact hpos
  exact Nat.sInf_mem hne

theorem a_mod3 (n : ℕ) (hn : 1 ≤ n) : a n % 3 = 0 := by
  obtain ⟨h1, h2⟩ := a_spec n hn
  obtain ⟨u, hu⟩ := digits_rev_head n hn
  by_contra h3
  rw [w_of_mod3_ne _ h1 h3, hu] at h2
  simp at h2

theorem solution_aux : Set.BijOn (fun n => a n / 3) (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    have h1 := (a_spec n hn').1
    have h3 := a_mod3 n hn'
    show 1 ≤ a n / 3
    omega
  · intro n1 hn1 n2 hn2 h
    have hn1' : 1 ≤ n1 := hn1
    have hn2' : 1 ≤ n2 := hn2
    have h31 := a_mod3 n1 hn1'
    have h32 := a_mod3 n2 hn2'
    have h' : a n1 / 3 = a n2 / 3 := h
    have heq : a n1 = a n2 := by omega
    have hw : (Nat.digits 2 n1).reverse = (Nat.digits 2 n2).reverse := by
      rw [← (a_spec n1 hn1').2, ← (a_spec n2 hn2').2, heq]
    exact Nat.digits_inj_iff.mp (List.reverse_injective hw)
  · intro j hj
    have hj' : 1 ≤ j := hj
    have hw : w (3 * j) = 1 :: w (j - 1) := by
      rw [w_of_mod3_eq _ (by omega) (by omega)]
      have h0 : 3 * j / 3 - 1 = j - 1 := by omega
      rw [h0]
    have hlt : ∀ x ∈ (1 :: w (j - 1)).reverse, x < 2 := by
      intro x hx
      rw [← hw] at hx
      exact w_lt_two (3 * j) x (List.mem_reverse.mp hx)
    have hdig : Nat.digits 2 (Nat.ofDigits 2 (1 :: w (j - 1)).reverse)
        = (1 :: w (j - 1)).reverse :=
      Nat.digits_ofDigits 2 (by norm_num) _ hlt (fun hne => by
        rw [getLast_reverse_cons]; norm_num)
    obtain ⟨N, hN⟩ : ∃ N, Nat.digits 2 N = (1 :: w (j - 1)).reverse := ⟨_, hdig⟩
    have hn : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · exfalso
        rw [h0] at hN
        simp at hN
      · exact hpos
    refine ⟨N, hn, ?_⟩
    have hs : w (a N) = w (3 * j) := by
      rw [(a_spec N hn).2, hN, List.reverse_reverse, hw]
    have h3 := w_inj _ _ hs
    show a N / 3 = j
    omega

end OMA.S_oeis_a342786

theorem OMA.solution : type_of% @OMA.S_oeis_a342786.main :=
  OMA.S_oeis_a342786.solution_aux
