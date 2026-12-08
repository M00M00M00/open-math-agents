import OMAStatements.S_oeis_a202057
import Mathlib

namespace A202057Aux

theorem omega_sq (k : ℕ) :
    (⟨0, 1⟩ : QuadraticAlgebra ℚ (k : ℚ) 0) ^ 2 = ⟨(k : ℚ), 0⟩ := by
  rw [pow_two]
  ext <;> simp

theorem mordellExtension_of_pos (k : ℕ) (hk : 0 < k) :
    OMA.S_oeis_a202057.mordellExtension k := by
  refine ⟨-(k : ℤ), ?_, 0, ⟨0, 1⟩, ?_, Or.inr ?_⟩
  · omega
  · rw [omega_sq]
    ext <;> simp
  · simp

theorem three_not_sq : ¬ ∃ t : ℕ, t ^ 2 = 3 := by
  rintro ⟨t, ht⟩
  have h2 : t < 2 := by nlinarith
  interval_cases t <;> simp at ht

theorem not_listed_three : ¬ OMA.S_oeis_a202057.listed 3 := by
  intro h
  have h3 := h.2 3 Nat.prime_three dvd_rfl
  omega

end A202057Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202057.main) := by
  intro h
  exact A202057Aux.not_listed_three
    ((h 3 (by norm_num) A202057Aux.three_not_sq).mp
      (A202057Aux.mordellExtension_of_pos 3 (by norm_num)))
