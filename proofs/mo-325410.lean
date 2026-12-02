import OMAStatements.S_mo_325410
import Mathlib

open Matrix

private lemma OMA.sel_eq {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * OMA.S_mo_325410.selected e * A =
      (OMA.S_mo_325410.rows e A)ᴴ * OMA.S_mo_325410.rows e A := by
  ext j k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  unfold OMA.S_mo_325410.selected
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, OMA.S_mo_325410.rows]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro x hx
    simp [hx]
  · intro l
    simp

private lemma OMA.eval_formula {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℂ) (d : Fin m → ℝ)
    (t : ℂ) (ht : ∀ i, t ≠ (d i : ℂ)) :
    (Uᴴ * U + diagonal (fun i => (d i : ℂ))).charpoly.eval t =
      (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
  rw [Matrix.eval_charpoly]
  have hne : ∀ i, t - (d i : ℂ) ≠ 0 := fun i => sub_ne_zero.mpr (ht i)
  have hinv : diagonal (fun i => t - (d i : ℂ)) * diagonal (fun i => (t - (d i : ℂ))⁻¹) =
      (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.diagonal_mul_diagonal]
    have h0 : (fun i => (t - (d i : ℂ)) * (t - (d i : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
      funext i
      exact mul_inv_cancel₀ (hne i)
    rw [h0, Matrix.diagonal_one]
  have e1 : diagonal (fun i => t - (d i : ℂ)) =
      diagonal (fun _ : Fin m => t) - diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_sub]
  have h1 : Matrix.scalar (Fin m) t - (Uᴴ * U + diagonal (fun i => (d i : ℂ))) =
      diagonal (fun i => t - (d i : ℂ)) *
        (1 - (diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ) * U) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv,
      Matrix.one_mul, Matrix.scalar_apply, e1]
    abel
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_sub_mul_comm, ← Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  dsimp only
  rw [OMA.sel_eq]
  have key := OMA.eval_formula (OMA.S_mo_325410.rows e A) d
  refine ⟨key, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  have hfin : (Set.range (fun i => (d i : ℂ))).Finite := Set.finite_range _
  refine hfin.infinite_compl.mono ?_
  intro t ht
  have ht' : ∀ i, t ≠ (d i : ℂ) := fun i h => ht ⟨i, h.symm⟩
  show Polynomial.eval t p = Polynomial.eval t _
  rw [hp t ht', key t ht']
