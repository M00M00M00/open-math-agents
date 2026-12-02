import OMAStatements.S_arxiv_2306_08612
import Mathlib

open Polynomial OMA.S_arxiv_2306_08612

private lemma OMA.cubic_coeffs {K : Type} [Field K] (c3 c2 c1 c0 e3 e2 e1 e0 : K)
    (h : C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 =
      C e3 * X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0) :
    c3 = e3 ∧ c2 = e2 ∧ c1 = e1 ∧ c0 = e0 := by
  have h3 := congrArg (fun P : K[X] => P.coeff 3) h
  have h2 := congrArg (fun P : K[X] => P.coeff 2) h
  have h1 := congrArg (fun P : K[X] => P.coeff 1) h
  have h0 := congrArg (fun P : K[X] => P.coeff 0) h
  simp [Polynomial.coeff_X, Polynomial.coeff_C] at h3 h2 h1 h0
  exact ⟨h3, h2, h1, h0⟩

private lemma OMA.quad_coeffs {K : Type} [Field K] (c2 c1 c0 e2 e1 e0 : K)
    (h : C c2 * X ^ 2 + C c1 * X + C c0 = C e2 * X ^ 2 + C e1 * X + C e0) :
    c2 = e2 ∧ c1 = e1 ∧ c0 = e0 := by
  have h2 := congrArg (fun P : K[X] => P.coeff 2) h
  have h1 := congrArg (fun P : K[X] => P.coeff 1) h
  have h0 := congrArg (fun P : K[X] => P.coeff 0) h
  simp [Polynomial.coeff_X, Polynomial.coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

private lemma OMA.cubic_congr {K : Type} [Field K] (c3 c2 c1 c0 e3 e2 e1 e0 : K)
    (h3 : c3 = e3) (h2 : c2 = e2) (h1 : c1 = e1) (h0 : c0 = e0) :
    C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 =
      C e3 * X ^ 3 + C e2 * X ^ 2 + C e1 * X + C e0 := by
  rw [h3, h2, h1, h0]

private lemma OMA.quad_congr {K : Type} [Field K] (c2 c1 c0 e2 e1 e0 : K)
    (h2 : c2 = e2) (h1 : c1 = e1) (h0 : c0 = e0) :
    C c2 * X ^ 2 + C c1 * X + C c0 = C e2 * X ^ 2 + C e1 * X + C e0 := by
  rw [h2, h1, h0]

private lemma OMA.shapeAt_expand {K : Type} [Field K] (μ a b c d : K) :
    shapeAt μ (C a * X + C b) (C c * X + C d) =
      C (a ^ 2 - μ * c ^ 2) * X ^ 2 + C (2 * a * b - 2 * μ * c * d) * X +
        C (b ^ 2 - μ * d ^ 2) := by
  unfold OMA.S_arxiv_2306_08612.shapeAt
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  ring

private lemma OMA.shape_expand {K : Type} [Field K] (l μ : K) :
    C l * shape μ = C l * X ^ 2 + C 0 * X + C (-(l * μ)) := by
  unfold OMA.S_arxiv_2306_08612.shape
  simp only [map_zero, map_neg, map_mul]
  ring

private lemma OMA.positionAt_expand {K : Type} [Field K] (q : Standard K) (a b c d : K) :
    positionAt q (C a * X + C b) (C c * X + C d) =
      C (q.h * (a ^ 3 + 3 * q.μ * a * c ^ 2) + q.k * (3 * a ^ 2 * c + q.μ * c ^ 3)) * X ^ 3 +
      C (q.h * (3 * a ^ 2 * b + 3 * q.μ * (2 * a * c * d + b * c ^ 2)) +
          q.k * (3 * (a ^ 2 * d + 2 * a * b * c) + 3 * q.μ * c ^ 2 * d)) * X ^ 2 +
      C (q.h * (3 * a * b ^ 2 + 3 * q.μ * (a * d ^ 2 + 2 * b * c * d)) +
          q.k * (3 * (b ^ 2 * c + 2 * a * b * d) + 3 * q.μ * c * d ^ 2)) * X +
      C (q.h * (b ^ 3 + 3 * q.μ * b * d ^ 2) + q.k * (3 * b ^ 2 * d + q.μ * d ^ 3)) := by
  unfold OMA.S_arxiv_2306_08612.positionAt
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

private lemma OMA.position_expand {K : Type} [Field K] (l : K) (p : Standard K) :
    C l * position p =
      C (l * p.h) * X ^ 3 + C (3 * l * p.k) * X ^ 2 + C (3 * l * p.μ * p.h) * X +
        C (l * p.μ * p.k) := by
  unfold OMA.S_arxiv_2306_08612.position
  simp only [map_mul, map_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08612.main := by
  intro K _ h2 p q hp hq
  constructor
  · rintro ⟨a, b, c, d, l, hdet, hl, hshape, hpos⟩
    rw [OMA.shapeAt_expand, OMA.shape_expand] at hshape
    rw [OMA.positionAt_expand, OMA.position_expand] at hpos
    obtain ⟨e1, e2, e3⟩ := OMA.quad_coeffs _ _ _ _ _ _ hshape
    obtain ⟨f3, -, -, f0⟩ := OMA.cubic_coeffs _ _ _ _ _ _ _ _ hpos
    have e2' : a * b = q.μ * c * d := by
      have h4 : (2 : K) * (a * b - q.μ * c * d) = 0 := by linear_combination e2
      rcases mul_eq_zero.mp h4 with h | h
      · exact absurd h h2
      · linear_combination h
    obtain ⟨s, hs⟩ : ∃ s : K, s * l = a * d - b * c := ⟨(a * d - b * c) / l, by field_simp⟩
    have hs0 : s ≠ 0 := by
      intro h0
      apply hdet
      rw [← hs, h0, zero_mul]
    have hd : d = s * a := by
      apply mul_left_cancel₀ hl
      linear_combination (-a) * hs - d * e1 + c * e2'
    have hb : b = s * q.μ * c := by
      apply mul_left_cancel₀ hl
      linear_combination (-(q.μ * c)) * hs - b * e1 + a * e2'
    subst hd
    subst hb
    have hμ : p.μ = q.μ * s ^ 2 := by
      apply mul_left_cancel₀ hl
      linear_combination e3 + (q.μ * s ^ 2) * e1
    refine ⟨s, a, c, hμ, ?_, ?_, ?_⟩
    · show a ^ 2 - q.μ * c ^ 2 ≠ 0
      rw [e1]
      exact hl
    · show (a ^ 2 - q.μ * c ^ 2) * p.h =
        q.h * (a ^ 3 + 3 * q.μ * a * c ^ 2) + q.k * (3 * a ^ 2 * c + q.μ * c ^ 3)
      linear_combination p.h * e1 - f3
    · show (a ^ 2 - q.μ * c ^ 2) * p.k =
        s * (q.μ * q.h * (3 * a ^ 2 * c + q.μ * c ^ 3) + q.k * (a ^ 3 + 3 * q.μ * a * c ^ 2))
      have hne : s ^ 2 * q.μ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs0) hq.1
      apply mul_left_cancel₀ hne
      rw [hμ] at f0
      linear_combination (s ^ 2 * q.μ * p.k) * e1 - f0
  · rintro ⟨s, a, c, hμ, hN, h1, h3⟩
    have hs0 : s ≠ 0 := by
      intro h0
      apply hp.1
      rw [hμ, h0]
      ring
    have hN' : a ^ 2 - q.μ * c ^ 2 ≠ 0 := hN
    have h1' : (a ^ 2 - q.μ * c ^ 2) * p.h =
        q.h * (a ^ 3 + 3 * q.μ * a * c ^ 2) + q.k * (3 * a ^ 2 * c + q.μ * c ^ 3) := h1
    have h3' : (a ^ 2 - q.μ * c ^ 2) * p.k =
        s * (q.μ * q.h * (3 * a ^ 2 * c + q.μ * c ^ 3) +
          q.k * (a ^ 3 + 3 * q.μ * a * c ^ 2)) := h3
    unfold OMA.S_arxiv_2306_08612.AffineEquivalent
    refine ⟨a, s * q.μ * c, c, s * a, a ^ 2 - q.μ * c ^ 2, ?_, hN', ?_, ?_⟩
    · have h5 : a * (s * a) - s * q.μ * c * c = s * (a ^ 2 - q.μ * c ^ 2) := by ring
      rw [h5]
      exact mul_ne_zero hs0 hN'
    · rw [OMA.shapeAt_expand, OMA.shape_expand]
      apply OMA.quad_congr
      · rfl
      · ring
      · rw [hμ]
        ring
    · rw [OMA.positionAt_expand, OMA.position_expand]
      apply OMA.cubic_congr
      · linear_combination (-1 : K) * h1'
      · linear_combination (-3 : K) * h3'
      · rw [hμ]
        linear_combination (-3 * s ^ 2 * q.μ) * h1'
      · rw [hμ]
        linear_combination (-(s ^ 2 * q.μ)) * h3'
