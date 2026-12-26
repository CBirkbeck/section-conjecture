import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Div

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Polynomial
open scoped Polynomial.Bivariate

section Helpers

variable {R : Type*} [CommRing R]

/-- The derivative in `X` on `R[X][Y]`, applied to each coefficient in `Y`, as an
`R`-derivation. Its value at `f` is the polynomial `fu` of `residue_coefficient`. -/
private def derivX : Derivation R R[X][Y] R[X][Y] :=
  PolynomialModule.equivPolynomialSelf.compDer derivative'.mapCoeffs

/-- `derivX` unfolds to the coefficientwise derivative used in `residue_coefficient`. -/
private lemma derivX_apply (p : R[X][Y]) :
    derivX p = PolynomialModule.equivPolynomialSelf (derivative'.mapCoeffs p) := rfl

/-- The `Y ^ n` coefficient of `derivX p` is the derivative of that of `p`. -/
private lemma coeff_derivX (p : R[X][Y]) (n : ℕ) :
    (derivX p).coeff n = derivative (p.coeff n) := rfl

/-- The two partial derivatives on `R[X][Y]` commute. -/
private lemma derivX_derivative (p : R[X][Y]) :
    derivX (derivative p) = derivative (derivX p) := by
  ext n : 1
  simp only [coeff_derivX, coeff_derivative, derivative_mul, derivative_add, derivative_natCast,
    derivative_one, mul_zero, add_zero]

/-- `derivX` kills the powers of `Y`. -/
private lemma derivX_X_pow (j : ℕ) : derivX (Y ^ j : R[X][Y]) = 0 := by
  simp [derivX_apply]

/-- `derivX` does not raise the degree in `Y`. -/
private lemma natDegree_derivX_le (p : R[X][Y]) : (derivX p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [coeff_derivX, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

/-- `derivX` lowers the degree in `Y` of a monic polynomial. -/
private lemma natDegree_derivX_le_of_monic {f : R[X][Y]} (hf : f.Monic) :
    (derivX f).natDegree ≤ f.natDegree - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_
  rw [coeff_derivX]
  rcases (show f.natDegree ≤ N by omega).eq_or_lt with h | h
  · rw [← h, hf.coeff_natDegree, derivative_one]
  · rw [coeff_eq_zero_of_natDegree_lt h, derivative_zero]

/-- The residue identity behind `residue_coefficient`: if `f` is monic of degree `d + 1` in `Y`
and `derivX b = 0`, then the `Y ^ d` coefficient of `(∂_Y b * ∂_X f) %ₘ f` is minus the
`X`-derivative of the `Y ^ d` coefficient of `(b * ∂_Y f) %ₘ f`. -/
private lemma coeff_derivative_mul_derivX_modByMonic {f b : R[X][Y]} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d + 1) (hb : derivX b = 0) :
    ((derivative b * derivX f) %ₘ f).coeff d =
      -derivative (((b * derivative f) %ₘ f).coeff d) := by
  have hf1 : f ≠ 1 := by
    rintro rfl
    simp at hd
  set L := (b * derivative f) %ₘ f
  set Q := (b * derivative f) /ₘ f
  set M := (b * derivX f) %ₘ f
  set P := (b * derivX f) /ₘ f
  have h1 : L + f * Q = b * derivative f := modByMonic_add_div _ _
  have h2 : M + f * P = b * derivX f := modByMonic_add_div _ _
  have hL : L.natDegree ≤ d := by
    have : L.natDegree < f.natDegree := natDegree_modByMonic_lt _ hf hf1
    omega
  have hM : M.natDegree ≤ d := by
    have : M.natDegree < f.natDegree := natDegree_modByMonic_lt _ hf hf1
    omega
  have hfz : (derivative f).natDegree ≤ d := (natDegree_derivative_le f).trans (by omega)
  have hfu : (derivX f).natDegree ≤ d := (natDegree_derivX_le_of_monic hf).trans (by omega)
  -- `E` is the error term; `f * E` has degree at most `2 * d`, so `E` has degree below `d`.
  set E := Q * derivX f - P * derivative f
  have hfE : f * E = M * derivative f - L * derivX f := by
    linear_combination (derivX f) * h1 - (derivative f) * h2
  have hE : E = 0 ∨ E.natDegree < d := by
    refine or_iff_not_imp_left.mpr fun hE0 => ?_
    have h3 : (f * E).natDegree = f.natDegree + E.natDegree := hf.natDegree_mul' hE0
    have h4 : (M * derivative f - L * derivX f).natDegree ≤ d + d :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add hM hfz))
        (natDegree_mul_le.trans (add_le_add hL hfu)))
    rw [← hfE, h3] at h4
    omega
  -- Differentiate `h1` in `X` and `h2` in `Y`; the mixed partials of `f` cancel.
  have key : -(derivative b * derivX f) =
      derivX L - derivative M + f * (derivX Q - derivative P) + E := by
    have e1 := congrArg derivX h1
    have e2 := congrArg derivative h2
    simp only [map_add, Derivation.leibniz, hb, derivX_derivative, smul_eq_mul, derivative_mul]
      at e1 e2
    linear_combination e2 - e1
  have hR : (derivative b * derivX f) %ₘ f = -(derivX L - derivative M + E) := by
    refine (div_modByMonic_unique (-(derivX Q - derivative P)) _ hf
      ⟨by linear_combination key, degree_lt_degree ?_⟩).2
    rw [natDegree_neg, hd, Nat.lt_succ_iff]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le ((natDegree_derivX_le L).trans hL) ((natDegree_derivative_le M).trans (by omega))))
      ?_)
    rcases hE with h | h
    · simp [h]
    · exact h.le
  rw [hR, coeff_neg, coeff_add, coeff_sub, coeff_derivX, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hM), zero_mul, sub_zero]
  rcases hE with h | h
  · rw [h, coeff_zero, add_zero]
  · rw [coeff_eq_zero_of_natDegree_lt h, add_zero]

end Helpers

/-- In the infinity chart, X is u and Y is z. After monic reduction in z,
the coefficient that could produce a negative power of x vanishes. -/
theorem residue_coefficient {R : Type*} [CommRing R] (f : R[X][Y]) (hf : f.Monic)
    (m j : ℕ) (hm : 0 < m) (hmj : m < j) (hj : j < f.natDegree) :
    let u : R[X][Y] := C X
    let b : R[X][Y] := Y ^ j
    let fu : R[X][Y] := PolynomialModule.equivPolynomialSelf (derivative'.mapCoeffs f)
    let B := ((m : R[X][Y]) * b * derivative f + u * derivative b * fu) %ₘ f
    (B.coeff (f.natDegree - 1)).coeff m = 0 := by
  intro u b fu B
  obtain ⟨d, hd⟩ : ∃ d, f.natDegree = d + 1 := ⟨f.natDegree - 1, by omega⟩
  have key := coeff_derivative_mul_derivX_modByMonic hf hd (derivX_X_pow j)
  have hB : B = (m : R[X]) • ((b * derivative f) %ₘ f) +
      (X : R[X]) • ((derivative b * derivX f) %ₘ f) := by
    rw [← smul_modByMonic, ← smul_modByMonic, ← add_modByMonic, smul_eq_C_mul, smul_eq_C_mul,
      map_natCast, ← mul_assoc, ← mul_assoc]
    rfl
  rw [hB, hd, Nat.add_sub_cancel, coeff_add, coeff_smul, coeff_smul, key, smul_eq_mul,
    smul_eq_mul]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [coeff_add, mul_neg, coeff_neg, coeff_X_mul, coeff_derivative, coeff_natCast_mul]
  push_cast
  ring

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
