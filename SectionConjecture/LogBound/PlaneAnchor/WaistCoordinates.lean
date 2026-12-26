import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integral cycle and waist bases for the two-component graph

For step 5 of the C2 curve construction: the columns of `crossingColumns p` span the
integral kernel of `twoIncidence p`,
the kernel of the transposed crossing matrix is the image of the transposed incidence matrix,
and `crossingColumns_product` computes `(crossingColumns p)ᵀ * crossingColumns q`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Graph

open Matrix

variable {I : Type}

/-- The tree edge joins the two components. The other edges have
incidence coefficient 1 for a joining node and 0 for a self-node. -/
def twoIncidence (p : I → ℤ) : Matrix Bool (Option I) ℤ :=
  Matrix.of fun v e => if v = true then Option.elim e 1 p else -(Option.elim e 1 p)

variable [DecidableEq I]

/-- Column i crosses edge i, returning along the tree edge when needed. -/
def crossingColumns (p : I → ℤ) : Matrix (Option I) I ℤ :=
  Matrix.of fun e i => Option.elim e (-p i) (fun j => if j = i then 1 else 0)

variable [Fintype I]

/-- The incidence matrix kills every crossing column. -/
private theorem twoIncidence_mul_crossingColumns (p : I → ℤ) :
    twoIncidence p * crossingColumns p = 0 := by
  ext v i
  cases v <;> simp [Matrix.mul_apply, twoIncidence, crossingColumns, Fintype.sum_option]

/-- The fundamental cycles generate the full integral kernel. -/
theorem crossingColumns_range (p : I → ℤ) :
    LinearMap.range (crossingColumns p).mulVecLin =
      LinearMap.ker (twoIncidence p).mulVecLin := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, rfl⟩
    rw [Matrix.mulVec_mulVec, twoIncidence_mul_crossingColumns, Matrix.zero_mulVec]
  · intro hz
    -- The true row of `twoIncidence p *ᵥ z = 0` determines the tree coordinate.
    have h := congrFun hz true
    simp only [Matrix.mulVec, dotProduct, twoIncidence, Matrix.of_apply, ↓reduceIte,
      Fintype.sum_option, Option.elim_none, one_mul, Option.elim_some, Pi.zero_apply] at h
    refine ⟨fun i => z (some i), funext fun e => ?_⟩
    cases e with
    | none =>
      simp only [Matrix.mulVec, dotProduct, crossingColumns, Matrix.of_apply, Option.elim_none,
        neg_mul, Finset.sum_neg_distrib]
      exact neg_eq_of_add_eq_zero_left h
    | some j => simp [Matrix.mulVec, dotProduct, crossingColumns]

/-- Evaluate an edge vector against the fundamental cycles. -/
theorem waistCoordinates_apply (p : I → ℤ) (z : Option I → ℤ) (i : I) :
    ((crossingColumns p).transpose *ᵥ z) i = z (some i) - p i * z none := by
  simp [Matrix.mulVec, dotProduct, crossingColumns, Fintype.sum_option, neg_add_eq_sub]

/-- The only relations on waist circles are the component relations. -/
theorem waistCoordinates_ker (p : I → ℤ) :
    LinearMap.ker (crossingColumns p).transpose.mulVecLin =
      LinearMap.range (twoIncidence p).transpose.mulVecLin := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · -- Zero waist coordinates force `z = z none • (1, p)`; take potentials `z none` and `0`.
    intro hz
    refine ⟨fun v => if v = true then z none else 0, funext fun e => ?_⟩
    cases e with
    | none => simp [Matrix.mulVec, dotProduct, twoIncidence]
    | some i =>
      have h : _ = (0 : ℤ) := congrFun hz i
      rw [waistCoordinates_apply, sub_eq_zero] at h
      simpa [Matrix.mulVec, dotProduct, twoIncidence] using h.symm
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, twoIncidence_mul_crossingColumns,
      Matrix.transpose_zero, Matrix.zero_mulVec]

/-- At q = 0 this gives a section of the waist coordinates.
At q = p it gives the crossing-to-waist matrix for unit smoothing orders. -/
theorem crossingColumns_product (p q : I → ℤ) (i j : I) :
    ((crossingColumns p).transpose * crossingColumns q) i j =
      (if i = j then 1 else 0) + p i * q j := by
  change ((crossingColumns p).transpose *ᵥ fun e => crossingColumns q e j) i = _
  rw [waistCoordinates_apply]
  simp [crossingColumns]

end SectionConjecture.LogBound.PlaneAnchor.Graph
