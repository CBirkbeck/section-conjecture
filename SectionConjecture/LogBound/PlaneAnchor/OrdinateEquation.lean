import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial

/-- On a finite free chart, the characteristic polynomial of a generically
primitive ordinate gives exactly the kernel of polynomial evaluation. -/
theorem ordinate_equation {R S K L : Type} [CommRing R] [CommRing S] [Field K] [Field L]
    [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [Algebra R K] [Algebra R L] [Algebra S L] [Algebra K L]
    [IsScalarTower R K L] [IsScalarTower R S L] [FiniteDimensional K L]
    (hinj : Function.Injective (algebraMap R K))
    (hrank : Module.finrank R S = Module.finrank K L)
    (y : S) (hgen : IntermediateField.adjoin K {algebraMap S L y} = ⊤) :
    let H := (Algebra.lmul R S y).charpoly
    H.map (algebraMap R K) = minpoly K (algebraMap S L y) ∧
      ∀ f : R[X], aeval y f = 0 ↔ H ∣ f := by
  intro H
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  -- A polynomial killing `y` kills its image in `L` once the coefficients are moved to `K`.
  have key {f : R[X]} (hf : aeval y f = 0) :
      aeval (algebraMap S L y) (f.map (algebraMap R K)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, hf, map_zero]
  have hH : H.Monic := LinearMap.charpoly_monic _
  have hy : aeval y H = 0 := Algebra.aeval_self_charpoly_lmul y
  have hint : IsIntegral K (algebraMap S L y) := IsIntegral.of_finite K _
  have heq : H.map (algebraMap R K) = minpoly K (algebraMap S L y) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hH.map _)
      (minpoly.dvd K _ (key hy)) ?_
    have hdeg : H.natDegree = Module.finrank R S := LinearMap.charpoly_natDegree _
    rw [hH.natDegree_map, hdeg, hrank, ← IntermediateField.finrank_top', ← hgen,
      IntermediateField.adjoin.finrank hint]
  refine ⟨heq, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · rw [← map_dvd_map (algebraMap R K) hinj hH, heq]
    exact minpoly.dvd K _ (key hf)
  · rintro ⟨g, rfl⟩
    rw [map_mul, hy, zero_mul]

end SectionConjecture.LogBound.PlaneAnchor
