import SectionConjecture.LogBound.TorusCharts.AuxiliaryRoutes

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre.LineData

open Vertical AV

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L}

/-- The subdivided routes of a punctured line list every vertex–hole pair
except possibly the cusp at the base vertex. -/
theorem listed_of_punctured (P : PeriodBounds.MarkedSystems.PuncturedLineData B.ring)
    (hc : P.cusp) {A : Type} {target : A → Unit} {σ : k →+* ℂ} {c : ℂ} [Finite P.holes]
    (p : (ofPunctured P hc).Paths σ c target) {ε : ℝ} {m : ℕ}
    (b : PathBoxes p.routes.path p.routes.patches ε (m + 2))
    (w : Routes.Vertex (Option Unit) A m → B.ring) (h₀ : w (.inl none) = 0) :
    ∀ j, ∀ y ∈ P.holes, (y = 0 ∧ w j = 0) ∨
      ∃ h, (p.routes.diagram b).puncture h = (j, y) := by
  rintro (e | q) y hy
  · by_cases h : e = none ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨rfl, h₀⟩
    · exact .inr ⟨.inr ⟨(e, ⟨y, hy⟩), fun h' => h ⟨h'.1, congrArg Subtype.val h'.2⟩⟩, rfl⟩
  · exact .inr ⟨.inl (q, ⟨y, hy⟩), rfl⟩

end SectionConjecture.LogBound.TorusCharts.Centre.LineData
