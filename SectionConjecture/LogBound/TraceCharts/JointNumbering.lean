import SectionConjecture.LogBound.TraceCharts.MarkingAlgebra

/-!
# One algebraic numbering of the joint markings at every place

Trlist 45–63, trchoice 244–255, Proof-PrescribedRows §§1 and 8.2.
Choose the numbering before changing the embedding. Require the
actual images of all named frames, including those at repeated visits.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.MarkingAlgebra

open OAI.NumberTheory.Transcendence PiTensorProduct
open scoped TensorProduct

/-- The lift order and the list of joint frame assignments over
each lift give one numbering of the full tensor product. At each
place where the lifts and assignments specialize bijectively, this
same numbering evaluates to the full list with its original labels. -/
def JointNumberingGoal : Prop :=
  ∀ {J R E K Γ : Type} [Fintype J] [DecidableEq J] [CommRing R] [CommRing E]
    [Algebra R E] [Field K] (A : J → Type) [∀ j, CommRing (A j)] [∀ j, Algebra E (A j)]
    {c : ℕ} (χ : R →+* K) (f : Γ ≃ Sol χ E)
    (g : ∀ x, Fin c ≃ (∀ j, Sol (f x).toRingHom (A j))),
    ∃ e : Γ × Fin c ≃ Sol χ (⨂[E] j, A j),
      (∀ z, jointEquiv χ (e z) = ⟨f z.1, g z.1 z.2⟩) ∧
      ∀ {L : Type} [Field L] (v : K →+* L),
        Function.Bijective (fun q : Sol χ E => q.map v) →
        (∀ x : Γ, Function.Bijective
          (fun t : ∀ j, Sol (f x).toRingHom (A j) => fun j => (t j).map v)) →
        ∃ ev : Γ × Fin c ≃ Sol (v.comp χ) (⨂[E] j, A j),
          ∀ z, ev z = (e z).map v ∧
            (jointEquiv (v.comp χ) (ev z)).1 = (f z.1).map v ∧
            ∀ j (a : A j), ev z (singleAlgHom j a) = v (g z.1 z.2 j a)

/-- Evaluating a joint marking along `v` evaluates its marking of the
base and its marking of every factor. -/
theorem jointEquiv_map {ι R F K L : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [CommRing F] [CommRing K] [CommRing L] [Algebra R F] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)] (χ : R →+* K) (v : K →+* L)
    (q : Sol χ (⨂[F] i, A i)) :
    jointEquiv (v.comp χ) (q.map v) =
      ⟨(jointEquiv χ q).1.map v, fun i => ((jointEquiv χ q).2 i).map v⟩ :=
  rfl

/-- The numbering `z ↦ (jointEquiv χ).symm ⟨f z.1, g z.1 z.2⟩` is chosen
before the embedding. Since `jointEquiv` commutes with evaluation
(`jointEquiv_map`), its evaluation at `v` is again a numbering when
the base and the fibres specialize bijectively. -/
theorem joint_numbering : JointNumberingGoal := by
  intro J R E K Γ _ _ _ _ _ _ A _ _ c χ f g
  obtain ⟨e, he⟩ : ∃ e : Γ × Fin c ≃ Sol χ (⨂[E] j, A j),
      ∀ z, jointEquiv χ (e z) = ⟨f z.1, g z.1 z.2⟩ :=
    ⟨(Equiv.sigmaEquivProd Γ (Fin c)).symm.trans
      ((Equiv.sigmaCongr (β₂ := fun q : Sol χ E => ∀ j, Sol q.toRingHom (A j)) f g).trans
        (jointEquiv χ).symm), fun z => (jointEquiv χ).apply_symm_apply _⟩
  refine ⟨e, he, fun {L} _ v hbase hfib => ?_⟩
  have hmap (z : Γ × Fin c) : jointEquiv (v.comp χ) ((e z).map v) =
      ⟨(f z.1).map v, fun j => (g z.1 z.2 j).map v⟩ := by
    rw [jointEquiv_map, he]
  have hinj : Function.Injective fun z => (e z).map v := by
    rintro ⟨x, n⟩ ⟨x', n'⟩ h
    have h' := congrArg (jointEquiv (v.comp χ)) h
    simp only [hmap] at h'
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h'
    obtain rfl : x = x' := f.injective (hbase.1 h₁)
    obtain rfl : n = n' := (g x).injective ((hfib x).1 (eq_of_heq h₂))
    rfl
  have hsurj : Function.Surjective fun z => (e z).map v := by
    intro w
    obtain ⟨⟨p, s⟩, rfl⟩ := (jointEquiv (v.comp χ)).symm.surjective w
    obtain ⟨q, rfl⟩ := hbase.2 p
    obtain ⟨x, rfl⟩ := f.surjective q
    obtain ⟨t, rfl⟩ := (hfib x).2 s
    obtain ⟨n, rfl⟩ := (g x).surjective t
    exact ⟨(x, n), (jointEquiv (v.comp χ)).eq_symm_apply.mpr (hmap (x, n))⟩
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun z => ⟨rfl, ?_, fun j a => ?_⟩⟩
  · exact congrArg Sigma.fst (hmap z)
  · exact congrArg (fun p => v (p.2 j a)) (he z)

end SectionConjecture.LogBound.TraceCharts.MarkingAlgebra
