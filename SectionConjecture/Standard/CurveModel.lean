import OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.FieldGeometricConnectedness
import OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality
import OAI.NumberTheory.ShaAV.Statement.AbVar
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Shared.AffineDimension
import SectionConjecture.Curves.Places
import SectionConjecture.Foundations.Jacobian

/-!
# Smooth proper models of curve function fields

Draft Cor 9.4 (`cor:full`), last sentence, uses the Abel map on such a model.
-/

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.FormalGeometry.Completion.Proper.FieldGeometricConnectedness.Construction
open OAI.AlgebraicGeometry.FormalGeometry.Completion.SmoothGeometricIntegrality.Construction

/-- A finitely generated extension of a field of characteristic zero is the fraction field
of a smooth algebra. See the Stacks Project, Lemma 10.140.5, at the generic point. -/
theorem exists_smooth_isFractionRing (K F : Type) [Field K] [CharZero K] [Field F]
    [Algebra K F] [Algebra.EssFiniteType K F] :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra K B) (_ : Algebra B F),
      IsScalarTower K B F ∧ IsFractionRing B F ∧ Algebra.Smooth K B := by
  obtain ⟨A, M, hA, hM⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra K F).mp inferInstance
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp hA
  have : IsFractionRing A F := .of_field A F fun z => by
    obtain ⟨⟨a, m⟩, h⟩ := IsLocalization.surj M z
    exact ⟨a, m, eq_div_of_mul_eq (IsLocalization.map_units F m).ne_zero h⟩
  have : IsLocalization (⊥ : Ideal A).primeCompl F := by
    rw [Ideal.primeCompl_bot]
    infer_instance
  have : Algebra.IsSmoothAt K (⊥ : Ideal A) := Algebra.FormallySmooth.of_equiv
    ((IsLocalization.algEquiv (⊥ : Ideal A).primeCompl F
      (Localization.AtPrime (⊥ : Ideal A))).restrictScalars K)
  obtain ⟨f, hf, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth K (⊥ : Ideal A)
  have hf : f ≠ 0 := mt Ideal.mem_bot.mpr hf
  have hu : IsUnit (algebraMap A F f) :=
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A F)).mpr hf).isUnit
  obtain ⟨B, _, _, _, _, _, hB⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B)
      (_ : Algebra K B) (_ : IsScalarTower K A B), IsLocalization.Away f B ∧ Algebra.Smooth K B :=
    ⟨Localization.Away f, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hs⟩
  let : Algebra B F := (IsLocalization.Away.lift f hu).toAlgebra
  have : IsScalarTower A B F :=
    .of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq f hu a).symm
  have : IsScalarTower K B F := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply K A B, ← IsScalarTower.algebraMap_apply A B F,
      ← IsScalarTower.algebraMap_apply K A F]
  exact ⟨B, inferInstance,
    IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hf),
    inferInstance, inferInstance, inferInstance,
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers f) B F, hB⟩

/-- A universally closed integral scheme over `K` with a point in an extension of `K` in
which `K` is algebraically closed has only the constants as global functions.
See the Stacks Project, Lemma 33.9.3. -/
theorem isIso_appTop_of_algClosed {K F : Type} [Field K] [Field F] [Algebra K F]
    (h : ∀ x : F, IsAlgebraic K x → x ∈ (algebraMap K F).range) {Y : Scheme.{0}}
    [IsIntegral Y] (f : Y ⟶ Spec (.of K)) [UniversallyClosed f] (η : Spec (.of F) ⟶ Y)
    (hη : η ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K F))) : IsIso f.appTop := by
  let φ : K →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  let ψ : Γ(Y, ⊤) →+* F := (η.appTop ≫ (Scheme.ΓSpecIso (.of F)).hom).hom
  have hψφ : ψ.comp φ = algebraMap K F := by
    have : ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) ≫ η.appTop ≫
        (Scheme.ΓSpecIso (.of F)).hom = CommRingCat.ofHom (algebraMap K F) := by
      rw [Category.assoc, ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hη,
        Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    exact congrArg CommRingCat.Hom.hom this
  have hφ : φ.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  let := (isField_of_universallyClosed K f).toField
  have : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨φ.injective, fun a => ?_⟩
    obtain ⟨p, hp, hpa⟩ := hφ a
    have ha : IsIntegral K (ψ a) :=
      ⟨p, hp, by rw [← hψφ, ← Polynomial.hom_eval₂, hpa, map_zero]⟩
    obtain ⟨c, hc⟩ := h (ψ a) ha.isAlgebraic
    exact ⟨c, ψ.injective ((RingHom.congr_fun hψφ c).trans hc)⟩
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of K)).inv f.appTop

/-- A reduced scheme with an irreducible dense open subscheme is integral. -/
theorem isIntegral_of_denseRange {U Y : Scheme.{0}} [IrreducibleSpace U] [IsReduced Y]
    (j : U ⟶ Y) (hj : DenseRange j) : IsIntegral Y := by
  have : IrreducibleSpace Y := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hj.closure_range, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ U).image j j.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- A scheme locally of finite type over a field has the dimension of any irreducible dense
open subscheme. See the Stacks Project, Lemma 33.20.3. -/
theorem topologicalKrullDim_eq_of_denseRange {K : Type} [Field K] {U Y : Scheme.{0}}
    [IrreducibleSpace U] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] (j : U ⟶ Y)
    [IsOpenImmersion j] (hj : DenseRange j) : topologicalKrullDim Y = topologicalKrullDim U := by
  have h (y : Y) : y ≤ j (genericPoint U) := by
    rw [Scheme.le_iff_specializes, specializes_iff_mem_closure,
      ((genericPoint_spec U).image j.continuous).def, Set.image_univ, hj.closure_range]
    trivial
  have hU (x : U) : x ≤ genericPoint U :=
    Scheme.le_iff_specializes.mpr (genericPoint_specializes x)
  rw [Scheme.dim_eq_height h, f.height_eq_of_isOpenImmersion, ← Scheme.dim_eq_height hU]

/-- A function field of one variable over a field of characteristic zero, which is
algebraically closed in it, has a smooth proper geometrically integral curve as its
model. The flat monomorphism identifies the generic point with `Spec F`. On any
nonempty affine open this is localization to the fraction field.

This is not an input: it follows from openai/math and Mathlib. A route:
* `OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.projective_field_model` gives an
  integral projective model `X` with a flat monomorphism `Spec F ⟶ X` over `K`.
* Its generic point is in the smooth locus `U`, by Mathlib's
  `AlgebraicGeometry.Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField`.
* The field `compactify` of `OAI.NumberTheory.Transcendence.Resolution.assembled`
  embeds `U` as a dense open subscheme of a smooth projective `Y`.
* The global sections of `Y` are integral over `K` and embed in `F`, so they are `K`.
  Then `Y` is geometrically connected and geometrically integral, by
  `proper_field_geometricallyConnected_of_appTop_isIso` and
  `proper_smooth_geometricallyIntegral_of_geometricallyConnected` in openai/math.
* The dimension is the transcendence degree, which is one.

`OAI/NumberTheory/PiExponent/Geometry/CurveNormalization*.lean` is an alternative: it
builds the normalization of the projective line in a function field.

See also the Stacks Project, Theorem 53.2.6 and Lemmas 53.2.8 and 33.8.6. -/
theorem IsCurveFunctionField.exists_smoothProjCurve {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    ∃ (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver), Flat η.left ∧ Mono η.left := by
  have := IntermediateField.fg_top_iff.mp hF.fg
  obtain ⟨B, _, _, _, _, _, _, _⟩ := exists_smooth_isFractionRing K F
  let u : Spec (.of B) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K B))
  let i : Spec (.of F) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B F))
  have hu : Smooth u :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr inferInstance)
  have : IsPreimmersion i := .of_isLocalization (nonZeroDivisors B)
  have : Flat i := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat F (nonZeroDivisors B)))
  obtain ⟨M, _, -⟩ :=
    OAI.NumberTheory.Transcendence.Resolution.assemblyStep.compactifyAffine u hu
  have hη : (i ≫ M.j) ≫ M.π = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    rw [Category.assoc, M.over, IsScalarTower.algebraMap_eq K B F, CommRingCat.ofHom_comp,
      Spec.map_comp]
  have : IsProper M.π := IsProjective.isProper M.π
  have : IsReduced M.Y := Smooth.isReduced M.π
  have : IsIntegral M.Y := isIntegral_of_denseRange M.j M.dense
  have : IsIso M.π.appTop := isIso_appTop_of_algClosed hF.algClosed M.π (i ≫ M.j) hη
  have := proper_field_geometricallyConnected_of_appTop_isIso K M.π
  have := proper_smooth_geometricallyIntegral_of_geometricallyConnected M.π
  have hdim : topologicalKrullDim M.Y = 1 := by
    have : Algebra.IsAlgebraic B F := IsLocalization.isAlgebraic F (nonZeroDivisors B)
    have h := trdeg_add_eq K B (A := F)
    rw [trdeg_eq_zero (R := B), add_zero, hF.trdeg_eq_one] at h
    rw [topologicalKrullDim_eq_of_denseRange M.π M.j M.dense, topologicalKrullDim_sp,
      Algebra.FiniteType.ringKrullDim_eq_trdeg K B, h]
    simp
  exact ⟨{
      toOver := Over.mk M.π
      smooth := inferInstanceAs (Smooth M.π)
      proper := inferInstanceAs (IsProper M.π)
      geometricallyIntegral := inferInstanceAs (GeometricallyIntegral M.π)
      dim_eq_one := hdim }, Over.homMk (i ≫ M.j) hη,
    inferInstanceAs (Flat (i ≫ M.j)), inferInstanceAs (Mono (i ≫ M.j))⟩

end SectionConjecture
