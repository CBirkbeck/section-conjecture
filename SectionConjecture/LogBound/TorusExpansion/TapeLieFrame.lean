import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual
import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariant
import SectionConjecture.LogBound.Extension.Algebraic
import SectionConjecture.LogBound.InverseChart.EtaleCoordinates
import SectionConjecture.LogBound.RegularForms.Entries
import SectionConjecture.LogBound.TorusCharts.Translated

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Vertical InverseChart

/-- Identify the rational Lie frame in the order used by the primitive.
Horizontal entries are the selected original generators and vertical
entries are the kernel coordinates relative to the normalized section. -/
def TapeLieFrameGoal : Prop :=
  ∀ {k σ : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
    (W : Vertical.Universal G n) (s : W.family.Normalized O)
    {u : σ → O.R} (b : Parameters O.origin u) (e : b.J ⊕ Fin n ≃ Fin r),
    r = n + (model G).dim ∧
    ∃ (D : Module.Basis (Fin r) k W.E.total.ratLie) (lie : Fin r ↪ σ ⊕ Fin n),
      (∀ i, lie i = Sum.map b.index id (e.symm i)) ∧
      (∀ (P : FormalExtension.Primitive s e) i, RegularForms.entries P u (lie i) = P.series i) ∧
      ∀ v : W.E.total.ratLie, ∃ x : O.R →ₐ[k] DualNumber k,
        (∀ a, x a = ⟨O.origin a, ∑ j, b.slope a j * D.equivFun v (e (.inl j))⟩) ∧
        v.dualPt.val =
          (show W.E.total.pt (base k (DualNumber k)) from
            FormalExtension.split s x (fun j => ⟨0, D.equivFun v (e (.inr j))⟩)).val

noncomputable section

open OAI.NumberTheory.Transcendence AlgebraicGeometry

namespace TapeLieFrame

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {σ : Type} {u : σ → O.R}

/-! ### Dual-number points of the origin chart -/

/-- The dual-number point of the origin chart with a given linear part. -/
def jet (φ : (aug O.origin).Cotangent →ₗ[k] k) : O.R →ₐ[k] DualNumber k :=
  { (InverseChart.tangent O.origin φ).dualHom with
    commutes' := fun c => TrivSqZeroExt.ext (O.origin.commutes c) (by
      change (InverseChart.tangent O.origin φ) (algebraMap k O.R c) = 0
      exact RingHom.Tangent.base _ c) }

/-- Values of `jet`. -/
theorem jet_apply (φ : (aug O.origin).Cotangent →ₗ[k] k) (a : O.R) :
    jet φ a = ⟨O.origin a, φ (linear O.origin a)⟩ := rfl

/-- The tangent vector at the origin of a dual-number point. -/
private def tangentOf (x : O.R →ₐ[k] DualNumber k) (hx : ∀ a, (x a).fst = O.origin a) :
    (algebraMap k O.R).Tangent O.origin.toRingHom :=
  RingHom.Tangent.mk (fun a => (x a).snd) (fun a c => by simp)
    (fun a c => by
      change (x (a * c)).snd = O.origin a * (x c).snd + O.origin c * (x a).snd
      rw [map_mul, DualNumber.snd_mul, hx, hx]
      ring)
    (fun c => by simp)

/-- A dual-number point at the origin is the jet of its values on the coordinates. -/
theorem eq_jet (b : Parameters O.origin u) (x : O.R →ₐ[k] DualNumber k)
    (hx : ∀ a, (x a).fst = O.origin a) :
    x = jet (b.basis.constr k fun j => (x (b.coord j)).snd) := by
  refine AlgHom.ext fun a => TrivSqZeroExt.ext (hx a) ?_
  have h := InverseChart.tangent_eq_zero O.origin b.basis (fun j => (b.linear_coord j).symm)
    (tangentOf x hx - InverseChart.tangent O.origin
      (b.basis.constr k fun j => (x (b.coord j)).snd))
    (fun j => by
      rw [RingHom.Tangent.sub_apply, sub_eq_zero]
      change (x (b.coord j)).snd = (b.basis.constr k _) (linear O.origin (b.coord j))
      rw [b.linear_coord, Module.Basis.constr_basis]) a
  rw [RingHom.Tangent.sub_apply, sub_eq_zero] at h
  exact h

/-- A jet with prescribed values on the selected coordinates, through the slopes. -/
theorem jet_constr_apply (b : Parameters O.origin u) (c : b.J → k) (a : O.R) :
    jet (b.basis.constr k c) a = ⟨O.origin a, ∑ j, b.slope a j * c j⟩ := by
  rw [jet_apply, Module.Basis.constr_apply_fintype]
  simp only [Module.Basis.equivFun_apply, smul_eq_mul, Parameters.slope]
  rfl

/-- A jet with prescribed values takes them on the selected coordinates. -/
theorem jet_constr_coord (b : Parameters O.origin u) (c : b.J → k) (j : b.J) :
    (jet (b.basis.constr k c) (b.coord j)).snd = c j := by
  change b.basis.constr k c (linear O.origin (b.coord j)) = c j
  rw [b.linear_coord, Module.Basis.constr_basis]

/-- A point of the extension over the dual numbers which reduces to zero has
section and fibre coordinates on the origin chart. -/
theorem exists_split {n : ℕ} {V : Vertical.Family G n} (s : V.Normalized O)
    (P : V.B (DualNumber k)) (hP : V.map (TrivSqZeroExt.fstHom k k k) P = 0) :
    ∃ (x : O.R →ₐ[k] DualNumber k) (z : Fin n → DualNumber k),
      (∀ a, (x a).fst = O.origin a) ∧ (∀ l, (z l).fst = 0) ∧
        P = FormalExtension.split s x z := by
  set ρ : DualNumber k →ₐ[k] k := TrivSqZeroExt.fstHom k k k
  have hY : G.map ρ (V.π _ P) = O.toChart.point O.origin := by
    rw [← V.project, hP, map_zero, O.point_origin]
  obtain ⟨d, hd, g, hg⟩ := TorusCharts.in_chart (C := O.toChart) (V.π _ P) ρ O.origin hY
  have hu : IsUnit ((AlgHom.id k (DualNumber k)) d) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hd)
  set L := Division.Fractions.lift d (AlgHom.id k (DualNumber k)) hu
  set x := L.comp g
  have hx : G.map x (Vertical.Family.chartPoint O) = V.π _ P := by
    rw [G.map_comp]
    change G.map L (G.map g (Additive.ofMul O.inclusion)) = _
    rw [hg, ← G.map_comp, Division.Fractions.lift_comp, G.map_id]
  obtain ⟨z, hz⟩ := (V.kernel (P - V.map x s.val)).mp (by
    rw [map_sub, V.project, s.proj, ← hx]
    exact sub_self _)
  have hP' : P = FormalExtension.split s x z := by
    rw [FormalExtension.split, hz, add_sub_cancel]
  have hx0 : ρ.comp x = O.origin := by
    apply Division.Infinitesimal.injective O
    rw [G.map_comp, hx, ← V.project, hP, map_zero]
    exact O.point_origin.symm
  refine ⟨x, z, fun a => DFunLike.congr_fun hx0 a, fun l => ?_, hP'⟩
  have h0 := congrArg (V.map ρ) hP'
  rw [hP, FormalExtension.map_split, hx0, ← FormalExtension.split_zero s] at h0
  exact congrFun (FormalExtension.split_inj s h0).2.symm l

/-! ### Lie vectors as dual-number points over the algebra -/

/-- The thickened rational point is the structure map of the dual numbers. -/
theorem thick_rat : AGp.thick (Sp.pt (RingHom.id k)) = base k (DualNumber k) := by
  rw [AGp.thick, Sp.pt_map, RingHom.comp_id]

/-- Read a dual-number point over the rational point as a point over `k[ε]`. -/
private def toBase (A : AGp (Sp k)) :
    A.pt (AGp.thick (Sp.pt (RingHom.id k))) →+ A.pt (base k (DualNumber k)) :=
  A.map (RingHom.id _) (by rw [Scheme.pt.map_id, thick_rat])

private theorem toBase_val (A : AGp (Sp k)) (P : A.pt (AGp.thick (Sp.pt (RingHom.id k)))) :
    (toBase A P).val = P.val :=
  Scheme.pt.map_id _

private theorem toBase_injective (A : AGp (Sp k)) : Function.Injective (toBase A) :=
  fun P Q h => AGp.pt.ext (by rw [← toBase_val A P, ← toBase_val A Q, h])

private theorem base_rat : (base k k).map (RingHom.id k) = Sp.pt (RingHom.id k) := by
  rw [Scheme.pt.map_id]
  rfl

/-- The neutral elements over the two descriptions of the rational point. -/
private theorem zero_val_rat (A : AGp (Sp k)) :
    (0 : A.pt (base k k)).val = (0 : A.pt (Sp.pt (RingHom.id k))).val := by
  rw [← A.map_zero_val (RingHom.id k) base_rat, Scheme.pt.map_id]

/-- The base point of a jet. -/
theorem jet_base (φ : (aug O.origin).Cotangent →ₗ[k] k) :
    (base k O.R).map (jet φ).toRingHom = AGp.thick (Sp.pt (RingHom.id k)) := by
  rw [Sp.pt_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, thick_rat]

variable {n : ℕ} (W : Vertical.Universal G n) (s : W.family.Normalized O)

/-- The normalized section as a point of the total group. -/
private def sec : W.E.total.pt (base k O.R) := s.val

/-- The tangent vector of the normalized section along a linear form at the origin. -/
def horizontal (φ : (aug O.origin).Cotangent →ₗ[k] k) : W.E.total.ratLie :=
  W.E.total.dlog _ (W.E.total.map (jet φ).toRingHom (jet_base φ) (sec W s))

/-- A jet of the normalized section reduces to zero. -/
private theorem redDual_jet (φ : (aug O.origin).Cotangent →ₗ[k] k) :
    W.E.total.redDual _ (W.E.total.map (jet φ).toRingHom (jet_base φ) (sec W s)) = 0 := by
  have hz : W.E.total.map O.origin.toRingHom (base_map O.origin) (sec W s) = 0 := s.zero
  have he : (DualNumber.red k).comp (jet φ).toRingHom = O.origin.toRingHom :=
    RingHom.ext fun a => rfl
  apply AGp.pt.ext
  rw [AGp.val_redDual, AGp.val_map, Scheme.pt.map_map, he, ← zero_val_rat, ← hz, AGp.val_map]

/-- A horizontal vector is the section evaluated at the jet. -/
private theorem toBase_dualPt_horizontal (φ : (aug O.origin).Cotangent →ₗ[k] k) :
    toBase _ (horizontal W s φ).dualPt =
      W.E.total.map (jet φ).toRingHom (base_map (jet φ)) (sec W s) := by
  rw [horizontal, AGp.dualPt_dlog, redDual_jet, map_zero, sub_zero]
  apply AGp.pt.ext
  rw [toBase_val, AGp.val_map, AGp.val_map]

/-- Additivity of `horizontal`, read off from the invariant differentials. -/
theorem horizontal_add (φ ψ : (aug O.origin).Cotangent →ₗ[k] k) :
    horizontal W s (φ + ψ) = horizontal W s φ + horizontal W s ψ := by
  let _ : Algebra O.R k := O.origin.toRingHom.toAlgebra
  have _ : IsScalarTower k O.R k :=
    IsScalarTower.of_algebraMap_eq fun c => (O.origin.commutes c).symm
  let δ (χ : (aug O.origin).Cotangent →ₗ[k] k) : Derivation k O.R k :=
    RingHom.Tangent.derivationEquiv k O.R k (InverseChart.tangent O.origin χ)
  have key (χ : (aug O.origin).Cotangent →ₗ[k] k) (ℓ : Module.Dual k W.E.total.ratLie) :
      ℓ (horizontal W s χ) = (δ χ).liftKaehlerDifferential (AGp.invariant ℓ (sec W s)) := by
    rw [AGp.lift_invariant ℓ (sec W s) (δ χ) (jet χ).toRingHom (jet_base χ) (fun a => rfl),
      AGp.extendDual_id]
    rfl
  have hδ : δ (φ + ψ) = δ φ + δ ψ := Derivation.ext fun a => rfl
  have hl : (δ φ + δ ψ).liftKaehlerDifferential =
      (δ φ).liftKaehlerDifferential + (δ ψ).liftKaehlerDifferential :=
    map_add (KaehlerDifferential.linearMapEquivDerivation k O.R).symm _ _
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun ℓ => ?_)
  rw [map_sub, map_add, key, key, key, hδ, hl, LinearMap.add_apply, sub_self]

/-- Homogeneity of `horizontal`, by rescaling `ε`. -/
theorem horizontal_smul (t : k) (φ : (aug O.origin).Cotangent →ₗ[k] k) :
    horizontal W s (t • φ) = t • horizontal W s φ := by
  have he : (AGp.dualScale t).comp (jet φ).toRingHom = (jet (t • φ)).toRingHom :=
    RingHom.ext fun a => rfl
  rw [horizontal, horizontal, ← AGp.dlog_dualScale, AGp.map_map]
  exact congrArg (W.E.total.dlog _) (DFunLike.congr_fun (AGp.map_congr he.symm) _)

/-- The horizontal tangent vectors, as a linear map. -/
def horizontalₗ : ((aug O.origin).Cotangent →ₗ[k] k) →ₗ[k] W.E.total.ratLie where
  toFun := horizontal W s
  map_add' := horizontal_add W s
  map_smul' := horizontal_smul W s

/-- The kernel vector with the given coordinates. -/
def vertical : (Fin n → k) →ₗ[k] W.E.total.ratLie :=
  (W.E.i.d _).comp (W.coords.lie _).symm.toLinearMap

/-- A vertical vector is the kernel point with the given coordinates. -/
private theorem toBase_dualPt_vertical (w : Fin n → k) :
    toBase _ (vertical W w).dualPt =
      W.E.i.pt _ ((W.coords.pt (base k (DualNumber k))).symm fun l => TrivSqZeroExt.inr (w l)) := by
  rw [vertical, LinearMap.comp_apply, LinearEquiv.coe_coe, AGp.dualPt_d, toBase,
    ← W.E.i.naturality]
  congr 1
  apply W.coords.ext_pt
  intro l
  rw [AGp.VectorCoords.val_map, RingHom.id_apply,
    AGp.VectorCoords.val_def _ ((W.coords.pt _).symm _), AddEquiv.apply_symm_apply]
  refine (W.coords.val_dualPt _ l).trans (TrivSqZeroExt.ext rfl ?_)
  exact congrFun ((W.coords.lie _).apply_symm_apply w) l

variable (b : Parameters O.origin u) {r : ℕ} (e : b.J ⊕ Fin n ≃ Fin r)

/-- The coordinates of the Lie algebra in the order of the primitive. -/
def frame : (Fin r → k) →ₗ[k] W.E.total.ratLie :=
  (horizontalₗ W s).comp ((b.basis.constr k).toLinearMap.comp
    (LinearMap.funLeft k k (e ∘ Sum.inl))) +
    (vertical W).comp (LinearMap.funLeft k k (e ∘ Sum.inr))

/-- The two parts of `frame`. -/
theorem frame_apply (y : Fin r → k) :
    frame W s b e y = horizontal W s (b.basis.constr k fun j => y (e (.inl j))) +
      vertical W (fun l => y (e (.inr l))) := rfl

/-- The dual-number point of a frame vector in section and fibre coordinates. -/
private theorem toBase_dualPt_frame (y : Fin r → k) :
    toBase _ (frame W s b e y).dualPt =
      FormalExtension.split s (jet (b.basis.constr k fun j => y (e (.inl j))))
        (fun l => ⟨0, y (e (.inr l))⟩) := by
  rw [frame_apply, AGp.dualPt_add, map_add, toBase_dualPt_horizontal, toBase_dualPt_vertical]
  rfl

/-- Distinct coordinates give distinct Lie vectors. -/
theorem frame_injective : Function.Injective (frame W s b e) := by
  intro y y' h
  have h' := congrArg (fun v => toBase _ (AGp.Lie.dualPt v)) h
  simp only [toBase_dualPt_frame] at h'
  obtain ⟨hx, hz⟩ := FormalExtension.split_inj s h'
  funext i
  obtain ⟨i, rfl⟩ := e.surjective i
  cases i with
  | inl j =>
    have := congrArg (fun x => (x (b.coord j)).snd) hx
    simpa only [jet_constr_coord] using this
  | inr l =>
    have := congrArg (fun z => (z l).snd) hz
    simpa using this

/-- Every rational Lie vector has coordinates, by the chart at the origin. -/
theorem frame_surjective : Function.Surjective (frame W s b e) := by
  intro v
  have hP : W.E.total.map (TrivSqZeroExt.fstHom k k k).toRingHom (base_map _)
      (toBase _ v.dualPt) = 0 := by
    apply AGp.pt.ext
    have h := congrArg AGp.pt.val (AGp.redDual_dualPt v)
    rw [AGp.val_redDual, ← zero_val_rat] at h
    rw [AGp.val_map, toBase_val]
    exact h
  obtain ⟨x, z, hx, hz, hP'⟩ := exists_split s (toBase _ v.dualPt) hP
  refine ⟨fun i => Sum.elim (fun j => (x (b.coord j)).snd) (fun l => (z l).snd) (e.symm i), ?_⟩
  apply AGp.dualPt_injective
  apply toBase_injective
  rw [toBase_dualPt_frame, hP']
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← eq_jet b x hx]
  congr 1
  funext l
  exact TrivSqZeroExt.ext (hz l).symm rfl

end TapeLieFrame

open TapeLieFrame

/-- The Lie frame given by the selected generators and the kernel coordinates. -/
theorem tapeLieFrameGoal : TapeLieFrameGoal := by
  intro k σ _ G O n r W s u b e
  let Ψ := LinearEquiv.ofBijective (frame W s b e)
    ⟨frame_injective W s b e, frame_surjective W s b e⟩
  let D : Module.Basis (Fin r) k W.E.total.ratLie := Module.Basis.ofEquivFun Ψ.symm
  have hv (v : W.E.total.ratLie) : frame W s b e (D.equivFun v) = v := by
    rw [Module.Basis.equivFun_ofEquivFun]
    exact Ψ.apply_symm_apply v
  refine ⟨?_, D, ⟨fun i => Sum.map b.index id (e.symm i), ?_⟩, fun i => rfl, ?_, ?_⟩
  · have h1 : Module.finrank k W.E.total.ratLie = r := by
      rw [← Ψ.finrank_eq, Module.finrank_fin_fun]
    have h2 := W.E.seq.dim
    rw [W.coords.dim, Fintype.card_fin] at h2
    exact h1.symm.trans h2
  · exact (Sum.map_injective.mpr ⟨b.injective, Function.injective_id⟩).comp e.symm.injective
  · intro P i
    obtain ⟨i, rfl⟩ := e.surjective i
    simp only [Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
    cases i with
    | inl j =>
      rw [Sum.map_inl, RegularForms.entries, Sum.elim_inl]
      simp only [Parameters.slope, ← b.selected, Module.Basis.repr_self]
      rw [Finset.sum_eq_single j (fun j' _ hj => by
          rw [Finsupp.single_eq_of_ne hj, zero_smul])
        (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, one_smul]
    | inr l => rfl
  · intro v
    refine ⟨jet (b.basis.constr k fun j => D.equivFun v (e (.inl j))),
      fun a => jet_constr_apply b _ a, ?_⟩
    have h := congrArg AGp.pt.val (toBase_dualPt_frame W s b e (D.equivFun v))
    rw [toBase_val, hv] at h
    exact h

end

end SectionConjecture.LogBound.TorusExpansion
