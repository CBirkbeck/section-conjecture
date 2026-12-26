import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Module Polynomial Matrix

section Fibre

variable {K A : Type} [Field K] [CommRing A] [Algebra K[X] A] {m : ℕ}

/-- Multiplication matrices in the basis `a`, specialised at `t`. -/
private def fibreMatrix (a : Basis (Fin m) K[X] A) (t : K) : A →+* Matrix (Fin m) (Fin m) K :=
  (evalRingHom t).mapMatrix.comp (Algebra.leftMulMatrix a).toRingHom

/-- Coordinates in the basis `a`, specialised at `t`. -/
private def fibreVec (a : Basis (Fin m) K[X] A) (t : K) (v : A) : Fin m → K :=
  fun i => (a.repr v i).eval t

/-- Unfolding `fibreMatrix` to the form used in `ordinate_overlap`. -/
private lemma fibreMatrix_apply (a : Basis (Fin m) K[X] A) (t : K) (v : A) :
    fibreMatrix a t v = (LinearMap.toMatrix a a (Algebra.lmul K[X] A v)).map (evalRingHom t) :=
  rfl

/-- Polynomials in `X` act on the fibre at `t` through their value at `t`. -/
private lemma fibreMatrix_algebraMap (a : Basis (Fin m) K[X] A) (t : K) (p : K[X]) :
    fibreMatrix a t (algebraMap K[X] A p) = algebraMap K _ (p.eval t) := by
  ext i j
  rw [fibreMatrix, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AlgHom.commutes, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
    Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

/-- The specialised matrix of `v` sends the coordinates of `w` to those of `v * w`. -/
private lemma fibreMatrix_mulVec (a : Basis (Fin m) K[X] A) (t : K) (v w : A) :
    fibreMatrix a t v *ᵥ fibreVec a t w = fibreVec a t (v * w) := by
  ext i
  rw [fibreVec, ← Algebra.leftMulMatrix_mulVec_repr, ← coe_evalRingHom, RingHom.map_mulVec]
  rfl

/-- The specialised coordinates of a basis vector form a standard basis vector. -/
private lemma fibreVec_basis (a : Basis (Fin m) K[X] A) (t : K) (i : Fin m) :
    fibreVec a t (a i) = Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [fibreVec, h]

/-- The specialised multiplication matrices extend to the localization away from `X`. -/
private lemma exists_fibreRep {W : Type} [CommRing W] [Algebra A W]
    [IsLocalization.Away (algebraMap K[X] A X) W] (a : Basis (Fin m) K[X] A) {t : K}
    (ht : t ≠ 0) :
    ∃ R : W →+* Matrix (Fin m) (Fin m) K, ∀ v, R (algebraMap A W v) = fibreMatrix a t v := by
  let I : Ideal A := Ideal.span {algebraMap K[X] A (X - C t)}
  have hI : ∀ v ∈ I, fibreMatrix a t v = 0 := by
    intro v hv
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    rw [map_mul, fibreMatrix_algebraMap, eval_sub, eval_X, eval_C, sub_self, map_zero, mul_zero]
  have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap K[X] A X)) := by
    have h : Ideal.Quotient.mk I (algebraMap K[X] A X) =
        Ideal.Quotient.mk I (algebraMap K[X] A (C t)) := by
      rw [Ideal.Quotient.eq, ← map_sub]
      exact Ideal.mem_span_singleton_self _
    rw [h]
    exact ((isUnit_C.mpr (IsUnit.mk0 t ht)).map _).map _
  refine ⟨(Ideal.Quotient.lift I (fibreMatrix a t) hI).comp
    (IsLocalization.Away.lift (algebraMap K[X] A X) hunit), fun v => ?_⟩
  rw [RingHom.comp_apply, IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]

end Fibre

/-- A representation that is evaluation at `t` on one coordinate ring is evaluation at `t⁻¹`
on the other one. -/
private lemma eval_transfer {K W M : Type} [Field K] [CommRing W] [Ring M] [Algebra K M]
    (R : W →+* M) (φ ψ : K[X] →+* W) (hC : ∀ c, φ (C c) = ψ (C c)) (hX : φ X * ψ X = 1)
    {t : K} (ht : t ≠ 0) (hφ : ∀ p, R (φ p) = algebraMap K M (p.eval t)) (p : K[X]) :
    R (ψ p) = algebraMap K M (p.eval t⁻¹) := by
  have hψX : R (ψ X) = algebraMap K M t⁻¹ := by
    have h := congrArg R hX
    rw [map_mul, map_one, hφ, eval_X] at h
    calc R (ψ X) = algebraMap K M (t⁻¹ * t) * R (ψ X) := by
          rw [inv_mul_cancel₀ ht, map_one, one_mul]
      _ = algebraMap K M t⁻¹ := by rw [map_mul, mul_assoc, h, mul_one]
  have h : R.comp ψ = (algebraMap K M).comp (evalRingHom t⁻¹) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [← hC, hφ]
    · simp [hψX]
  exact RingHom.congr_fun h p

/-- Two specialised representations of `W` are related by the matrix whose columns are the
images of the basis `b`. -/
private lemma fibre_comparison {K B W : Type} [Field K] [CommRing B] [CommRing W] [Algebra K[X] B]
    [Algebra B W] [IsLocalization.Away (algebraMap K[X] B X) W] {m n : ℕ}
    (b : Basis (Fin n) K[X] B) {s : K} (hs : s ≠ 0)
    (R : W →+* Matrix (Fin m) (Fin m) K) (e : Fin m → K)
    (hR : ∀ p : K[X], R (algebraMap B W (algebraMap K[X] B p)) = algebraMap K _ (p.eval s))
    (S : W →+* Matrix (Fin n) (Fin n) K) (hS : ∀ v, S (algebraMap B W v) = fibreMatrix b s v)
    (w : W) :
    R w *ᵥ e =
      (Matrix.of fun i j => (R (algebraMap B W (b j)) *ᵥ e) i) *ᵥ (S w *ᵥ fibreVec b s 1) := by
  set G : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => (R (algebraMap B W (b j)) *ᵥ e) i
  have key : ∀ v : B, R (algebraMap B W v) *ᵥ e = G *ᵥ fibreVec b s v := by
    intro v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, Algebra.smul_def, map_mul, hR, Matrix.sum_mulVec]
    ext i
    simp only [← Algebra.smul_def, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨N, v, hv⟩ := IsLocalization.Away.surj (algebraMap K[X] B X) w
  have hRw : R (algebraMap B W v) = s ^ N • R w := by
    rw [← hv, map_mul, map_pow, hR, eval_X, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def]
  have hSw : fibreMatrix b s v = s ^ N • S w := by
    rw [← hS, ← hv, map_mul, map_pow, hS, fibreMatrix_algebraMap, eval_X, ← map_pow,
      ← Algebra.commutes, ← Algebra.smul_def]
  refine (smul_right_inj (pow_ne_zero N hs)).mp ?_
  rw [← Matrix.smul_mulVec, ← hRw, key, ← Matrix.mulVec_smul, ← Matrix.smul_mulVec, ← hSw,
    fibreMatrix_mulVec, mul_one]

/-- For a fixed nonzero `t`, the two specialised multiplication matrices are conjugate by a
change of basis with an explicit two-sided inverse. -/
private lemma exists_fibre_conj {K A B W : Type} [Field K] [CommRing A] [CommRing B] [CommRing W]
    [Algebra K[X] A] [Algebra K[X] B] [Algebra A W] [Algebra B W]
    [IsLocalization.Away (algebraMap K[X] A X) W]
    [IsLocalization.Away (algebraMap K[X] B X) W]
    (hc : ∀ t : K, algebraMap A W (algebraMap K[X] A (C t)) =
      algebraMap B W (algebraMap K[X] B (C t)))
    (hu : algebraMap A W (algebraMap K[X] A X) * algebraMap B W (algebraMap K[X] B X) = 1)
    (y : A) (z : B)
    (hy : algebraMap A W y = algebraMap A W (algebraMap K[X] A X) * algebraMap B W z)
    {m n : ℕ} (a : Basis (Fin m) K[X] A) (b : Basis (Fin n) K[X] B) {t : K} (ht : t ≠ 0) :
    ∃ (G : Matrix (Fin m) (Fin n) K) (G' : Matrix (Fin n) (Fin m) K),
      G * G' = 1 ∧ G' * G = 1 ∧ fibreMatrix a t y * G = G * (t • fibreMatrix b t⁻¹ z) := by
  obtain ⟨Ra, hRa⟩ := exists_fibreRep (W := W) a ht
  obtain ⟨Rb, hRb⟩ := exists_fibreRep (W := W) b (inv_ne_zero ht)
  let φ : K[X] →+* W := (algebraMap A W).comp (algebraMap K[X] A)
  let ψ : K[X] →+* W := (algebraMap B W).comp (algebraMap K[X] B)
  have hRaφ : ∀ p, Ra (φ p) = algebraMap K _ (p.eval t) := fun p => by
    simp [φ, hRa, fibreMatrix_algebraMap]
  have hRbψ : ∀ p, Rb (ψ p) = algebraMap K _ (p.eval t⁻¹) := fun p => by
    simp [ψ, hRb, fibreMatrix_algebraMap]
  have hRaψ : ∀ p, Ra (algebraMap B W (algebraMap K[X] B p)) = algebraMap K _ (p.eval t⁻¹) :=
    eval_transfer Ra φ ψ hc hu ht hRaφ
  have hRbφ : ∀ p, Rb (algebraMap A W (algebraMap K[X] A p)) = algebraMap K _ (p.eval t) := by
    intro p
    have h := eval_transfer Rb ψ φ (fun c => (hc c).symm) (by rw [mul_comm]; exact hu)
      (inv_ne_zero ht) hRbψ p
    rwa [inv_inv] at h
  let ea := fibreVec a t 1
  let eb := fibreVec b t⁻¹ 1
  let G : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => (Ra (algebraMap B W (b j)) *ᵥ ea) i
  let G' : Matrix (Fin n) (Fin m) K := Matrix.of fun i j => (Rb (algebraMap A W (a j)) *ᵥ eb) i
  have h1 : ∀ w, Ra w *ᵥ ea = G *ᵥ (Rb w *ᵥ eb) :=
    fibre_comparison b (inv_ne_zero ht) Ra ea hRaψ Rb hRb
  have h2 : ∀ w, Rb w *ᵥ eb = G' *ᵥ (Ra w *ᵥ ea) := fibre_comparison a ht Rb eb hRbφ Ra hRa
  have hsa : ∀ i, Ra (algebraMap A W (a i)) *ᵥ ea = Pi.single i 1 := fun i => by
    rw [hRa, fibreMatrix_mulVec, mul_one, fibreVec_basis]
  have hsb : ∀ j, Rb (algebraMap B W (b j)) *ᵥ eb = Pi.single j 1 := fun j => by
    rw [hRb, fibreMatrix_mulVec, mul_one, fibreVec_basis]
  have hint : ∀ w, Ra w * G = G * Rb w := by
    intro w
    refine Matrix.ext_of_mulVec_single fun j => ?_
    calc (Ra w * G) *ᵥ Pi.single j 1
        = Ra w *ᵥ (G *ᵥ (Rb (algebraMap B W (b j)) *ᵥ eb)) := by rw [hsb, Matrix.mulVec_mulVec]
      _ = Ra (w * algebraMap B W (b j)) *ᵥ ea := by rw [← h1, Matrix.mulVec_mulVec, map_mul]
      _ = G *ᵥ (Rb (w * algebraMap B W (b j)) *ᵥ eb) := h1 _
      _ = (G * Rb w) *ᵥ Pi.single j 1 := by simp only [map_mul, ← Matrix.mulVec_mulVec, hsb]
  refine ⟨G, G', ?_, ?_, ?_⟩
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, ← hsa i, ← h2, ← h1, Matrix.one_mulVec]
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, ← hsb j, ← h1, ← h2, Matrix.one_mulVec]
  · have hx : Rb (algebraMap A W (algebraMap K[X] A X)) = algebraMap K _ t := by
      rw [hRbφ, eval_X]
    have h := hint (algebraMap A W y)
    rwa [hRa, hy, map_mul, hx, hRb, ← Algebra.smul_def] at h

/-- Two localizations of finite free algebras with matching coordinates.
No condition on ramification or reducedness of the specialized algebras. -/
theorem ordinate_overlap {K A B W : Type} [Field K] [CommRing A] [CommRing B] [CommRing W]
    [Algebra K[X] A] [Algebra K[X] B] [Algebra A W] [Algebra B W]
    [IsLocalization.Away (algebraMap K[X] A X) W]
    [IsLocalization.Away (algebraMap K[X] B X) W]
    (hc : ∀ t : K, algebraMap A W (algebraMap K[X] A (C t)) =
      algebraMap B W (algebraMap K[X] B (C t)))
    (hu : algebraMap A W (algebraMap K[X] A X) * algebraMap B W (algebraMap K[X] B X) = 1)
    (y : A) (z : B)
    (hy : algebraMap A W y = algebraMap A W (algebraMap K[X] A X) * algebraMap B W z)
    {m n : ℕ} (a : Basis (Fin m) K[X] A) (b : Basis (Fin n) K[X] B) :
    ∃ e : Fin n ≃ Fin m, ∀ t : K, t ≠ 0 → ∃ g : (Matrix (Fin m) (Fin m) K)ˣ,
      (LinearMap.toMatrix a a (Algebra.lmul K[X] A y)).map (evalRingHom t) =
        g.val * (t • (LinearMap.toMatrix (b.reindex e) (b.reindex e)
          (Algebra.lmul K[X] B z)).map (evalRingHom t⁻¹)) * (g⁻¹).val := by
  obtain ⟨G, G', h1, h2, -⟩ := exists_fibre_conj hc hu y z hy a b one_ne_zero
  have hmn := Matrix.square_of_invertible G G' h1 h2
  simp only [Fintype.card_fin] at hmn
  subst hmn
  refine ⟨Equiv.refl _, fun t ht => ?_⟩
  obtain ⟨G, G', h1, h2, h3⟩ := exists_fibre_conj hc hu y z hy a b ht
  refine ⟨⟨G, G', h1, h2⟩, ?_⟩
  rw [Basis.reindex_refl, ← fibreMatrix_apply, ← fibreMatrix_apply]
  change fibreMatrix a t y = G * (t • fibreMatrix b t⁻¹ z) * G'
  rw [← h3, Matrix.mul_assoc, h1, Matrix.mul_one]

end SectionConjecture.LogBound.PlaneAnchor
