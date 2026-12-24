import SectionConjecture.Curves.FrobeniusTwist
import TauCeti.FieldTheory.FunctionField.Frobenius

/-!
# Purely inseparable Kummer extensions are Frobenius twists

Let `K` be a function field in one variable over a perfect field `k` of characteristic `p`, let
`a ∈ K` be no `p`-th power, and let `K' = K(θ)` with `θ^{p^m} = a`, for example
`K' = K[X]/(X^{p^m} − a)`. Then `y ↦ y^{p^m}` maps `K'` onto `K`: `K'` is the Frobenius twist
`K^{1/p^m}` of `K`. So `K'` is a function field over `k` with the genus of `K` and, over an
algebraically closed `k`, with the `Pic⁰` of `K` (D3.3, `FrobeniusTwist.lean`).

This links D3.6 to D3.3 in step D3 of the proof of Proposition 3.1 (`prop:metrored`, #869): the
residue field `F_0(f̄^{1/p^N})` of the central valuation of a Kummer cover
(`MonogenicValuation.Data.kummer`) is "a Frobenius twist of the special fibre" (draft §3,
`metrodisks.tex` l.88–94 and l.112–121).

* `exists_algebraMap_eq_pow_of_adjoin_eq_top`: `y^{p^m} ∈ K` for every `y ∈ K'`, since
  `y ↦ y^{p^m}` is a ring homomorphism and `θ^{p^m} = a ∈ K`.
* `exists_pow_eq_algebraMap_of_finrank_eq`: every `x ∈ K` is a `p^m`-th power in `K'`. If
  `[K : K^p] = p` and `a ∉ K^p`, then `K = K^{p^m}(a)`
  (`eq_top_of_fieldRange_iterateFrobenius_le`), and `K^{p^m}(a) ⊆ K'^{p^m}`. For a function field
  over a perfect field, `[K : K^p] = p` is TauCeti's `IsFunctionField.finrank_fieldRange_frobenius`.
* `isFrobeniusTwist_of_pow_eq_algebraMap`, `isFunctionField_of_pow_eq_algebraMap`,
  `genus_eq_of_pow_eq_algebraMap` and `nonempty_pic0_addEquiv_of_pow_eq_algebraMap`: the
  consequences for function fields.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.10.2 (`[K : K^p] = p`).
-/

open Polynomial

namespace SectionConjecture.Curves

/-! ### Subfields containing `K^{p^n}` -/

section Subfield

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [ExpChar K p]

/-- **A subfield containing `K^p` and a non-`p`-th power is `K`**, if `[K : K^p] = p`: the degree
`[S : K^p]` divides the prime `p`, and it is not `1`, since `a ∈ S` is not in `K^p`. -/
theorem eq_top_of_fieldRange_frobenius_le
    (hK : Module.finrank (frobenius K p).fieldRange K = p) {a : K}
    (ha : a ∉ (frobenius K p).fieldRange) {S : Subfield K}
    (hS : (frobenius K p).fieldRange ≤ S) (haS : a ∈ S) : S = ⊤ := by
  have htower := Subfield.relfinrank_mul_finrank_top hS
  rw [hK] at htower
  rcases Nat.prime_mul_iff.mp (htower ▸ (Fact.out : p.Prime)) with ⟨-, h⟩ | ⟨-, h⟩
  · rw [← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff] at h
    exact top_le_iff.mp h
  · exact absurd (Subfield.relfinrank_eq_one_iff.mp h haS) ha

/-- **`K = K^{p^n}(a)` for `a` not a `p`-th power**, if `[K : K^p] = p`: a subfield `S` containing
`K^{p^n}` and `a` is `K`. By induction on `n`: for `n + 1`, the subfield of the `x` with
`x^{p^n} ∈ S` contains `K^p` and `a`, so it is `K` (`eq_top_of_fieldRange_frobenius_le`). Hence
`S` contains `K^{p^n}`, and the case `n` applies. -/
theorem eq_top_of_fieldRange_iterateFrobenius_le
    (hK : Module.finrank (frobenius K p).fieldRange K = p) {a : K}
    (ha : a ∉ (frobenius K p).fieldRange) (n : ℕ) {S : Subfield K}
    (hS : (iterateFrobenius K p n).fieldRange ≤ S) (haS : a ∈ S) : S = ⊤ := by
  induction n generalizing S with
  | zero =>
    refine top_le_iff.mp fun x _ ↦ hS ⟨x, ?_⟩
    rw [iterateFrobenius_def, pow_zero, pow_one]
  | succ n ih =>
    -- `{x | x^{p^n} ∈ S}` contains `K^p` and `a`
    have hS' : S.comap (iterateFrobenius K p n) = ⊤ := by
      refine eq_top_of_fieldRange_frobenius_le hK ha ?_ ?_
      · rintro _ ⟨y, rfl⟩
        rw [Subfield.mem_comap, frobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_succ']
        exact hS ⟨y, iterateFrobenius_def _ _ _⟩
      · rw [Subfield.mem_comap, iterateFrobenius_def]
        exact pow_mem haS _
    refine ih ?_ haS
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ S.comap (iterateFrobenius K p n) := hS' ▸ Subfield.mem_top x
    exact hx

end Subfield

/-! ### The Frobenius twist -/

section Twist

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ} [ExpChar K p]

/-- **`y^{p^m} ∈ K` for every `y ∈ K(θ)`, if `θ^{p^m} ∈ K`**: in characteristic exponent `p`,
`y ↦ y^{p^m}` is additive and multiplicative, and it maps `K` and `θ` into `K`. -/
theorem exists_algebraMap_eq_pow_of_adjoin_eq_top {θ : K'} {a : K} {m : ℕ}
    (hθ : θ ^ p ^ m = algebraMap K K' a) (htop : Algebra.adjoin K {θ} = ⊤) (y : K') :
    ∃ x : K, algebraMap K K' x = y ^ p ^ m := by
  have : ExpChar K' p := expChar_of_injective_algebraMap (algebraMap K K').injective p
  have hy : y ∈ Algebra.adjoin K {θ} := htop ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨a, hθ.symm⟩
  | algebraMap c => exact ⟨c ^ p ^ m, map_pow _ _ _⟩
  | add z w _ _ hz hw =>
    obtain ⟨x, hx⟩ := hz
    obtain ⟨x', hx'⟩ := hw
    exact ⟨x + x', by rw [map_add, hx, hx', add_pow_expChar_pow]⟩
  | mul z w _ _ hz hw =>
    obtain ⟨x, hx⟩ := hz
    obtain ⟨x', hx'⟩ := hw
    exact ⟨x * x', by rw [map_mul, hx, hx', mul_pow]⟩

/-- **Every `x ∈ K` is a `p^m`-th power in `K'`** if `[K : K^p] = p` and `K'` contains a
`p^m`-th root `θ` of some `a ∈ K` that is not a `p`-th power: the `x ∈ K` that are `p^m`-th
powers in `K'` form a subfield, which contains `K^{p^m}` and `a = θ^{p^m}`, so it is `K`
(`eq_top_of_fieldRange_iterateFrobenius_le`). -/
theorem exists_pow_eq_algebraMap_of_finrank_eq [Fact p.Prime]
    (hK : Module.finrank (frobenius K p).fieldRange K = p) {θ : K'} {a : K} {m : ℕ}
    (hθ : θ ^ p ^ m = algebraMap K K' a) (ha : a ∉ (frobenius K p).fieldRange) (x : K) :
    ∃ y : K', y ^ p ^ m = algebraMap K K' x := by
  have : ExpChar K' p := expChar_of_injective_algebraMap (algebraMap K K').injective p
  have hS := eq_top_of_fieldRange_iterateFrobenius_le hK ha m
    (S := (iterateFrobenius K' p m).fieldRange.comap (algebraMap K K')) ?_ ?_
  · have hx : x ∈ (iterateFrobenius K' p m).fieldRange.comap (algebraMap K K') := by
      rw [hS]
      exact Subfield.mem_top x
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (Subfield.mem_comap.mp hx)
    exact ⟨y, by rwa [iterateFrobenius_def] at hy⟩
  · rintro _ ⟨c, rfl⟩
    rw [Subfield.mem_comap, iterateFrobenius_def, map_pow]
    exact ⟨algebraMap K K' c, iterateFrobenius_def _ _ _⟩
  · rw [Subfield.mem_comap, ← hθ]
    exact ⟨θ, iterateFrobenius_def _ _ _⟩

end Twist

/-! ### Function fields -/

section FunctionField

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K']
  {p : ℕ} [Fact p.Prime]

/-- **A purely inseparable Kummer extension of a function field is a Frobenius twist.** Let `K`
be a function field over a perfect field `k` of characteristic `p`, and `K' = K(θ)` with
`θ^{p^m} = a ∈ K`, where `a` is not a `p`-th power. Then `y ↦ y^{p^m}` maps `K'` into `K` and onto
it: these are the hypotheses `h₁` and `h₂` of `genus_eq_of_isFrobeniusTwist`. The second uses
`[K : K^p] = p` (TauCeti's `IsFunctionField.finrank_fieldRange_frobenius`). -/
theorem isFrobeniusTwist_of_pow_eq_algebraMap [PerfectField k] [ExpChar k p]
    (hK : TauCeti.IsFunctionField k K) {θ : K'} {a : K} {m : ℕ}
    (hθ : θ ^ p ^ m = algebraMap K K' a) (htop : Algebra.adjoin K {θ} = ⊤)
    (ha : ∀ b : K, b ^ p ≠ a) :
    (∀ y : K', ∃ x : K, algebraMap K K' x = y ^ p ^ m) ∧
      ∀ x : K, ∃ y : K', y ^ p ^ m = algebraMap K K' x := by
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  refine ⟨exists_algebraMap_eq_pow_of_adjoin_eq_top hθ htop,
    exists_pow_eq_algebraMap_of_finrank_eq (hK.finrank_fieldRange_frobenius p) hθ ?_⟩
  rintro ⟨b, hb⟩
  exact ha b (by rwa [frobenius_def] at hb)

variable [Algebra k K'] [IsScalarTower k K K']

/-- **`K(θ)` is a function field if `K` is one and `θ^{p^m} ∈ K`**: `θ` is a root of the monic
`X^{p^m} − a`, so `K(θ)` is finite over `K`. -/
theorem isFunctionField_of_pow_eq_algebraMap (hK : TauCeti.IsFunctionField k K) {θ : K'} {a : K}
    {m : ℕ} (hθ : θ ^ p ^ m = algebraMap K K' a) (htop : Algebra.adjoin K {θ} = ⊤) :
    TauCeti.IsFunctionField k K' := by
  have hint : IsIntegral K θ := ⟨X ^ p ^ m - C a,
    monic_X_pow_sub_C a (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
    by rw [eval₂_sub, eval₂_X_pow, eval₂_C, hθ, sub_self]⟩
  have : FiniteDimensional K K' :=
    ⟨by rw [← Algebra.top_toSubmodule, ← htop]; exact hint.fg_adjoin_singleton⟩
  exact hK.finite_extension

/-- **A purely inseparable Kummer extension has the same genus.** Let `K` be a function field
over a perfect field `k` of characteristic `p`, and `K' = K(θ)` with `θ^{p^m} = a ∈ K`, where `a`
is not a `p`-th power. Then `g(K') = g(K)`: `K'` is a Frobenius twist of `K` (D3.3). -/
theorem genus_eq_of_pow_eq_algebraMap [PerfectField k] [ExpChar k p]
    (hK : TauCeti.IsFunctionField k K) {θ : K'} {a : K} {m : ℕ}
    (hθ : θ ^ p ^ m = algebraMap K K' a) (htop : Algebra.adjoin K {θ} = ⊤)
    (ha : ∀ b : K, b ^ p ≠ a) : TauCeti.genus k K' = TauCeti.genus k K :=
  have h := isFrobeniusTwist_of_pow_eq_algebraMap hK hθ htop ha
  genus_eq_of_isFrobeniusTwist m h.1 h.2

/-- **A purely inseparable Kummer extension has the same `Pic⁰`**, so the same `p`-rank. Let `K`
be a function field over an algebraically closed field `k` of characteristic `p`, and
`K' = K(θ)` with `θ^{p^m} = a ∈ K`, where `a` is not a `p`-th power. Then `Pic⁰(K') ≃+ Pic⁰(K)`:
`K'` is a Frobenius twist of `K` (D3.3). -/
theorem nonempty_pic0_addEquiv_of_pow_eq_algebraMap [IsAlgClosed k] [ExpChar k p]
    (hK : TauCeti.IsFunctionField k K) (hK' : TauCeti.IsFunctionField k K') {θ : K'} {a : K}
    {m : ℕ} (hθ : θ ^ p ^ m = algebraMap K K' a) (htop : Algebra.adjoin K {θ} = ⊤)
    (ha : ∀ b : K, b ^ p ≠ a) : Nonempty (WeilPairing.Pic0 hK' ≃+ WeilPairing.Pic0 hK) :=
  have h := isFrobeniusTwist_of_pow_eq_algebraMap hK hθ htop ha
  nonempty_pic0_addEquiv_of_isFrobeniusTwist hK hK' m h.1 h.2

end FunctionField

end SectionConjecture.Curves
