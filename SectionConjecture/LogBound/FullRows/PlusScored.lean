import SectionConjecture.LogBound.FullRows.ReceiverReading
import SectionConjecture.LogBound.MarkedCatalogue.GridScores

/-!
# Exact scores on the receiver's window

Proof-InternalSpecialization §8. Use the retained mesh and the
clipping floors of the same row as the receiver.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows.ReceiverReading

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot Filter Topology PriceRows
open scoped Classical Kronecker

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [NumberField K]
  [Fintype J] {I R : Type} {u v : Term (Atom I R)}
  {W : ValuedEnvironment ℕ} {P : ℕ} [NeZero P] {m : ℕ → ℕ} [∀ i, NeZero (m i)] {X : Reg ℕ}

variable [ValuedLatticeLaws] {pp : Fin P} (A : ReceiverReading W P m X pp u v J K)

/-- Choose the column scalars of the actual lead row at a retained
temperature. These are the two score hypotheses of `plusWindow`. -/
theorem plus_scored (q : ℝ) (l : ℕ) (box : DenseValueField) (E : LocalPriceExtension p)
    {b : ℕ} (hb : IsSquare (b + 1)) {a : ℝ} (ha : 0 < a)
    (ht : W.t l = a * tick b) (hr : (A.rows l).data.OnGrid p a)
    (hq : q ∈ scoreGrid p a) :
    ∃ w : Cols u v ⊕ Fills → ℂ_[p], (∀ c, w c ≠ 0) ∧
      (marked (A.code.bank l).W.gen.portLayout u v (A.rows l).point (A.rows l).perm
        (A.rows l).first (A.rows l).second ((A.leg l).symm ⁻¹' presentSet pp m X l)
        ((A.leg l).symm ⁻¹' futureSet pp m X l) true (A.code.bank l).sites (A.rows l).hY q
        (A.r false) (A.r true)).test.Scored (.frost box) (W.t l) 0 (E.ι ∘ w) := by
  rw [A.data_eq l] at hr
  refine ⟨_, fun c => PriceRows.padicRound_ne_zero p _,
    scored_frost_exact box E _ (W.t_pos l) fun c => ?_⟩
  rw [ht]
  exact PriceRows.score_div_tick_mem p hb ha.ne' (hr.score hq true c)

end
end SectionConjecture.LogBound.FullRows.ReceiverReading
