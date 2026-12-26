import SectionConjecture.LogBound.TorusLevels.IssuedCells
import SectionConjecture.LogBound.MarkedCatalogue.SelectedUpper

/-!
# Rows for the aligned physical trials

Proof-PrescribedRows §§8–9 and Proof-BranchPrograms §5. Turn the raw
physical observations into `ValuedWindow.Rows` for the matched trials,
in both orders of every strike. Away from H the receiver matching is
the identity. At H only the negative receiver is permuted: combine the
matches and bounds over the finitely many common labels, then read them
at the preimage of each arc label. The upper comparison comes from the
roots at the issued copies, which contain every physical label.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Signed

open Filter Hubs UnitGrid

variable {p h d j n : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d}

/-- Let each label `i` be matched with the actual value at its image
under a permutation `σ l` that may vary with the sample. Then the actual
value at each label is matched with the supremum at its preimage. -/
theorem Matched.preimage {best actual : ℕ → Fin n → ℝ} {σ : ℕ → Equiv.Perm (Fin n)}
    (hm : ∀ i, Matched L j u ν (fun l => best l i) (fun l => actual l (σ l i))) (i : Fin n) :
    Matched L j u ν (fun l => best l ((σ l).symm i)) (fun l => actual l i) := by
  filter_upwards [eventually_all.mpr hm] with l hl hj
  obtain ⟨a, h₁, h₂⟩ := hl ((σ l).symm i) hj
  exact ⟨a, h₁, by rwa [Equiv.apply_symm_apply] at h₂⟩

end SectionConjecture.LogBound.Signed

namespace SectionConjecture.LogBound.ValuedWindow

open Filter

/-- Bounds at each of finitely many labels bound the values at a label
that may vary with the sample. -/
theorem Limited.moving {n : ℕ} {U : Ultrafilter ℕ} {f : ℕ → Fin n → ℝ}
    (hf : ∀ i, Limited U (fun l => f l i)) (σ : ℕ → Fin n) :
    Limited U (fun l => f l (σ l)) := by
  choose c hc using hf
  refine ⟨∑ i, |c i|, ?_⟩
  filter_upwards [eventually_all.mpr hc] with l hl
  exact (hl (σ l)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ (σ l))))

end SectionConjecture.LogBound.ValuedWindow

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
local instance alignedRowsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists

open SignedSamples

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

namespace WindowPrograms

attribute [local instance] finite

variable {g P} (a : g.WindowPrograms P d Y)

open Volume

variable {j N : ℕ} {η : ℝ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (g.params i P) Y N}

open Flags RecoveredTables Prescribed.Strikes

variable (φ : a.Matching pool cloud)

variable {a}
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}
  (e : (s₀.menu hr hsel hok hsq hf).Cell)

variable {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
  (hp : ∀ ν y, 0 < L₀ ν y) (hL : ∀ᶠ l in u.cloud, a.len (sel (u.index l)) j = L₀)
  (ν : Request (2 * f.π.a) d) (k₀ : LogBound.Test)

open Schanuel Schanuel.Presentation Schanuel.Pairing
local instance alignedRowsSound : Presentation.Sound := Presentation.Sound.holds
local instance alignedRowsLaws : ValuedLatticeLaws :=
  PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {G₀ : Hubs.Lists p (2 * f.π.a) d u.cloud (u.ok j)}
  {w₀ : ∀ i ν, UnitGrid.Torus p (G₀.dim i ν)}
  {A₁ A₂ : Type} {f₁ f₂ : Term A₁} {x₁ x₂ : Term A₂} {p₁ p₂ : ℝ}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Away from H the receiver matching is the identity, so the matched
trial is the raw trial. -/
theorem alignedTrial_eq_trial (hk : k₀ ≠ .H) (dir : Bool) (x : (s₀.mesh ν k₀).mesh.Q) :
    alignedTrial φ e ν k₀ L₀ dir x = trial e ν k₀ L₀ dir x := by
  funext l
  have h : physicalOrder φ e (L₀ := L₀) ν k₀ l = Equiv.refl _ :=
    dite_eq_right fun h => hk h.2.2
  rw [alignedTrial, h]
  rfl

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- At an ordinary test, pass both raw list matches to the physical comparison
for every strike in the chosen direction. -/
theorem aligned_rows_common (hk : k₀ ≠ .H) (dir : Bool)
    (recv : Fin (L₀ ν (s₀.alt ν k₀)) → ValuedWindow.Reading f₁ f₂ p₁)
    (src : Fin (L₀ ν (s₀.alt ν k₀)) → WindowPrice.Reading x₁ x₂ p₂)
    (actual : (s₀.mesh ν k₀).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν k₀)))
    (receiver : ∀ q : (s₀.mesh ν k₀).mesh.Q, ValuedWindow.Samples u.cloud recv
      (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q) (actual q))
    (source : ∀ q : (s₀.mesh ν k₀).mesh.Q, WindowPrice.Samples u.cloud src
      (((matchedCell e (a.padded φ)).pair ν k₀).Rc * q)
      (fun l => (trial e ν k₀ L₀ dir q l).source))
    (ordinary : ∀ q i, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν k₀ L₀ dir q l).receiver.plus i) (fun l => (actual q l).plus i))
    (negative : ∀ q i, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν k₀ L₀ dir q l).receiver.minus i) (fun l => (actual q l).minus i))
    (finite : ∀ q i, ValuedWindow.Limited u.cloud
      (fun l => (trial e ν k₀ L₀ dir q l).receiver.minus i))
    (infinite : ∀ q i, ValuedWindow.Limited u.cloud
      (fun l => (trial e ν k₀ L₀ dir q l).source.minus i)) :
    ∀ q : (s₀.mesh ν k₀).mesh.Q, Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν k₀
      (alignedTrial φ e ν k₀ L₀ dir q) recv src
      (((matchedCell e (a.padded φ)).pair ν k₀).Rp * q)
      (((matchedCell e (a.padded φ)).pair ν k₀).Rc * q)) := by
  intro q
  rw [alignedTrial_eq_trial φ e ν k₀ hk dir q]
  exact ⟨{
    actual := actual q
    receiver := receiver q
    source := source q
    ordinary := fun _ => ordinary q
    upper := fun h => absurd h hk
    negative := negative q
    finite := finite q
    infinite := infinite q }⟩

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- At H, read raw internal entries at common labels and actual entries at
the corresponding arc labels. Obtain the upper comparison from the chosen
roots at the issued copies of the physical windows. -/
theorem aligned_rows_H [CompleteSpace SpreadDescent] {δ C : ℝ} (dir : Bool)
    (recv : Fin (L₀ ν (s₀.alt ν .H)) → ValuedWindow.Reading f₁ f₂ p₁)
    (src : Fin (L₀ ν (s₀.alt ν .H)) → WindowPrice.Reading x₁ x₂ p₂)
    (actual : (s₀.mesh ν .H).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν .H)))
    (hlarge : g.env.Ready r.window.toBand (r.round.k i) δ)
    (roots : ∀ᶠ l in u.cloud, ∀ hl : l ∈ e.S, ∀ q : (s₀.mesh ν .H).mesh.Q,
      Prescribed.Strikes.Evaluated e ν dir hl q
        ((copies e hp hL ν .H).terms (actual q l)) (w₀ l ν) g.env.pivots C)
    (receiver : ∀ q : (s₀.mesh ν .H).mesh.Q, ValuedWindow.Samples u.cloud recv
      (((matchedCell e (a.padded φ)).pair ν .H).Rp * q) (actual q))
    (source : ∀ q : (s₀.mesh ν .H).mesh.Q, WindowPrice.Samples u.cloud src
      (((matchedCell e (a.padded φ)).pair ν .H).Rc * q)
      (fun l => (trial e ν .H L₀ dir q l).source))
    (negative : ∀ q i, Signed.Matched G₀ j₀ w₀ ν
      (fun l => (trial e ν .H L₀ dir q l).receiver.minus i)
      (fun l => (actual q l).minus (physicalOrder φ e (L₀ := L₀) ν .H l i)))
    (finite : ∀ q i, ValuedWindow.Limited u.cloud
      (fun l => (trial e ν .H L₀ dir q l).receiver.minus i))
    (infinite : ∀ q i, ValuedWindow.Limited u.cloud
      (fun l => (trial e ν .H L₀ dir q l).source.minus i)) :
    ∀ q : (s₀.mesh ν .H).mesh.Q, Nonempty (ValuedWindow.Rows G₀ j₀ w₀ ν .H
      (alignedTrial φ e ν .H L₀ dir q) recv src
      (((matchedCell e (a.padded φ)).pair ν .H).Rp * q)
      (((matchedCell e (a.padded φ)).pair ν .H).Rc * q)) := by
  intro q
  -- The upper comparison at the issued copies of the original cell.
  have hup := Prescribed.Strikes.upper e ν dir (fun l => w₀ l ν)
    (fun t l => (copies e hp hL ν .H).terms (actual t l)) hlarge
    (a.rows.arc pool g.env a.arc j) roots
  refine ⟨{
    actual := actual q
    receiver := receiver q
    source := source q
    ordinary := fun h => (h rfl).elim
    upper := fun _ => ?_
    negative := fun i => Signed.Matched.preimage (negative q) i
    finite := fun i => ValuedWindow.Limited.moving (finite q)
      (fun l => (physicalOrder φ e (L₀ := L₀) ν .H l).symm i)
    infinite := infinite q }⟩
  filter_upwards [hup, trials e hp hL] with l hu ht hok i
  -- Every physical label occurs among the copies.
  obtain ⟨f, rfl⟩ := MarkedRows.index_surjective (copies e hp hL ν .H) i
  have hb : (if dir then (e.pair ν .H).forward.block q l else (e.pair ν .H).reverse.block q l) =
      (copies e hp hL ν .H).block (trial e ν .H L₀ dir q l) := by
    cases dir
    · exact (ht ν .H q).2
    · exact (ht ν .H q).1
  have h := hu hok q f
  rw [hb] at h
  exact h

end WindowPrograms
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
