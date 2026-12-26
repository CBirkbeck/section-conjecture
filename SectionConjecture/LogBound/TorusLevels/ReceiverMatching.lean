import SectionConjecture.LogBound.TorusLevels.IssuedCells
import SectionConjecture.LogBound.LocalSplitting.Fibres

set_option autoImplicit false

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
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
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
local instance receiverMatchingSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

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

/-- Full common and arc lists of the same marked sections, each ordered
on the actual positions before repetition. -/
structure ReceiverLists (m : ℕ) where
  La : Type
  Lb : Type
  Sec : Type
  windows : ℕ
  ea : La → Sec
  eb : Lb → Sec
  ha : Function.Bijective ea
  hb : Function.Bijective eb
  oa : Fin m ≃ La × Fin windows
  ob : Fin m ≃ Lb × Fin windows

/-- The common-to-arc direction keeps the window fixed. -/
def ReceiverLists.forward {m : ℕ} (D₀ : ReceiverLists m) : Equiv.Perm (Fin m) :=
  D₀.oa.trans ((LocalSplitting.windowMatch D₀.windows D₀.ha D₀.hb).trans D₀.ob.symm)

/-- Only live successes need geometric data. The same lists are used
for both directions and every strike, before choosing receiver units. -/
structure SuccessLists (a : g.WindowPrograms P d Y) (pool : Fountain p)
    (cloud : Cloud w.w P d (g.params i P) Y N) where
  Live : ∀ j n, a.start j ≤ n → ∀ (_ : Request (2 * f.π.a) d) (_ : a.alts j) z,
    Success cloud (a.rows.series pool) j (n := n) z → Prop
  lists : ∀ j n hn ν y z hz, Live j n hn ν y z hz → ReceiverLists (a.len n j ν y)

variable {a}

/-- The permutation is specified on every success, including unused ones. -/
def SuccessLists.Realizes (R : a.SuccessLists pool cloud) (φ : a.Matching pool cloud) : Prop :=
  ∀ j n hn ν y z hz,
    (∀ h : R.Live j n hn ν y z hz,
      let t := R.lists j n hn ν y z hz h
      φ j n hn ν y z hz = t.forward ∧
      ∀ i, t.ob (φ j n hn ν y z hz i) =
        (LocalSplitting.listMatch t.ha t.hb (t.oa i).1, (t.oa i).2)) ∧
    (¬ R.Live j n hn ν y z hz → φ j n hn ν y z hz = Equiv.refl _)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
theorem matching_of_lists (R : a.SuccessLists pool cloud) :
    ∃ φ : a.Matching pool cloud, R.Realizes φ := by
  classical
  refine ⟨fun j n hn ν y z hz =>
    if h : R.Live j n hn ν y z hz then (R.lists j n hn ν y z hz h).forward else Equiv.refl _,
    fun j n hn ν y z hz => ⟨fun h => ⟨dite_eq_left h, fun i => ?_⟩, fun h => dite_eq_right h⟩⟩
  simp only [dite_eq_left h, ReceiverLists.forward, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

omit [HasFullValueGroup] in
/-- Matching the receiver by a permutation transported along an equality of lengths reads
the negative entry at the transported inverse. -/
private theorem matchReceiver_cast {m n : ℕ} (hmn : m = n) (b₀ : Signed.Block n)
    (ε : Equiv.Perm (Fin m)) (i : Fin m) :
    (b₀.matchReceiver (hmn ▸ ε : Equiv.Perm (Fin n))).receiver.minus (Fin.cast hmn i) =
      b₀.receiver.minus (Fin.cast hmn (ε.symm i)) := by
  subst hmn
  rfl

variable
  {s₀ : a.rows.Strikes j η} {hr : a.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (a.rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}
  {hf : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : a.rows.start j ≤ n,
    ∀ z, Success cloud (a.rows.series pool) j (n := n) z → s₀.Fits hr c₀ n hn}

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- At an arc position, read the negative entry of the common position
with the same section and window. Both directions use this one order. -/
theorem alignedTrial_of_lists (R : a.SuccessLists pool cloud)
    {φ : a.Matching pool cloud} (hφ : R.Realizes φ)
    (e : (s₀.menu hr hsel hok hsq hf).Cell) (ν : Request (2 * f.π.a) d)
    {L₀ : Request (2 * f.π.a) d → a.alts j → ℕ}
    {l₁ : ℕ} (hl : l₁ ∈ e.S) (hfix : a.len (sel (u.index l₁)) j = L₀) :
    let hn : a.start j ≤ sel (u.index l₁) := (e.live hl).2.choose
    let z := sample (augmented cloud (a.rows.series pool)).batch.stage.setup sel u l₁ j₀
    let hz := success ((s₀.menu hr hsel hok hsq hf).ok l₁ (e.live hl))
    let y := s₀.alt ν .H
    ∀ h : R.Live j _ hn ν y z hz,
      let t := R.lists j _ hn ν y z hz h
      let hlen := congrFun (congrFun hfix ν) y
      physicalOrder φ e (L₀ := L₀) ν .H l₁ =
        (hlen ▸ t.forward : Equiv.Perm (Fin (L₀ ν y))) ∧
      ∀ dir (q : (s₀.mesh ν .H).mesh.Q),
        let raw := physical e ν .H hl hfix dir q
        let out := alignedTrial φ e ν .H L₀ dir q l₁
        out.receiver.plus = raw.receiver.plus ∧ out.source = raw.source ∧
        out.internal = raw.internal ∧
        ∀ i, out.receiver.minus (Fin.cast hlen i) =
          raw.receiver.minus (Fin.cast hlen (t.oa.symm
            ((LocalSplitting.listMatch t.ha t.hb).symm (t.ob i).1, (t.ob i).2))) := by
  intro hn z hz y h t hlen
  have hord : physicalOrder φ e (L₀ := L₀) ν .H l₁ =
      (hlen ▸ t.forward : Equiv.Perm (Fin (L₀ ν y))) := by
    rw [physicalOrder, dite_eq_left (⟨hl, hfix, rfl⟩ :
      l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀ ∧ LogBound.Test.H = .H)]
    exact congrArg (fun ε : Equiv.Perm (Fin (a.len (sel (u.index l₁)) j ν y)) =>
      (hlen ▸ ε : Equiv.Perm (Fin (L₀ ν y)))) ((hφ j _ hn ν y z hz).1 h).1
  refine ⟨hord, fun dir q => ?_⟩
  have hout : alignedTrial φ e ν .H L₀ dir q l₁ =
      (physical e ν .H hl hfix dir q).matchReceiver (hlen ▸ t.forward) := by
    rw [alignedTrial, hord, trial,
      dite_eq_left (⟨hl, hfix⟩ : l₁ ∈ e.S ∧ a.len (sel (u.index l₁)) j = L₀)]
  intro raw out
  rw [show out = raw.matchReceiver (hlen ▸ t.forward) from hout]
  exact ⟨rfl, rfl, rfl, fun i => matchReceiver_cast hlen raw t.forward i⟩

end WindowPrograms
end PricePlan

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance receiverMatchingDigit : Digit := ⟨2, Nat.prime_two⟩
local instance receiverMatchingArena : Arena.Facts := Arena.Facts.holds
variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)} {z₀ : Regime}

namespace GateSequence

variable (b : GateSequence r E B t d Y H w z₀)

variable (L hv place pair he) in
/-- The orders on successful samples of the actual cloud at each packet. -/
abbrev ReceiverLists :=
  ∀ n i (hi : (b.lists n).plan.threshold ≤ i) (ha : Accurate r D (b.lists n).plan.watch i)
    (P : Packet r E D B (O n).W t i (w n).w.q) (C : ∀ a : P.Label, Centre P a H),
    let _ := place.valuation
    let l := (b.lists n).plan.list ((b.lists n).catalogue L hv place pair he (b.entries n))
    (b.entries n i hi ha P C).programs.SuccessLists place.phases
      (baseLevel (l.base i P C).level C l.order pair).cloud

/-- Install one physical matching before any retained menu is chosen. -/
theorem physicalMatching_of_lists (R : b.ReceiverLists L hv place pair he) :
    ∃ φ : b.PhysicalMatching L hv place pair he,
      ∀ n i hi ha P C,
        let _ := place.valuation
        (R n i hi ha P C).Realizes (φ n i hi ha P C) := by
  exact ⟨fun n i hi ha P C =>
      letI := place.valuation
      (PricePlan.WindowPrograms.matching_of_lists (R n i hi ha P C)).choose,
    fun n i hi ha P C =>
      letI := place.valuation
      (PricePlan.WindowPrograms.matching_of_lists (R n i hi ha P C)).choose_spec⟩

end GateSequence
end
end SectionConjecture.LogBound.TorusLevels
