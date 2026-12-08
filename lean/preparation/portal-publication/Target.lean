import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Digraph.Orientation
import Mathlib.Data.Int.Interval

open scoped BigOperators

open Classical in
/-- Incoming label sum minus outgoing label sum. -/
noncomputable def FiveCycleOrnament.weight {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (x : V) : ℤ :=
  (∑ y, if y ∈ {y | G.Adj y x} then g y else 0) -
    (∑ y, if y ∈ {y | G.Adj x y} then g y else 0)

/-- A consecutive bijective labeling with the same weight at every vertex. -/
def FiveCycleOrnament.IsDDMLabeling {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) : Prop :=
  Set.BijOn g Set.univ (Set.Icc (1 : ℤ) (Fintype.card V : ℤ)) ∧
    ∃ k : ℕ, ∀ x : V, FiveCycleOrnament.weight G g x = (k : ℤ)

/-- Five disjoint directed cycles, with each arc going to the cyclic successor. -/
def FiveCycleOrnament.cycles (L : ℕ) [NeZero L] : Digraph (Fin 5 × Fin L) :=
  ⟨fun x y => y = (x.1, x.2 + 1)⟩

/-- The unshifted weighted sum retains the internal arcs of both graphs. -/
noncomputable def FiveCycleOrnament.weightedJoin {V W : Type} [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => FiveCycleOrnament.weight H h x = -g v
    | .inr x, .inl v => FiveCycleOrnament.weight H h x = g v

open Classical in
/-- The base vertices incident to a cross arc in the weighted sum. -/
noncomputable def FiveCycleOrnament.attachmentNodes {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Finset V :=
  Finset.univ.filter fun v => ∃ x,
    (FiveCycleOrnament.weightedJoin G g H h).Adj (.inl v) (.inr x) ∨
    (FiveCycleOrnament.weightedJoin G g H h).Adj (.inr x) (.inl v)

/-- Unshifted attachment at exactly five base vertices as in Definitions 1.4–1.5. -/
def FiveCycleOrnament.IsAttachment {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  (∀ x, FiveCycleOrnament.weight H h x = 0 ∨
    ∃ v, |FiveCycleOrnament.weight H h x| = g v) ∧
  Std.Asymm (FiveCycleOrnament.weightedJoin G g H h).Adj ∧
  FiveCycleOrnament.IsDDMLabeling (FiveCycleOrnament.weightedJoin G g H h) (Sum.elim g h) ∧
  (FiveCycleOrnament.attachmentNodes G g H h).card = 5

/-- Feasibility on a specified base with its given labeling. -/
def FiveCycleOrnament.Feasible {V : Type} [Fintype V]
    (G : Digraph V) (g : V → ℤ) (L : ℕ) : Prop :=
  ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ h, FiveCycleOrnament.IsAttachment G g (FiveCycleOrnament.cycles L) h

/-- The full minimum at p = s = 5, with universal bounds and a concrete attaining base. -/
def wishpool_target_prop : Prop :=
  (∀ {V : Type} [Fintype V] (G : Digraph V) (g : V → ℤ),
    Std.Asymm G.Adj → FiveCycleOrnament.IsDDMLabeling G g →
      (5 ≤ Fintype.card V →
        ∃ h, FiveCycleOrnament.IsAttachment G g (FiveCycleOrnament.cycles 4) h) ∧
      (∀ L : ℕ, FiveCycleOrnament.Feasible G g L → 5 ≤ Fintype.card V ∧ 4 ≤ L)) ∧
  (let G : Digraph (Fin 5) := ⊥
   let g : Fin 5 → ℤ := fun i => i.val + 1
   Std.Asymm G.Adj ∧ FiveCycleOrnament.IsDDMLabeling G g ∧
     ∃ h, FiveCycleOrnament.IsAttachment G g (FiveCycleOrnament.cycles 4) h)
