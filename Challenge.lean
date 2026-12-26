module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Basic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic

@[expose] public section

open scoped Classical

namespace Matboy

variable {V : Type*} [Fintype V]

variable {A B : SimpleGraph V}

/-- A packing is a permutation taking every edge of A
    to a non-edge of B. -/
def Packs (A B : SimpleGraph V) : Prop :=
  ∃ p : Equiv.Perm V,
    ∀ u v : V, A.Adj u v → ¬ B.Adj (p u) (p v)

/-- Symmetric BEC theorem for arbitrary finite vertex sets. -/
theorem bec_min_le_one (A B : SimpleGraph V)
    (hbec : (A.maxDegree + 1) * (B.maxDegree + 1)
      ≤ Fintype.card V + 1)
    (hsmall : min A.maxDegree B.maxDegree ≤ 1) :
    Packs A B := by
  sorry

/-- Full B01 range. No separate degree restriction is imposed. -/
theorem bec_le_seven (A B : SimpleGraph V)
    (hn : Fintype.card V ≤ 7)
    (hbec : (A.maxDegree + 1) * (B.maxDegree + 1)
      ≤ Fintype.card V + 1) :
    ∃ p : Equiv.Perm V, ∀ u v : V,
      A.Adj u v → ¬ B.Adj (p u) (p v) := by
  sorry

end Matboy
