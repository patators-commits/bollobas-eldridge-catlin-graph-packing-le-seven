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

end Matboy
