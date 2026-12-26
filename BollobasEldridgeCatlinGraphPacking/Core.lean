module

public import BollobasEldridgeCatlinGraphPacking.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Perm.Basic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic

@[expose] public section

open scoped Classical

namespace Matboy

variable {V : Type*} [Fintype V]

variable {A B : SimpleGraph V}

/-- The cardinality of a neighbourhood is bounded by maximum degree. -/
theorem neighborBound (G : SimpleGraph V) (u : V) :
    (G.neighborFinset u).card ≤ G.maxDegree := by
  simpa using G.degree_le_maxDegree u

/-- A graph of maximum degree at most one admits a partner map.
    Isolated vertices may be assigned themselves. -/
theorem partners (ha : A.maxDegree ≤ 1) :
    ∃ m : V → V, ∀ u v : V, A.Adj u v → m u = v := by
  have ex (u : V) : ∃ v : V, ∀ w : V, A.Adj u w → v = w := by
    by_cases he : ∃ v : V, A.Adj u v
    · obtain ⟨v, hv⟩ := he
      refine ⟨v, ?_⟩
      intro w hw
      have hv' : v ∈ A.neighborFinset u := by
        simpa only [SimpleGraph.mem_neighborFinset] using hv
      have hw' : w ∈ A.neighborFinset u := by
        simpa only [SimpleGraph.mem_neighborFinset] using hw
      by_contra hne
      have htwo : 1 < (A.neighborFinset u).card :=
        Finset.one_lt_card.mpr ⟨v, hv', w, hw', hne⟩
      exact (not_lt_of_ge ((neighborBound A u).trans ha)) htwo
    · exact ⟨u, fun w hw => (he ⟨w, hw⟩).elim⟩
  exact ⟨fun u => Classical.choose (ex u),
    fun u => Classical.choose_spec (ex u)⟩

/-- Find a vertex z with which x can exchange its image.
    The two forbidden sets overlap at x. -/
theorem findSwap {m : V → V}
    (hm : ∀ u v : V, A.Adj u v → m u = v)
    (hbec : (A.maxDegree + 1) * (B.maxDegree + 1)
      ≤ Fintype.card V + 1)
    (p : Equiv.Perm V) {x y : V}
    (hxy : A.Adj x y) (hit : B.Adj (p x) (p y)) :
    ∃ z : V, z ≠ y ∧
      (¬ B.Adj (p z) (p y)) ∧
      (∀ w : V, A.Adj z w → ¬ B.Adj (p x) (p w)) := by
  let S : Finset V := (B.neighborFinset (p y)).image p.symm
  let T : Finset V :=
    (B.neighborFinset (p x)).image (fun a => m (p.symm a))

  have intoS (u : V) (h : B.Adj (p u) (p y)) : u ∈ S := by
    refine Finset.mem_image.mpr ⟨p u, ?_, p.symm_apply_apply u⟩
    simpa only [SimpleGraph.mem_neighborFinset] using h.symm

  have intoT (u v : V) (e : A.Adj u v)
      (h : B.Adj (p x) (p v)) : u ∈ T := by
    refine Finset.mem_image.mpr ⟨p v, ?_, ?_⟩
    · simpa only [SimpleGraph.mem_neighborFinset] using h
    · change m (p.symm (p v)) = u
      rw [p.symm_apply_apply]
      exact hm v u e.symm

  have hS : S.card ≤ B.maxDegree :=
    le_trans Finset.card_image_le (neighborBound B (p y))
  have hT : T.card ≤ B.maxDegree :=
    le_trans Finset.card_image_le (neighborBound B (p x))

  have overlap : 0 < (S ∩ T).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, Finset.mem_inter.mpr
      ⟨intoS x hit, intoT x y hxy hit⟩⟩

  -- An actual conflict supplies the positive degree premise.
  have hy : y ∈ A.neighborFinset x := by
    simpa only [SimpleGraph.mem_neighborFinset] using hxy
  have hpos : 0 < A.maxDegree :=
    lt_of_lt_of_le (Finset.card_pos.mpr ⟨y, hy⟩)
      (neighborBound A x)
  have htwo : 2 ≤ A.maxDegree + 1 := by omega
  have hd : 2 * (B.maxDegree + 1) ≤ Fintype.card V + 1 :=
    le_trans (Nat.mul_le_mul_right (B.maxDegree + 1) htwo) hbec

  have room :
      (insert y (S ∪ T)).card < (Finset.univ : Finset V).card := by
    have hu := Finset.card_union_add_card_inter S T
    have hi := Finset.card_insert_le y (S ∪ T)
    rw [Finset.card_univ]
    omega

  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ insert y (S ∪ T) := by
    by_contra he
    apply (not_le_of_gt room)
    apply Finset.card_le_card
    intro z _
    by_contra hn
    exact he ⟨z, hn⟩

  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
  exact ⟨z, hz.1,
    fun h => hz.2.1 (intoS z h),
    fun w e h => hz.2.2 (intoT z w e h)⟩

/-- The exchange removes every conflict incident with x
    and creates no new conflicts anywhere. -/
theorem repair {m : V → V}
    (hm : ∀ u v : V, A.Adj u v → m u = v)
    (hbec : (A.maxDegree + 1) * (B.maxDegree + 1)
      ≤ Fintype.card V + 1)
    (p : Equiv.Perm V) {x y : V}
    (hxy : A.Adj x y) (hit : B.Adj (p x) (p y)) :
    ∃ q : Equiv.Perm V, ∀ u v : V,
      A.Adj u v → B.Adj (q u) (q v) →
      u ≠ x ∧ B.Adj (p u) (p v) := by
  obtain ⟨z, hzy, safeX, safeZ⟩ :=
    findSwap hm hbec p hxy hit
  let q : Equiv.Perm V := (Equiv.swap x z).trans p

  have qx : q x = p z := by simp [q]
  have qz : q z = p x := by simp [q]
  have keep (w : V) (hx : w ≠ x) (hz : w ≠ z) :
      q w = p w := by
    change p (Equiv.swap x z w) = p w
    rw [Equiv.swap_apply_of_ne_of_ne hx hz]

  have endpoint (u v : V) (e : A.Adj u v)
      (bad : B.Adj (q u) (q v)) :
      u ≠ x ∧ q u = p u := by
    have ux : u ≠ x := by
      intro h
      subst u
      have vy : v = y := (hm x v e).symm.trans (hm x y hxy)
      subst v
      rw [qx, keep y hxy.ne.symm hzy.symm] at bad
      exact safeX bad
    have uz : u ≠ z := by
      intro h
      subst u
      have vx : v ≠ x := by
        intro hv
        subst v
        exact hzy ((hm x z e.symm).symm.trans (hm x y hxy))
      rw [qz, keep v vx e.ne.symm] at bad
      exact safeZ v e bad
    exact ⟨ux, keep u ux uz⟩

  refine ⟨q, ?_⟩
  intro u v e bad
  obtain ⟨ux, hu⟩ := endpoint u v e bad
  have hv := (endpoint v u e.symm bad.symm).2
  rw [hu, hv] at bad
  exact ⟨ux, bad⟩

/-- BEC for a first graph of maximum degree at most one.
    The empty graph and the empty vertex type are included. -/
theorem maxDegree_le_one (A B : SimpleGraph V)
    (ha : A.maxDegree ≤ 1)
    (hbec : (A.maxDegree + 1) * (B.maxDegree + 1)
      ≤ Fintype.card V + 1) :
    Packs A B := by
  obtain ⟨m, hm⟩ := partners ha

  have partialPack (s : Finset V) :
      ∃ p : Equiv.Perm V, ∀ u ∈ s, ∀ v : V,
        A.Adj u v → ¬ B.Adj (p u) (p v) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Equiv.refl V, by simp⟩
    | @insert x s _hx ih =>
      obtain ⟨p, hp⟩ := ih
      by_cases hc : ∃ y : V, A.Adj x y ∧ B.Adj (p x) (p y)
      · obtain ⟨y, hxy, hit⟩ := hc
        obtain ⟨q, hq⟩ := repair hm hbec p hxy hit
        refine ⟨q, ?_⟩
        intro u hu v e bad
        obtain ⟨hne, old⟩ := hq u v e bad
        have hus : u ∈ s :=
          (Finset.mem_insert.mp hu).resolve_left hne
        exact hp u hus v e old
      · refine ⟨p, ?_⟩
        intro u hu v e bad
        rcases Finset.mem_insert.mp hu with hux | hus
        · subst u
          exact hc ⟨v, e, bad⟩
        · exact hp u hus v e bad

  obtain ⟨p, hp⟩ := partialPack Finset.univ
  exact ⟨p, fun u v => hp u (Finset.mem_univ u) v⟩

/-- Symmetric BEC theorem for arbitrary finite vertex sets. -/
theorem bec_min_le_one (A B : SimpleGraph V)
    (hbec : (A.maxDegree + 1) * (B.maxDegree + 1)
      ≤ Fintype.card V + 1)
    (hsmall : min A.maxDegree B.maxDegree ≤ 1) :
    Packs A B := by
  rcases le_total A.maxDegree B.maxDegree with hab | hba
  · rw [min_eq_left hab] at hsmall
    exact maxDegree_le_one A B hsmall hbec
  · rw [min_eq_right hba] at hsmall
    rw [Nat.mul_comm] at hbec
    obtain ⟨p, hp⟩ := maxDegree_le_one B A hsmall hbec
    refine ⟨p.symm, ?_⟩
    intro u v e hit
    apply hp (p.symm u) (p.symm v) hit
    simpa only [Equiv.apply_symm_apply] using e

/-- Full B01 range. No separate degree restriction is imposed. -/
theorem bec_le_seven (A B : SimpleGraph V)
    (hn : Fintype.card V ≤ 7)
    (hbec : (A.maxDegree + 1) * (B.maxDegree + 1)
      ≤ Fintype.card V + 1) :
    ∃ p : Equiv.Perm V, ∀ u v : V,
      A.Adj u v → ¬ B.Adj (p u) (p v) := by
  apply bec_min_le_one A B hbec
  by_contra h
  have hmin : 2 ≤ min A.maxDegree B.maxDegree := by omega
  have ha : 2 ≤ A.maxDegree := hmin.trans (min_le_left _ _)
  have hb : 2 ≤ B.maxDegree := hmin.trans (min_le_right _ _)
  have ha' : 3 ≤ A.maxDegree + 1 := by omega
  have hb' : 3 ≤ B.maxDegree + 1 := by omega
  have nine : 3 * 3 ≤ Fintype.card V + 1 :=
    (Nat.mul_le_mul ha' hb').trans hbec
  omega

end Matboy
