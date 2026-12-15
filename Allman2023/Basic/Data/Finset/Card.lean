module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Tactic.Linarith

/-!
# Finite sets of a given small cardinality

Facts about sets of two and four elements, written with explicit elements: a set of four has two
distinct elements and four names, a third element of a set of two is the other, and a type of four
elements has two distinct ones.
-/

@[expose] public section

open Finset

variable {α : Type*}

namespace Finset

variable [DecidableEq α]

omit [DecidableEq α] in
/-- A set of four elements has two distinct ones. -/
theorem nontrivial_coe_of_card_eq_four {Q : Finset α} (hQ : Q.card = 4) : (Q : Set α).Nontrivial :=
  Finset.one_lt_card_iff_nontrivial.mp (by omega)

/-- A set of four elements, named. -/
theorem exists_eq_of_card_eq_four {Q : Finset α} (h : Q.card = 4) :
    ∃ a b c d : α, ({a, b, c, d} : Finset α) = Q := by
  obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.mp h
  obtain ⟨b, c, d, -, -, -, rfl⟩ := Finset.card_eq_three.mp ht
  exact ⟨a, b, c, d, rfl⟩

/-- In a set of two elements, an element other than one of two distinct elements of the set is the
other. -/
theorem eq_of_mem_of_card_eq_two {S : Finset α} (hS : #S = 2) {a b c : α} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  obtain ⟨u, v, -, rfl⟩ := card_eq_two.1 hS
  simp only [mem_insert, mem_singleton] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first
    | rfl
    | exact absurd rfl hab
    | exact absurd rfl hca

end Finset

namespace Fintype

variable [Fintype α]

/-- A type of four elements has two distinct ones. -/
theorem nontrivial_of_card_eq_four (h : Fintype.card α = 4) : Nontrivial α :=
  Fintype.one_lt_card_iff_nontrivial.mp (by omega)

end Fintype
