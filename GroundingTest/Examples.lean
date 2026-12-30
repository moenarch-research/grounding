/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Grounding

/-! Worked examples. -/

namespace GroundingTest

open Grounding PureLogic Sequent

/-- If every borrower borrows from someone and lending is well-founded, some lender does not
borrow. -/
example {Person : Type} {lends : Person → Person → Prop} (h : WellFounded lends) (p : Person) :
    ∃ s, Source lends s ∧ Relation.ReflTransGen lends s p :=
  grounded_iff_exists_source.mp (acc_grounded_source (h.apply p))

/-- On an endless chain of lenders the local rule allows that everyone has money. -/
example : Transmits (fun y x : ℕ => y = x + 1) (fun _ => False) (fun _ => True) :=
  succ_transmits_iff.mpr (.inl fun _ => trivial)

/-- A conjunction assumed to be grounded in its conjuncts is not a ground of either. -/
example : ¬ StrictlyGrounds {strictFull {0, 1} 2} (2 : Fin 3) 0 := fun h => by
  have hS : ∀ s ∈ ({strictFull {0, 1} 2} : Set (Sequent (Fin 3))), HoldsAtRank id s := by
    rintro _ rfl A (rfl | rfl) <;> decide
  exact absurd (HoldsAtRank.of_derivable hS h) (show ¬ (2 : Fin 3) < 0 by decide)

end GroundingTest
