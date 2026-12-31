/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Grounding
import Mathlib.Data.Fintype.Basic

/-! Positive and negative instances of each definition. -/

namespace GroundingTest.Sanity

open Grounding PureLogic Sequent

/-! ### Regress

`0` passes something on to `1` and `1` to `2`. `3` and `4` pass it on to each other. -/

/-- `r y x` says that `x` receives from `y`. -/
def r (y x : Fin 5) : Prop := (y, x) ∈ [(0, 1), (1, 2), (3, 4), (4, 3)]

instance : DecidableRel r := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

instance (l : List (Fin 5)) : Decidable (Transmits r (· = 1) (· ∈ l)) :=
  inferInstanceAs (Decidable (∀ x, x ∈ l ↔ x = 1 ∨ ∃ y, r y x ∧ y ∈ l))

/-- The only source is `0`. -/
example : ∀ x, Source r x ↔ x = 0 := by unfold Source; decide

/-- With the base `{1}` what is grounded is `1` and `2`: not `0`, which only gives, and not the
cycle. -/
example : ∀ x, Grounded r (· = 1) x ↔ x = 1 ∨ x = 2 := by
  refine fun x => ⟨fun h => ?_, ?_⟩
  · induction h with
    | base h => exact .inl h
    | @step x y hyx _ ih => clear * - hyx ih; revert x y; decide
  · rintro (rfl | rfl)
    · exact .base rfl
    · exact .step (y := 1) (by decide) (.base rfl)

/-- The local rule allows two assignments for the base `{1}`, without and with the cycle. Half of
the cycle is not allowed, nor is an assignment that omits the base or stops at it. -/
example : Transmits r (· = 1) (· ∈ [1, 2]) ∧ Transmits r (· = 1) (· ∈ [1, 2, 3, 4]) ∧
    ¬ Transmits r (· = 1) (· ∈ [1, 2, 3]) ∧ ¬ Transmits r (· = 1) (· ∈ [2]) ∧
    ¬ Transmits r (· = 1) (· ∈ [1]) := by
  decide

/-- One step of transmission: the base, and what receives from the set. The members of the set
themselves are kept only if they receive or are in the base. -/
example : transmission r (· = 1) {0, 3} = {1, 4} ∧ transmission r (· = 1) {1} = {1, 2} ∧
    transmission r (· = 1) ∅ = {1} ∧ transmission r (fun _ => False) ∅ = ∅ := by
  have h (S : Set (Fin 5)) (b : Fin 5 → Prop) (x : Fin 5) :
      x ∈ transmission r b S ↔ b x ∨ ∃ y, r y x ∧ y ∈ S := Iff.rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [h, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] <;>
    revert x <;> decide

/-- Its least fixed point leaves the cycle out, its greatest contains it. So the assumption that the
relation is well-founded is needed in `lfp_eq_gfp`. -/
example : 3 ∉ (transmission r (· = 1)).lfp ∧ 3 ∈ (transmission r (· = 1)).gfp ∧
    ¬ WellFounded r := by
  have h₁ : Transmits r (· = 1) (· ∈ {x | x ∈ [1, 2]}) :=
    (by decide : Transmits r (· = 1) (· ∈ [1, 2]))
  have h₂ : Transmits r (· = 1) (· ∈ {x | x ∈ [1, 2, 3, 4]}) :=
    (by decide : Transmits r (· = 1) (· ∈ [1, 2, 3, 4]))
  have h3 : (3 : Fin 5) ∉ (transmission r (· = 1)).lfp := fun h =>
    absurd ((transmission r (· = 1)).lfp_le_fixed (transmits_iff_isFixedPt.mp h₁) h)
      (by decide : (3 : Fin 5) ∉ [1, 2])
  have h3' : (3 : Fin 5) ∈ (transmission r (· = 1)).gfp :=
    (transmission r (· = 1)).le_gfp (transmits_iff_isFixedPt.mp h₂).ge
      (by decide : (3 : Fin 5) ∈ [1, 2, 3, 4])
  exact ⟨h3, h3', fun h => h3 (lfp_eq_gfp h ▸ h3')⟩

/-! ### Sequents at a rank -/

/-- With the numbers as ranks, a weak ground may have the same rank and a strict one may not. All
members of a full ground count, and the empty set grounds everything. -/
example : HoldsAtRank id (weakFull {0, 2} 2) ∧ ¬ HoldsAtRank id (strictFull {0, 2} 2) ∧
    HoldsAtRank id (strictFull {0, 1} 2) ∧ ¬ HoldsAtRank id (weakFull {0, 3} 2) ∧
    HoldsAtRank id (weakPartial 2 2) ∧ ¬ HoldsAtRank id (strictPartial 2 2) ∧
    HoldsAtRank id (strictPartial 1 2) ∧ ¬ HoldsAtRank id (weakPartial 3 2) ∧
    HoldsAtRank id (strictFull ∅ 0) := by
  simp [HoldsAtRank]

/-! ### Consistency -/

/-- Nothing at all is consistent, and so is one strict ground. -/
example : Consistent (∅ : Set (Sequent ℕ)) ∧ Consistent {strictPartial 0 1} :=
  ⟨consistent_of_holdsAtRank (rank := id) (by simp),
    consistent_of_holdsAtRank (rank := id) (by rintro _ rfl; exact Nat.one_pos)⟩

/-- Two sentences that ground each other, the one strictly and the other weakly, are inconsistent.
If both grounds are weak they are not. -/
example : ¬ Consistent {strictPartial 0 1, weakPartial 1 0} ∧
    Consistent {weakPartial 0 1, weakPartial 1 (0 : ℕ)} :=
  ⟨fun h => h.not_weakPartial (A := 0) (B := (1 : ℕ)) (.assumption (.inl rfl))
      (.assumption (.inr rfl)),
    consistent_of_holdsAtRank (rank := fun _ => 0) (by rintro _ (rfl | rfl) <;> exact le_rfl)⟩

/-- A full ground that contains what it grounds: the weak one is harmless, the strict one is
inconsistent. -/
example : Consistent {weakFull {0, 1} (1 : ℕ)} ∧ ¬ Consistent {strictFull {0, 1} (1 : ℕ)} :=
  ⟨consistent_of_holdsAtRank (rank := id) (by rintro _ rfl A (rfl | rfl) <;> simp),
    fun h => h.not_strictlyGrounds_self 1
      (.subsumptionStrictFullPartial (.assumption rfl) (.inr rfl))⟩

end GroundingTest.Sanity
