/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Relation
public import Mathlib.Order.WellFounded

/-!
# Fine's pure logic of ground

The system PLG of Kit Fine, *The Pure Logic of Ground*, The Review of Symbolic Logic 5 (2012),
1–25, § 2. It has four operators:

|         | strict  | weak    |
| ------- | ------- | ------- |
| full    | `Δ < C` | `Δ ≤ C` |
| partial | `A ≺ C` | `A ≼ C` |

Here `Δ` is a set of atoms, possibly empty or infinite. `Derivable S s` is derivability from a set
`S` of assumed sequents, rule for rule as on p. 5.

## Encoding

* `cut` takes an indexed family, so that an atom can occur more than once with different grounds,
  as in Fine's derivation of amalgamation.
* The rules from full to partial ground read `Δ, A < C` as `A ∈ Δ` and `Δ < C`.
* Non-circularity concludes `⊥`, by which Fine means that any sequent can be derived.

## Results

* `strictTrans`, `amalgamateWeak`, `amalgamateStrict`: the rules that Fine derives on pp. 6–7.
* `Consistent.not_transGen`, `Consistent.wellFounded`: from consistent assumptions no cycle of
  strict ground is derivable, and with finitely many atoms strict ground is well-founded.
* `HoldsAtRank.of_derivable`: PLG is sound for the reading on which strict ground goes down in rank
  and weak ground does not go up. This is a tool for consistency proofs, not Fine's semantics.
* `exists_consistent_infinite_descent`: consistent assumptions can have an infinite descent of
  strict ground.

Fine's fact semantics (§ 3) and his soundness and completeness theorems are not formalised.
-/

@[expose] public section

namespace Grounding.PureLogic

universe u

/-- A sequent of PLG. -/
inductive Sequent (Atom : Type u) : Type u
  /-- `Δ ≤ C` -/
  | weakFull (antecedents : Set Atom) (consequent : Atom)
  /-- `A ≼ C` -/
  | weakPartial (antecedent consequent : Atom)
  /-- `Δ < C` -/
  | strictFull (antecedents : Set Atom) (consequent : Atom)
  /-- `A ≺ C` -/
  | strictPartial (antecedent consequent : Atom)

open Sequent

/-- `Derivable S s`: the sequent `s` is derivable from the set `S` of sequents
in Fine's system PLG (p. 5–6), i.e. it lies in every set containing `S` and
closed under the rules below. -/
inductive Derivable {Atom : Type u} (S : Set (Sequent Atom)) : Sequent Atom → Prop
  /-- Members of `S` are derivable from `S`. -/
  | assumption {s : Sequent Atom} : s ∈ S → Derivable S s
  /-- Subsumption `(</≤)`: strict full ground is weak full ground. -/
  | subsumptionStrictFull {Δ : Set Atom} {C : Atom} :
      Derivable S (strictFull Δ C) → Derivable S (weakFull Δ C)
  /-- Subsumption `(≺/≼)`: strict partial ground is weak partial ground. -/
  | subsumptionStrictPartial {A C : Atom} :
      Derivable S (strictPartial A C) → Derivable S (weakPartial A C)
  /-- Subsumption `(</≺)`: each antecedent of a strict full ground is a
  strict partial ground. -/
  | subsumptionStrictFullPartial {Δ : Set Atom} {A C : Atom} :
      Derivable S (strictFull Δ C) → A ∈ Δ → Derivable S (strictPartial A C)
  /-- Subsumption `(≤/≼)`: each antecedent of a weak full ground is a weak
  partial ground. -/
  | subsumptionWeakFullPartial {Δ : Set Atom} {A C : Atom} :
      Derivable S (weakFull Δ C) → A ∈ Δ → Derivable S (weakPartial A C)
  /-- `Cut(≤/≤)`: from `Δᵢ ≤ Aᵢ` for every index and `A₁, A₂, … ≤ C`, infer
  `Δ₁, Δ₂, … ≤ C`. -/
  | cut {ι : Type u} (A : ι → Atom) (Δ : ι → Set Atom) {C : Atom} :
      (∀ i, Derivable S (weakFull (Δ i) (A i))) →
        Derivable S (weakFull (Set.range A) C) →
          Derivable S (weakFull (⋃ i, Δ i) C)
  /-- Transitivity `(≼/≼)`. -/
  | transWeakWeak {A B C : Atom} :
      Derivable S (weakPartial A B) → Derivable S (weakPartial B C) →
        Derivable S (weakPartial A C)
  /-- Transitivity `(≼/≺)`. -/
  | transWeakStrict {A B C : Atom} :
      Derivable S (weakPartial A B) → Derivable S (strictPartial B C) →
        Derivable S (strictPartial A C)
  /-- Transitivity `(≺/≼)`. -/
  | transStrictWeak {A B C : Atom} :
      Derivable S (strictPartial A B) → Derivable S (weakPartial B C) →
        Derivable S (strictPartial A C)
  /-- Identity `(≤)`: `A ≤ A`, from no premises. -/
  | identity (A : Atom) : Derivable S (weakFull {A} A)
  /-- Non-Circularity `(≺)`: from `A ≺ A`, any sequent whatever. -/
  | nonCircularity {A : Atom} (s : Sequent Atom) :
      Derivable S (strictPartial A A) → Derivable S s
  /-- Reverse Subsumption `(≤/≺)`: a weak full ground all of whose antecedents
  are strict partial grounds of `C` is a strict full ground of `C`. -/
  | reverseSubsumption {Δ : Set Atom} {C : Atom} :
      Derivable S (weakFull Δ C) → (∀ A ∈ Δ, Derivable S (strictPartial A C)) →
        Derivable S (strictFull Δ C)

/-- The strict partial ground `A ≺ C` is derivable from `S`. -/
def StrictlyGrounds {Atom : Type u} (S : Set (Sequent Atom)) (A C : Atom) : Prop :=
  Derivable S (strictPartial A C)

/-- `S` is consistent: some sequent is not derivable from it. -/
def Consistent {Atom : Type u} (S : Set (Sequent Atom)) : Prop :=
  ∃ s, ¬ Derivable S s

variable {Atom : Type u} {S : Set (Sequent Atom)} {A B C : Atom}

/-! ### Derived rules -/

/-- Transitivity `(≺/≺)`. -/
theorem strictTrans (hAB : StrictlyGrounds S A B) (hBC : StrictlyGrounds S B C) :
    StrictlyGrounds S A C :=
  .transWeakStrict (.subsumptionStrictPartial hAB) hBC

/-- Amalgamation `(≤)`: weak full grounds of `C` can be put together. Cut them against `C ≤ C`,
with `C` listed once for each of them. -/
theorem amalgamateWeak {ι : Type u} [Nonempty ι] {Δ : ι → Set Atom}
    (h : ∀ i, Derivable S (weakFull (Δ i) C)) : Derivable S (weakFull (⋃ i, Δ i) C) :=
  .cut (fun _ => C) Δ h (by rw [Set.range_const]; exact .identity C)

/-- Amalgamation `(<)`: strict full grounds of `C` can be put together. -/
theorem amalgamateStrict {ι : Type u} [Nonempty ι] {Δ : ι → Set Atom}
    (h : ∀ i, Derivable S (strictFull (Δ i) C)) : Derivable S (strictFull (⋃ i, Δ i) C) := by
  refine .reverseSubsumption (amalgamateWeak fun i => .subsumptionStrictFull (h i)) fun A hA => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hA
  exact .subsumptionStrictFullPartial (h i) hi

/-! ### Consistent assumptions -/

/-- A chain of strict grounds is a strict ground. -/
theorem StrictlyGrounds.of_transGen (h : Relation.TransGen (StrictlyGrounds S) A C) :
    StrictlyGrounds S A C := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact strictTrans ih h

namespace Consistent

variable (hS : Consistent S)
include hS

/-- From consistent assumptions no strict ground of an atom in itself can be derived. -/
theorem not_strictlyGrounds_self (A : Atom) : ¬ StrictlyGrounds S A A := fun h =>
  let ⟨s, hs⟩ := hS; hs (.nonCircularity s h)

/-- No cycle of strict ground is derivable. -/
theorem not_transGen (A : Atom) : ¬ Relation.TransGen (StrictlyGrounds S) A A :=
  fun h => hS.not_strictlyGrounds_self A (.of_transGen h)

/-- A strict ground is not weakly grounded in what it grounds. -/
theorem not_weakPartial (h : StrictlyGrounds S A B) : ¬ Derivable S (weakPartial B A) :=
  fun hBA => hS.not_strictlyGrounds_self A (.transStrictWeak h hBA)

/-- With finitely many atoms, strict ground is well-founded. -/
theorem wellFounded [Finite Atom] : WellFounded (StrictlyGrounds S) :=
  have : IsTrans Atom (StrictlyGrounds S) := ⟨fun _ _ _ => strictTrans⟩
  have : Std.Irrefl (StrictlyGrounds S) := ⟨hS.not_strictlyGrounds_self⟩
  Finite.wellFounded_of_trans_of_irrefl _

end Consistent

/-! ### Ranks -/

variable {β : Type*} [Preorder β] {rank : Atom → β}

/-- The sequent holds at `rank`: strict ground goes strictly down, and weak ground not up. -/
def HoldsAtRank (rank : Atom → β) : Sequent Atom → Prop
  | weakFull Δ C => ∀ A ∈ Δ, rank A ≤ rank C
  | weakPartial A C => rank A ≤ rank C
  | strictFull Δ C => ∀ A ∈ Δ, rank A < rank C
  | strictPartial A C => rank A < rank C

/-- Whatever is derivable from sequents that hold at `rank` holds at `rank`. -/
theorem HoldsAtRank.of_derivable (hS : ∀ s ∈ S, HoldsAtRank rank s) {s : Sequent Atom}
    (h : Derivable S s) : HoldsAtRank rank s := by
  induction h with
  | assumption hs => exact hS _ hs
  | subsumptionStrictFull _ ih => exact fun A hA => (ih A hA).le
  | subsumptionStrictPartial _ ih => exact le_of_lt ih
  | subsumptionStrictFullPartial _ hA ih => exact ih _ hA
  | subsumptionWeakFullPartial _ hA ih => exact ih _ hA
  | cut A Δ _ _ ih ihC =>
    intro B hB
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hB
    exact (ih i B hi).trans (ihC (A i) ⟨i, rfl⟩)
  | transWeakWeak _ _ ih₁ ih₂ => exact le_trans ih₁ ih₂
  | transWeakStrict _ _ ih₁ ih₂ => exact lt_of_le_of_lt ih₁ ih₂
  | transStrictWeak _ _ ih₁ ih₂ => exact lt_of_lt_of_le ih₁ ih₂
  | identity A => exact fun B hB => (congrArg rank (Set.mem_singleton_iff.mp hB)).le
  | nonCircularity _ _ ih => exact absurd ih (lt_irrefl _)
  | reverseSubsumption _ _ _ ih => exact fun A hA => ih A hA

/-- Assumptions that hold at some rank are consistent, if there is an atom at all. -/
theorem consistent_of_holdsAtRank [Nonempty Atom] (hS : ∀ s ∈ S, HoldsAtRank rank s) :
    Consistent S :=
  let ⟨A⟩ := ‹Nonempty Atom›
  ⟨strictPartial A A, fun h => lt_irrefl _ (HoldsAtRank.of_derivable hS h : rank A < rank A)⟩

/-- Non-circularity does not exclude an infinite descent: the assumptions `n + 1 ≺ n` are
consistent. -/
theorem exists_consistent_infinite_descent :
    ∃ S : Set (Sequent ℕ), Consistent S ∧ (∀ n, StrictlyGrounds S (n + 1) n) ∧
      ¬ WellFounded (StrictlyGrounds S) := by
  have step (n : ℕ) : StrictlyGrounds {s | ∃ n, s = strictPartial (n + 1) n} (n + 1) n :=
    .assumption ⟨n, rfl⟩
  refine ⟨_, consistent_of_holdsAtRank (rank := OrderDual.toDual) ?_, step, fun h => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact OrderDual.toDual_lt_toDual.mpr n.lt_succ_self
  · obtain ⟨m, -, hm⟩ := h.has_min Set.univ Set.univ_nonempty
    exact hm (m + 1) trivial (step m)

end Grounding.PureLogic
