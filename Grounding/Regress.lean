/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.WellFounded
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Common
public import Grounding.Descent

/-!
# Regress and grounding in a source

`r y x` says that `y` passes something on to `x`: being, motion, justification. `base x` says that
`x` has it of itself. There are two ways to say that `x` has it:

* `Grounded r base x`: a finite chain leads from something that has it of itself to `x`.
* `Transmits r base active`: whoever has it, has it of itself or from something that has it, and
  conversely. This is a condition on a whole assignment `active`.

`Grounded` is the least solution of `Transmits`. If `r` is well-founded it is the only one. On an
infinite chain without a base there are others: `succ_transmits_iff` shows that everyone or no one
can have it. So the local rule alone does not decide whether a sourceless regress transmits
anything; reading it inductively does.

Regress premises come in two readings as well. `wellFounded_iff_not_exists_series` shows that
well-foundedness and the absence of an infinite series agree (classically), and
`acc_unbounded_depth` that neither bounds the length of finite chains.

Nothing here says which relations are well-founded.
-/

@[expose] public section

namespace Grounding

universe u

variable {α : Type u} {r : α → α → Prop} {base active : α → Prop} {x y : α}

/-- `x` is a source of `r`: nothing precedes it. -/
def Source (r : α → α → Prop) (x : α) : Prop :=
  ∀ y, ¬ r y x

/-- What has the property of itself, or has it through a finite chain from something that does. -/
inductive Grounded (r : α → α → Prop) (base : α → Prop) : α → Prop
  | base {x : α} : base x → Grounded r base x
  | step {x y : α} : r y x → Grounded r base y → Grounded r base x

/-- `active` follows the local rule: `x` has the property iff it has it of itself or a predecessor
has it. -/
def Transmits (r : α → α → Prop) (base active : α → Prop) : Prop :=
  ∀ x, active x ↔ base x ∨ ∃ y, r y x ∧ active y

/-! ### Grounding has a source -/

/-- Something is grounded iff a finite chain, possibly of length zero, leads to it from the base. -/
theorem grounded_iff_exists_source :
    Grounded r base x ↔ ∃ s, base s ∧ Relation.ReflTransGen r s x := by
  constructor
  · intro h
    induction h with
    | base h => exact ⟨_, h, .refl⟩
    | step hyx _ ih => exact let ⟨s, hs, hsy⟩ := ih; ⟨s, hs, hsy.tail hyx⟩
  · rintro ⟨s, hs, h⟩
    induction h with
    | refl => exact .base hs
    | tail _ hyx ih => exact .step hyx ih

/-- Without a base nothing is grounded, whatever the relation is like. -/
theorem not_grounded_of_forall_not (h : ∀ x, ¬ base x) : ¬ Grounded r base x := fun hx =>
  let ⟨s, hs, _⟩ := grounded_iff_exists_source.mp hx; h s hs

/-- Under an accessible element there is a source, reached by a finite chain. -/
theorem acc_grounded_source (hx : Acc r x) : Grounded r (Source r) x := by
  induction hx with
  | intro x _ ih =>
    by_cases h : ∃ y, r y x
    · exact let ⟨y, hy⟩ := h; .step hy (ih y hy)
    · exact .base fun y hy => h ⟨y, hy⟩

/-! ### Least and only solution of the local rule -/

/-- What is grounded follows the local rule. -/
theorem transmits_grounded : Transmits r base (Grounded r base) := fun _ =>
  ⟨fun h => match h with
    | .base h => .inl h
    | .step hyx hy => .inr ⟨_, hyx, hy⟩,
  fun h => h.elim .base fun ⟨_, hyx, hy⟩ => .step hyx hy⟩

/-- What is grounded is active in every assignment that follows the local rule. -/
theorem Transmits.of_grounded (h : Transmits r base active) (hx : Grounded r base x) :
    active x := by
  induction hx with
  | base hb => exact (h _).mpr (.inl hb)
  | step hyx _ ih => exact (h _).mpr (.inr ⟨_, hyx, ih⟩)

/-- At an accessible element, being active is being grounded. -/
theorem Transmits.iff_grounded (h : Transmits r base active) (hx : Acc r x) :
    active x ↔ Grounded r base x := by
  refine ⟨?_, h.of_grounded⟩
  induction hx with
  | intro x _ ih =>
    intro ha
    rcases (h x).mp ha with hb | ⟨y, hyx, hy⟩
    · exact .base hb
    · exact .step hyx (ih y hyx hy)

/-- The local rule as an operator on sets. Its fixed points are the assignments that follow
the rule. -/
def transmission (r : α → α → Prop) (base : α → Prop) : Set α →o Set α where
  toFun S := {x | base x ∨ ∃ y, r y x ∧ y ∈ S}
  monotone' _ _ h _ := Or.imp_right fun ⟨y, hyx, hy⟩ => ⟨y, hyx, h hy⟩

/-- The assignments that follow the local rule are the fixed points of transmission. -/
theorem transmits_iff_isFixedPt {S : Set α} :
    Transmits r base (· ∈ S) ↔ Function.IsFixedPt (transmission r base) S := by
  rw [Function.IsFixedPt, Set.ext_iff]
  exact forall_congr' fun x => iff_comm

/-- Grounding is the least fixed point of transmission. -/
theorem setOf_grounded_eq_lfp : {x | Grounded r base x} = (transmission r base).lfp := by
  apply le_antisymm
  · intro x hx
    exact (transmits_iff_isFixedPt.mpr (transmission r base).map_lfp).of_grounded hx
  · exact (transmission r base).lfp_le_fixed (transmits_iff_isFixedPt.mp transmits_grounded)

/-- Along a well-founded relation the least and the greatest fixed point agree. -/
theorem lfp_eq_gfp (h : WellFounded r) : (transmission r base).lfp = (transmission r base).gfp := by
  apply le_antisymm (transmission r base).lfp_le_gfp
  intro x hx
  rw [← setOf_grounded_eq_lfp]
  exact ((transmits_iff_isFixedPt.mpr (transmission r base).map_gfp).iff_grounded (h.apply x)).mp hx

/-! ### The infinite chain -/

/-- On the chain `… → 2 → 1 → 0` without a base, exactly two assignments follow the local rule:
everyone is active, or no one is. -/
theorem succ_transmits_iff {active : ℕ → Prop} :
    Transmits (fun y x => y = x + 1) (fun _ => False) active ↔
      (∀ n, active n) ∨ ∀ n, ¬ active n := by
  constructor
  · intro h
    have step (n : ℕ) : active n ↔ active (n + 1) := by simpa using h n
    have all (n : ℕ) : active n ↔ active 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [← step, ih]
    by_cases h0 : active 0
    · exact .inl fun n => (all n).mpr h0
    · exact .inr fun n hn => h0 ((all n).mp hn)
  · rintro (h | h) n <;> simp [h]

/-- With its base at `d`, the chain grounds exactly the members up to `d`. -/
theorem succ_grounded_iff {d n : ℕ} :
    Grounded (fun y x => y = x + 1) (· = d) n ↔ n ≤ d := by
  constructor
  · intro h
    induction h with
    | base h => exact h.le
    | step hyx _ ih => omega
  · intro h
    induction h using Nat.decreasingInduction with
    | self => exact .base rfl
    | of_succ _ _ ih => exact .step rfl ih

/-- Grounding is not preserved when the base recedes to infinity. Every member is grounded from
some depth of the base on, and is not the base itself from some depth on; but the chain without a
base, which is the limit, grounds nothing. -/
theorem grounded_not_closed_under_limit (n : ℕ) :
    (∀ d ≥ n, Grounded (fun y x => y = x + 1) (· = d) n) ∧ (∀ d > n, n ≠ d) ∧
      ¬ Grounded (fun y x => y = x + 1) (fun _ : ℕ => False) n :=
  ⟨fun _ h => succ_grounded_iff.mpr h, fun _ h => h.ne, not_grounded_of_forall_not fun _ => id⟩

/-! ### Readings of "no infinite regress" -/

/-- Well-foundedness excludes exactly the infinite series in which each member is preceded by the
next. The step from no series to well-foundedness uses choice. -/
theorem wellFounded_iff_not_exists_series :
    WellFounded r ↔ ¬ ∃ s : ℕ → α, ∀ n, r (s (n + 1)) (s n) := by
  constructor
  · rintro h ⟨s, hs⟩
    exact acc_not_of_step (h.apply (s 0)) (P := (· ∈ Set.range s))
      (fun _ ⟨n, hn⟩ => ⟨s (n + 1), hn ▸ hs n, n + 1, rfl⟩) ⟨0, rfl⟩
  · intro h
    refine ⟨fun x => ?_⟩
    by_contra hx
    have step (y : {y // ¬ Acc r y}) : ∃ z : {z // ¬ Acc r z}, r z.1 y.1 := by
      by_contra hn
      exact y.2 (.intro _ fun z hz => by_contra fun ha => hn ⟨⟨z, ha⟩, hz⟩)
    choose next hnext using step
    exact h ⟨fun n => (next^[n] ⟨x, hx⟩).1, fun n => by
      change r (next^[n + 1] ⟨x, hx⟩).1 _
      rw [Function.iterate_succ_apply']
      exact hnext _⟩

/-- A relation on which every element is accessible, though one element has finite chains of every
length below it: `none` is preceded by every `some n`, and `some n` by every smaller one. -/
theorem acc_unbounded_depth :
    ∃ r : Option ℕ → Option ℕ → Prop, WellFounded r ∧
      ∀ k, ∃ s : ℕ → Option ℕ, s 0 = none ∧ ∀ i < k, r (s (i + 1)) (s i) := by
  refine ⟨fun y x => ∃ m, y = some m ∧ ∀ n, x = some n → m < n, ?_, fun k => ?_⟩
  · have acc (n : ℕ) : Acc (fun y x : Option ℕ => ∃ m, y = some m ∧ ∀ n, x = some n → m < n)
        (some n) := by
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        refine .intro _ ?_
        rintro _ ⟨m, rfl, hm⟩
        exact ih m (hm n rfl)
    refine ⟨fun x => .intro x ?_⟩
    rintro _ ⟨m, rfl, _⟩
    exact acc m
  · refine ⟨fun i => if i = 0 then none else some (k - i), rfl, fun i hi => ?_⟩
    refine ⟨k - (i + 1), rfl, fun n hn => ?_⟩
    by_cases h : i = 0
    · simp [h] at hn
    · simp only [h, ite_false, Option.some.injEq] at hn
      omega

end Grounding
