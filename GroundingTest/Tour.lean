/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Grounding

/-!
# Red because scarlet

The ball is scarlet. So it is red. It is red *because* it is scarlet, and not the other way round.

The ball is also red and round. This is true because the ball is red and because it is round. Again
the other direction is wrong: the ball is not red because it is red and round. But "it is red" does
follow from "it is red and round". So "because" is not the same as "it follows that".

```figure
s (0,0) "scarlet" .accent
r (1,0) "red"
o (1,1) "round" .accent
b (2,0.5) "red and round"
s -> r
r -> b
o -> b
caption: An arrow leads from a reason to what holds because of it.
```

Philosophers call this relation **ground**. It is not about causes in time: nothing happens when a
scarlet ball is red. This page is about two questions. Which rules does "because" obey? And must a
chain of reasons come to an end?
-/

namespace GroundingTest.Tour

open Grounding PureLogic Sequent

/-!
# Rules for "because"

In 2012 Kit Fine published a system of rules, the *pure logic of ground*. It does not look inside
the sentences. It only says which statements of ground follow from others. There are four forms:

| | strict | weak |
| --- | --- | --- |
| full | `Δ < C`: the reasons `Δ` together explain `C` | `Δ ≤ C` |
| partial | `A ≺ C`: `A` is one of the reasons for `C` | `A ≼ C` |

The weak forms are like "at least as basic as": every sentence is a weak ground of itself, and no
sentence is a strict ground of itself.

We number our sentences. Two statements of ground are assumed, and `Derivable ball s` says that `s`
follows from them by Fine's rules.
-/

abbrev scarlet : Fin 4 := 0
abbrev red : Fin 4 := 1
abbrev round : Fin 4 := 2
abbrev redAndRound : Fin 4 := 3

/-- "Red because scarlet" and "red and round because red, and because round". -/
def ball : Set (Sequent (Fin 4)) :=
  {strictFull {scarlet} red, strictFull {red, round} redAndRound}

/-- "Red" is one of the reasons for "red and round". -/
theorem red_grounds : StrictlyGrounds ball red redAndRound :=
  .subsumptionStrictFullPartial (.assumption (.inr rfl)) (.inl rfl)

theorem scarlet_grounds : StrictlyGrounds ball scarlet red :=
  .subsumptionStrictFullPartial (.assumption (.inl rfl)) rfl

/-- So the ball is red and round partly because it is scarlet. -/
example : StrictlyGrounds ball scarlet redAndRound :=
  strictTrans scarlet_grounds red_grounds

/-!
# Showing that something does not follow

How can one be sure that the rules do *not* give "red because red and round"? Trying all derivations
is hopeless, because there are infinitely many. The library uses **ranks**. Give each sentence a
number such that every reason has a smaller number than what it explains. All of Fine's rules
respect such numbers. So whatever can be derived respects them too.

In our list each sentence already has a suitable number: 0 and 1 for "scarlet" and "red", 2 for
"round", 3 for "red and round".
-/

theorem ball_ranked : ∀ s ∈ ball, HoldsAtRank id s := by
  rintro _ (rfl | rfl)
  · rintro _ rfl
    decide
  · rintro _ (rfl | rfl) <;> decide

example : ¬ StrictlyGrounds ball redAndRound red := fun h =>
  absurd (HoldsAtRank.of_derivable ball_ranked h) (show ¬ redAndRound < red by decide)

/-!
# No reason explains itself

Suppose somebody says: the singer is popular because of being famous, and famous because of being
popular. By Fine's rules "popular" would then be a strict ground of itself, and from that everything
follows. Call a set of statements **consistent** if not everything follows from it. Consistent
statements never lead round in a circle, however long:
-/

example {Atom : Type} {S : Set (Sequent Atom)} (hS : Consistent S) (A : Atom) :
    ¬ Relation.TransGen (StrictlyGrounds S) A A :=
  hS.not_transGen A

/-!
If there are only finitely many sentences, a chain of reasons without a circle must stop. In
mathematical words, strict ground is then *well-founded*:
-/

example {Atom : Type} [Finite Atom] {S : Set (Sequent Atom)} (hS : Consistent S) :
    WellFounded (StrictlyGrounds S) :=
  hS.wellFounded

/-!
With infinitely many sentences this is no longer so. The statements "0 because of 1", "1 because of
2", "2 because of 3" and so on are consistent. No rule of the logic says that reasons must come to
an end. Whoever thinks that they do needs a further argument.
-/

example : ∃ S : Set (Sequent ℕ), Consistent S ∧ (∀ n, StrictlyGrounds S (n + 1) n) ∧
    ¬ WellFounded (StrictlyGrounds S) :=
  exists_consistent_infinite_descent

/-!
# A rumour without a witness

What would be wrong with a chain of reasons that never ends? Think of a rumour. Person 0 knows it
from person 1, who knows it from person 2, and so on. The rule is: *you know it if and only if you
saw it yourself or heard it from somebody who knows it.*

```figure
d (0,0) "…"
c (0.85,0) "2"
b (1.7,0) "1"
a (2.55,0) "0"
d -> c
c -> b
b -> a
caption: Each person heard the rumour from the one with the next number.
```

If there is a witness, all is clear. When person `d` saw it, exactly the persons from 0 to `d` know
it through a finite chain that starts with the witness. The library calls this `Grounded`.
-/

example {d n : ℕ} : Grounded (fun y x => y = x + 1) (· = d) n ↔ n ≤ d :=
  succ_grounded_iff

/-!
Now let the chain go on for ever, and let nobody have seen anything. Does anybody know the rumour?
The rule does not tell. It is obeyed if everybody knows it, since each one heard it from somebody
who knows it. It is also obeyed if nobody knows it. And these are the only two possibilities:
-/

example {knows : ℕ → Prop} :
    Transmits (fun y x => y = x + 1) (fun _ => False) knows ↔
      (∀ n, knows n) ∨ ∀ n, ¬ knows n :=
  succ_transmits_iff

/-!
So each link of the chain can be in order, and it is still open whether anything is passed on. One
has to add that knowledge comes from a witness through finitely many steps. Then, without a witness,
nobody knows it.

If no chain goes back for ever, nothing has to be added. The rule alone then decides every case, and
its answer is the chain that begins with a witness:
-/

example {α : Type} {hears : α → α → Prop} {saw knows : α → Prop}
    (h : WellFounded hears) (rule : Transmits hears saw knows) (x : α) :
    knows x ↔ Grounded hears saw x :=
  rule.iff_grounded (h.apply x)

/-!
Here `hears y x` says that `x` hears it from `y`. The theorems do not say which chains of reasons
in the world end. They say what depends on it.
-/

end GroundingTest.Tour
