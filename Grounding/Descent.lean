/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

/-!
# Descent along an accessible relation

`r z y` says that `z` is a predecessor of `y`, for example something that grounds, causes or
explains it. The lemmas here walk down from an accessible element until a stopping condition holds,
or refute a property that every bearer passes on to a predecessor.

This file imports nothing, and its lemmas use no axioms. Where a case split is needed, it is a
hypothesis.
-/

@[expose] public section

namespace Grounding

universe u v

variable {α : Sort u} {r : α → α → Prop} {P : α → Prop} {x : α}

/-! ### Properties passed on to a predecessor -/

/-- If no bearer of `P` lacks a predecessor that bears `P`, then no accessible element bears `P`. -/
theorem acc_not_of_not_not_step (hx : Acc r x) (step : ∀ y, P y → ¬ ¬ ∃ z, r z y ∧ P z) :
    ¬ P x := by
  induction hx with
  | intro x _ ih => exact fun hp => step x hp fun ⟨z, hz, hpz⟩ => ih z hz hpz

/-- If every bearer of `P` has a predecessor that bears `P`, then no accessible element
bears `P`. -/
theorem acc_not_of_step (hx : Acc r x) (step : ∀ y, P y → ∃ z, r z y ∧ P z) : ¬ P x :=
  acc_not_of_not_not_step hx fun y hy hn => hn (step y hy)

/-! ### Walking down to an element that stops -/

/-- If every bearer of `P` stops or has a predecessor that bears `P`, then some bearer of `P`
stops. To keep the chain back to the start, put it into `P`. -/
theorem acc_descend {Stop : α → Prop} (hx : Acc r x)
    (step : ∀ y, P y → Stop y ∨ ∃ z, r z y ∧ P z) (hp : P x) : ∃ n, P n ∧ Stop n := by
  induction hx with
  | intro x _ ih =>
    rcases step x hp with hs | ⟨z, hz, hpz⟩
    · exact ⟨x, hp, hs⟩
    · exact ih z hz hpz

/-- If every bearer of `P` has a predecessor that stops or bears `P`, then a nonempty chain leads
from some stopping element to the start. -/
theorem acc_exists_transGen {Stop : α → Prop} (hx : Acc r x)
    (step : ∀ y, P y → ∃ z, r z y ∧ (Stop z ∨ P z)) (hp : P x) :
    ∃ n, Stop n ∧ Relation.TransGen r n x := by
  induction hx with
  | intro x _ ih =>
    obtain ⟨z, hz, hs | hpz⟩ := step x hp
    · exact ⟨z, hs, .single hz⟩
    · obtain ⟨n, hn, hnz⟩ := ih z hz hpz
      exact ⟨n, hn, .tail hnz hz⟩

/-- Below an accessible bearer of `P` there is a bearer of `P` without a predecessor that bears
`P`, if for each bearer it is decided whether it has one. -/
theorem acc_exists_minimal (hx : Acc r x)
    (em : ∀ y, P y → (∃ z, r z y ∧ P z) ∨ ¬ ∃ z, r z y ∧ P z) (hp : P x) :
    ∃ n, P n ∧ ∀ z, r z n → ¬ P z :=
  acc_descend hx (fun y hy => (em y hy).symm.imp_left fun h z hz hpz => h ⟨z, hz, hpz⟩) hp

/-! ### Transfer -/

/-- Accessibility pulls back along a map that preserves the relation. -/
theorem acc_of_map {β : Sort v} {s : β → β → Prop} (f : α → β)
    (hf : ∀ y x, r y x → s (f y) (f x)) (h : Acc s (f x)) : Acc r x :=
  Subrelation.accessible (fun {y x} h => hf y x h) (InvImage.accessible f h)

/-- Let `Q` be closed under `s`-predecessors, and let these be `r`-predecessors. Then accessibility
for `r` restricted to `Q` gives accessibility for `s`. -/
theorem acc_of_subtype {Q : α → Prop} {s : α → α → Prop}
    (hs : ∀ y x, Q x → s y x → Q y ∧ r y x) (a : {x // Q x})
    (h : Acc (fun a b : {x // Q x} => r a.1 b.1) a) : Acc s a.1 := by
  induction h with
  | intro a _ ih =>
    refine Acc.intro a.1 fun y hy => ?_
    obtain ⟨hq, hr⟩ := hs y a.1 a.2 hy
    exact ih ⟨y, hq⟩ hr

/-! ### Cycles -/

/-- An accessible element lies on no cycle. -/
theorem acc_not_transGen_self (hx : Acc r x) : ¬ Relation.TransGen r x x := by
  induction hx with
  | intro x _ ih =>
    intro h
    cases h with
    | single h => exact ih x h (.single h)
    | tail hxy hyx => exact ih _ hyx (.trans (.single hyx) hxy)

end Grounding
