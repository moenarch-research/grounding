/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import Grounding
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-! Exhaustive checks: transmission along all relations on three things, and the pure logic of
ground with two atoms, where a program finds everything that can be derived. -/

namespace GroundingTest.Exhaustive

open Grounding PureLogic

/-! ### Transmission -/

section Regress

variable {n : ℕ}

/-- The relation on `n` things whose table is the binary number `m`. -/
def rel (n m : ℕ) (y x : Fin n) : Prop := m.testBit (n * y + x) = true

instance (m : ℕ) : DecidableRel (rel n m) := fun _ _ => inferInstanceAs (Decidable (_ = true))

variable (r : Fin n → Fin n → Prop) [DecidableRel r]

/-- One step of the operator `transmission`, on finite sets. -/
def next (base S : Finset (Fin n)) : Finset (Fin n) := {x | x ∈ base ∨ ∃ y, r y x ∧ y ∈ S}

theorem coe_next (base S : Finset (Fin n)) :
    (next r base S : Set (Fin n)) = transmission r (· ∈ base) S := by
  ext x
  change x ∈ next r base S ↔ x ∈ base ∨ ∃ y, r y x ∧ y ∈ S
  simp [next]

instance (base S : Finset (Fin n)) : Decidable (Transmits r (· ∈ base) (· ∈ S)) := by
  unfold Transmits; infer_instance

/-- The things that a walk of at most `n` steps along `r` reaches from `x`. -/
def reach (x : Fin n) : Finset (Fin n) :=
  (fun S => S ∪ Finset.univ.filter fun z => ∃ y ∈ S, r y z)^[n] {x}

/-- The things that lie on a cycle. -/
def onCycle : Finset (Fin n) := {x | ∃ y, r x y ∧ x ∈ reach r y}

/-- What can be said about the assignments that follow the local rule, by walks alone. The operator
of the rule, applied `n` times to nothing, gives the least of them, and it consists of what a walk
reaches from the base. Applied `n` times to everything it gives the greatest one, and it has in
addition what a walk reaches from a cycle. -/
def WalksAgree (base : Finset (Fin n)) : Prop :=
  let least := (next r base)^[n] ∅
  let greatest := (next r base)^[n] Finset.univ
  Transmits r (· ∈ base) (· ∈ least) ∧ Transmits r (· ∈ base) (· ∈ greatest) ∧
  (∀ S : Finset (Fin n), Transmits r (· ∈ base) (· ∈ S) → least ⊆ S ∧ S ⊆ greatest) ∧
  least = base.biUnion (reach r) ∧ greatest = (base ∪ onCycle r).biUnion (reach r)

instance (base : Finset (Fin n)) : Decidable (WalksAgree r base) := by
  unfold WalksAgree; infer_instance

/-- All 16 relations on two things, with all bases. -/
example : ∀ m < 16, ∀ base, WalksAgree (rel 2 m) base := by decide +kernel

-- All 512 relations on three things, with all bases.
#guard (List.range 512).all fun m => decide (∀ base, WalksAgree (rel 3 m) base)

variable {r}

/-- So `Grounded` is what a walk reaches from the base, and the fixed points of `transmission` are
the two sets above. -/
theorem WalksAgree.spec {base : Finset (Fin n)} (h : WalksAgree r base) :
    {x | Grounded r (· ∈ base) x} = base.biUnion (reach r) ∧
    (transmission r (· ∈ base)).lfp = base.biUnion (reach r) ∧
    (transmission r (· ∈ base)).gfp = (base ∪ onCycle r).biUnion (reach r) := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have hmem {F : Set (Fin n)} (hF : transmission r (· ∈ base) F = F) :
      Transmits r (· ∈ base) (· ∈ F.toFinset) := by
    simpa using transmits_iff_isFixedPt.mpr hF
  have hl : (transmission r (· ∈ base)).lfp = base.biUnion (reach r) := by
    rw [← h₄]
    refine le_antisymm (OrderHom.lfp_le_fixed _ (transmits_iff_isFixedPt.mp h₁)) ?_
    simpa [Finset.subset_iff, Set.subset_def] using (h₃ _ (hmem (OrderHom.map_lfp _))).1
  refine ⟨setOf_grounded_eq_lfp.trans hl, hl, ?_⟩
  rw [← h₅]
  refine le_antisymm ?_ (OrderHom.le_gfp _ (transmits_iff_isFixedPt.mp h₂).ge)
  simpa [Finset.subset_iff, Set.subset_def] using (h₃ _ (hmem (OrderHom.map_gfp _))).2

example (m : ℕ) (hm : m < 16) (base : Finset (Fin 2)) (x : Fin 2) :
    Grounded (rel 2 m) (· ∈ base) x ↔ ∃ s ∈ base, x ∈ reach (rel 2 m) s := by
  have h : ∀ m < 16, ∀ base, WalksAgree (rel 2 m) base := by decide +kernel
  simpa using Set.ext_iff.mp (h m hm base).spec.1 x

/-- The local rule has exactly one solution for every base iff there is no cycle. -/
def UniqueIffNoCycle (r : Fin n → Fin n → Prop) [DecidableRel r] : Prop :=
  (∀ base : Finset (Fin n), (Finset.univ.filter fun S : Finset (Fin n) =>
    Transmits r (· ∈ base) (· ∈ S)).card = 1) ↔
    onCycle r = ∅

instance (r : Fin n → Fin n → Prop) [DecidableRel r] : Decidable (UniqueIffNoCycle r) := by
  unfold UniqueIffNoCycle; infer_instance

example : ∀ m < 16, UniqueIffNoCycle (rel 2 m) := by decide +kernel

#guard (List.range 512).all fun m => decide (UniqueIffNoCycle (rel 3 m))

end Regress

/-! ### Everything that can be derived -/

section PureLogic

variable {n : ℕ}

/-- The sequents with `n` atoms, with finite sets instead of sets. -/
inductive Seq (n : ℕ)
  /-- `Δ ≤ C` -/
  | weakFull (Δ : Finset (Fin n)) (C : Fin n)
  /-- `A ≼ C` -/
  | weakPartial (A C : Fin n)
  /-- `Δ < C` -/
  | strictFull (Δ : Finset (Fin n)) (C : Fin n)
  /-- `A ≺ C` -/
  | strictPartial (A C : Fin n)
  deriving DecidableEq

namespace Seq

/-- The sequent of the library. -/
def toSequent : Seq n → Sequent (Fin n)
  | weakFull Δ C => .weakFull Δ C
  | weakPartial A C => .weakPartial A C
  | strictFull Δ C => .strictFull Δ C
  | strictPartial A C => .strictPartial A C

/-- All sequents with `n` atoms. -/
def all (n : ℕ) : List (Seq n) :=
  let atoms := List.finRange n
  let sets := atoms.sublists.map List.toFinset
  sets.flatMap (fun Δ => atoms.flatMap fun C => [weakFull Δ C, strictFull Δ C]) ++
    atoms.flatMap fun A => atoms.flatMap fun C => [weakPartial A C, strictPartial A C]

theorem mem_all (s : Seq n) : s ∈ all n := by
  have hΔ (Δ : Finset (Fin n)) : ∃ l : List (Fin n), l.Sublist (List.finRange n) ∧
      l.toFinset = Δ :=
    ⟨(List.finRange n).filter (· ∈ Δ), List.filter_sublist, by ext; simp⟩
  cases s <;> simp [all, hΔ]

/-- One application of a rule to the sequents in `T`. In place of cuts with families there are two
rules: weak grounds of the same atom can be put together, and each member of a weak ground can be
replaced by a weak ground of it. -/
def Step (T : List (Seq n)) (s : Seq n) : Prop :=
  (∃ A, strictPartial A A ∈ T) ∨
  match s with
  | weakFull Δ C => Δ = {C} ∨ strictFull Δ C ∈ T ∨
      (∃ Δ₁, weakFull Δ₁ C ∈ T ∧ ∃ Δ₂, weakFull Δ₂ C ∈ T ∧ Δ₁ ∪ Δ₂ = Δ) ∨
      ∃ D, weakFull D C ∈ T ∧ ∃ e : Fin n → Finset (Fin n),
        D.biUnion e = Δ ∧ ∀ A ∈ D, weakFull (e A) A ∈ T
  | weakPartial A C => strictPartial A C ∈ T ∨ (∃ Δ, A ∈ Δ ∧ weakFull Δ C ∈ T) ∨
      ∃ B, weakPartial A B ∈ T ∧ weakPartial B C ∈ T
  | strictFull Δ C => weakFull Δ C ∈ T ∧ ∀ A ∈ Δ, strictPartial A C ∈ T
  | strictPartial A C => (∃ Δ, A ∈ Δ ∧ strictFull Δ C ∈ T) ∨
      (∃ B, weakPartial A B ∈ T ∧ strictPartial B C ∈ T) ∨
      ∃ B, strictPartial A B ∈ T ∧ weakPartial B C ∈ T

instance (T : List (Seq n)) : (s : Seq n) → Decidable (Step T s)
  | weakFull .. | weakPartial .. | strictFull .. | strictPartial .. => by
    unfold Step; infer_instance

/-- All rules are applied to `T` until nothing new is found, at most `k` times. -/
def close : ℕ → List (Seq n) → List (Seq n)
  | 0, T => T
  | k + 1, T =>
    let T' := (all n).filter fun s => s ∈ T ∨ Step T s
    if T'.length = T.length then T' else close k T'

/-- The sequents that can be derived from `T`. -/
def derivable (T : List (Seq n)) : List (Seq n) := close (all n).length T

/-- `T` contains whatever the rules give. -/
def Closed (T : List (Seq n)) : Prop := ∀ s ∈ all n, Step T s → s ∈ T

instance (T : List (Seq n)) : Decidable (Closed T) := by unfold Closed; infer_instance

/-- The assumptions as a set of sequents of the library. -/
def toSet (T : List (Seq n)) : Set (Sequent (Fin n)) := {s | ∃ t ∈ T, t.toSequent = s}

theorem Step.derivable {S : Set (Sequent (Fin n))} {T : List (Seq n)}
    (hT : ∀ t ∈ T, Derivable S t.toSequent) {s : Seq n} (h : Step T s) :
    Derivable S s.toSequent := by
  rcases h with ⟨A, h⟩ | h
  · exact .nonCircularity _ (hT _ h)
  cases s with
  | weakFull Δ C =>
    rcases h with rfl | h | ⟨Δ₁, h₁, Δ₂, h₂, rfl⟩ | ⟨D, hD, e, rfl, he⟩
    · simpa [toSequent] using Derivable.identity C
    · exact .subsumptionStrictFull (hT _ h)
    · have h₁ : Derivable S (.weakFull Δ₁ C) := hT _ h₁
      have h₂ : Derivable S (.weakFull Δ₂ C) := hT _ h₂
      have := amalgamateWeak (S := S) (C := C) (Δ := fun b : Bool => cond b (Δ₁ : Set _) Δ₂)
        (by rintro (_ | _) <;> assumption)
      rw [← Set.union_eq_iUnion] at this
      simpa [toSequent] using this
    · have hD : Derivable S (.weakFull D C) := hT _ hD
      have he (A : D) : Derivable S (.weakFull (e A.1) A.1) := hT _ (he A.1 A.2)
      have := Derivable.cut (S := S) (C := C) (fun A : D => A.1) (fun A => (e A.1 : Set _)) he
        (by simpa using hD)
      simpa [toSequent, Set.iUnion_subtype] using this
  | weakPartial A C =>
    rcases h with h | ⟨Δ, hA, h⟩ | ⟨B, h₁, h₂⟩
    · exact .subsumptionStrictPartial (hT _ h)
    · exact .subsumptionWeakFullPartial (hT _ h) hA
    · exact .transWeakWeak (hT _ h₁) (hT _ h₂)
  | strictFull Δ C => exact .reverseSubsumption (hT _ h.1) fun A hA => hT _ (h.2 A hA)
  | strictPartial A C =>
    rcases h with ⟨Δ, hA, h⟩ | ⟨B, h₁, h₂⟩ | ⟨B, h₁, h₂⟩
    · exact .subsumptionStrictFullPartial (hT _ h) hA
    · exact .transWeakStrict (hT _ h₁) (hT _ h₂)
    · exact .transStrictWeak (hT _ h₁) (hT _ h₂)

theorem derivable_of_mem_close {S : Set (Sequent (Fin n))} (k : ℕ) {T : List (Seq n)}
    (hT : ∀ t ∈ T, Derivable S t.toSequent) : ∀ t ∈ close k T, Derivable S t.toSequent := by
  induction k generalizing T with
  | zero => exact hT
  | succ k ih =>
    have h : ∀ t ∈ (all n).filter fun s => s ∈ T ∨ Step T s, Derivable S t.toSequent := by
      intro t ht
      rcases of_decide_eq_true (List.mem_filter.mp ht).2 with h | h
      · exact hT t h
      · exact h.derivable hT
    unfold close
    dsimp only
    split_ifs
    · exact h
    · exact ih h

theorem subset_close (k : ℕ) {T : List (Seq n)} : ∀ t ∈ T, t ∈ close k T := by
  induction k generalizing T with
  | zero => exact fun _ => id
  | succ k ih =>
    intro t ht
    have h : t ∈ (all n).filter fun s => s ∈ T ∨ Step T s :=
      List.mem_filter.mpr ⟨mem_all t, decide_eq_true (.inl ht)⟩
    unfold close
    dsimp only
    split_ifs
    · exact h
    · exact ih t h

/-- A closed list contains whatever can be derived from it. The cut with a family is made of the
two finite rules. -/
theorem Closed.mem_of_derivable {T : List (Seq n)} (hT : Closed T) {s : Sequent (Fin n)}
    (h : Derivable (toSet T) s) : ∃ t ∈ T, t.toSequent = s := by
  classical
  have step {s : Seq n} (h : Step T s) : s ∈ T := hT s (mem_all s) h
  have wf {Δ : Set (Fin n)} {C : Fin n} (h : ∃ t ∈ T, t.toSequent = .weakFull Δ C) :
      weakFull Δ.toFinset C ∈ T := by
    obtain ⟨t, ht, e⟩ := h
    cases t <;> cases e
    simpa using ht
  have sf {Δ : Set (Fin n)} {C : Fin n} (h : ∃ t ∈ T, t.toSequent = .strictFull Δ C) :
      strictFull Δ.toFinset C ∈ T := by
    obtain ⟨t, ht, e⟩ := h
    cases t <;> cases e
    simpa using ht
  have wp {A C : Fin n} (h : ∃ t ∈ T, t.toSequent = .weakPartial A C) : weakPartial A C ∈ T := by
    obtain ⟨t, ht, e⟩ := h
    cases t <;> cases e
    exact ht
  have sp {A C : Fin n} (h : ∃ t ∈ T, t.toSequent = .strictPartial A C) :
      strictPartial A C ∈ T := by
    obtain ⟨t, ht, e⟩ := h
    cases t <;> cases e
    exact ht
  induction h with
  | assumption h => exact h
  | @subsumptionStrictFull Δ C _ ih =>
    exact ⟨weakFull Δ.toFinset C, step (.inr (.inr (.inl (sf ih)))), by simp [toSequent]⟩
  | @subsumptionStrictPartial A C _ ih =>
    exact ⟨weakPartial A C, step (.inr (.inl (sp ih))), rfl⟩
  | @subsumptionStrictFullPartial _ A C _ hA ih =>
    exact ⟨strictPartial A C, step (.inr (.inl ⟨_, Set.mem_toFinset.mpr hA, sf ih⟩)), rfl⟩
  | @subsumptionWeakFullPartial _ A C _ hA ih =>
    exact ⟨weakPartial A C, step (.inr (.inr (.inl ⟨_, Set.mem_toFinset.mpr hA, wf ih⟩))), rfl⟩
  | @cut ι A Δ C _ _ ih ihC =>
    have amalgam (a : Fin n) (F : Finset (Finset (Fin n))) (hF : F.Nonempty) :
        (∀ D ∈ F, weakFull D a ∈ T) → weakFull (F.biUnion id) a ∈ T := by
      induction hF using Finset.Nonempty.cons_induction with
      | singleton D => simp
      | cons D F hD _ ihF =>
        intro h
        rw [Finset.cons_eq_insert, Finset.biUnion_insert]
        exact step (.inr (.inr (.inr (.inl ⟨D, h D (by simp), _,
          ihF fun E hE => h E (by simp [hE]), rfl⟩))))
    let e (a : Fin n) : Finset (Fin n) := (⋃ i, ⋃ _ : A i = a, Δ i).toFinset
    refine ⟨weakFull ((Set.range A).toFinset.biUnion e) C,
      step (.inr (.inr (.inr (.inr ⟨_, wf ihC, e, rfl, fun a ha => ?_⟩)))), ?_⟩
    · obtain ⟨i, rfl⟩ := Set.mem_toFinset.mp ha
      have := amalgam (A i) {D | ∃ j, A j = A i ∧ (Δ j).toFinset = D}
        ⟨_, by simpa using ⟨i, rfl, rfl⟩⟩
        (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rintro _ ⟨j, hj, rfl⟩
          exact hj ▸ wf (ih j))
      convert this
      ext x
      simp [e]
    · simp only [toSequent, e]
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Set.mem_toFinset, Set.mem_range, exists_exists_eq_and,
        Finset.mem_coe, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i, rfl, h⟩⟩
  | @transWeakWeak A _ C _ _ ih₁ ih₂ =>
    exact ⟨weakPartial A C, step (.inr (.inr (.inr ⟨_, wp ih₁, wp ih₂⟩))), rfl⟩
  | @transWeakStrict A _ C _ _ ih₁ ih₂ =>
    exact ⟨strictPartial A C, step (.inr (.inr (.inl ⟨_, wp ih₁, sp ih₂⟩))), rfl⟩
  | @transStrictWeak A _ C _ _ ih₁ ih₂ =>
    exact ⟨strictPartial A C, step (.inr (.inr (.inr ⟨_, sp ih₁, wp ih₂⟩))), rfl⟩
  | identity C => exact ⟨weakFull {C} C, step (.inr (.inl rfl)), by simp [toSequent]⟩
  | nonCircularity s _ ih =>
    have all (t : Seq n) : t ∈ T := step (.inl ⟨_, sp ih⟩)
    cases s with
    | weakFull Δ C => exact ⟨_, all (weakFull Δ.toFinset C), by simp [toSequent]⟩
    | strictFull Δ C => exact ⟨_, all (strictFull Δ.toFinset C), by simp [toSequent]⟩
    | weakPartial A C => exact ⟨_, all (weakPartial A C), rfl⟩
    | strictPartial A C => exact ⟨_, all (strictPartial A C), rfl⟩
  | @reverseSubsumption Δ C _ _ ih ihA =>
    exact ⟨strictFull Δ.toFinset C,
      step (.inr ⟨wf ih, fun A hA => sp (ihA A (Set.mem_toFinset.mp hA))⟩),
      by simp [toSequent]⟩

theorem toSequent_injective : Function.Injective (toSequent (n := n)) := by
  intro s t h
  cases s <;> cases t <;> simp_all [toSequent]

/-- The program is correct: if its result is closed, it lists exactly what can be derived. -/
theorem mem_derivable_iff {T : List (Seq n)} (hT : Closed (derivable T)) {s : Seq n} :
    s ∈ derivable T ↔ Derivable (toSet T) s.toSequent := by
  refine ⟨derivable_of_mem_close _
    (fun t ht => .assumption (show t.toSequent ∈ toSet T from ⟨t, ht, rfl⟩)) s, fun h => ?_⟩
  have mono : ∀ {s}, Derivable (toSet T) s → Derivable (toSet (derivable T)) s := by
    intro s h
    induction h with
    | assumption h =>
      obtain ⟨t, ht, rfl⟩ := h
      exact .assumption ⟨t, subset_close _ t ht, rfl⟩
    | subsumptionStrictFull _ ih => exact .subsumptionStrictFull ih
    | subsumptionStrictPartial _ ih => exact .subsumptionStrictPartial ih
    | subsumptionStrictFullPartial _ hA ih => exact .subsumptionStrictFullPartial ih hA
    | subsumptionWeakFullPartial _ hA ih => exact .subsumptionWeakFullPartial ih hA
    | cut A Δ _ _ ih ihC => exact .cut A Δ ih ihC
    | transWeakWeak _ _ ih₁ ih₂ => exact .transWeakWeak ih₁ ih₂
    | transWeakStrict _ _ ih₁ ih₂ => exact .transWeakStrict ih₁ ih₂
    | transStrictWeak _ _ ih₁ ih₂ => exact .transStrictWeak ih₁ ih₂
    | identity C => exact .identity C
    | nonCircularity s _ ih => exact .nonCircularity s ih
    | reverseSubsumption _ _ ih ihA => exact .reverseSubsumption ih ihA
  obtain ⟨t, ht, e⟩ := hT.mem_of_derivable (mono h)
  exact toSequent_injective e ▸ ht

/-- Consistency in the sense of the library: the program leaves out some sequent. -/
theorem consistent_iff {T : List (Seq n)} (hT : Closed (derivable T)) :
    Consistent (toSet T) ↔ ∃ s ∈ all n, s ∉ derivable T := by
  classical
  have surj : ∀ s : Sequent (Fin n), ∃ t : Seq n, t.toSequent = s
    | .weakFull Δ C => ⟨weakFull Δ.toFinset C, by simp [toSequent]⟩
    | .weakPartial A C => ⟨weakPartial A C, rfl⟩
    | .strictFull Δ C => ⟨strictFull Δ.toFinset C, by simp [toSequent]⟩
    | .strictPartial A C => ⟨strictPartial A C, rfl⟩
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := surj s
    exact ⟨t, mem_all t, (mem_derivable_iff hT).not.mpr hs⟩
  · exact fun ⟨s, _, hs⟩ => ⟨_, (mem_derivable_iff hT).not.mp hs⟩

instance (rank : Fin n → Fin n) : (s : Seq n) → Decidable (HoldsAtRank rank s.toSequent)
  | weakFull Δ C => inferInstanceAs (Decidable (∀ A ∈ Δ, rank A ≤ rank C))
  | weakPartial A C => inferInstanceAs (Decidable (rank A ≤ rank C))
  | strictFull Δ C => inferInstanceAs (Decidable (∀ A ∈ Δ, rank A < rank C))
  | strictPartial A C => inferInstanceAs (Decidable (rank A < rank C))

/-- The ranks at which all assumptions hold. -/
def ranks (T : List (Seq n)) : Finset (Fin n → Fin n) :=
  {rank | ∀ s ∈ T, HoldsAtRank rank s.toSequent}

/-- The program answers correctly, and its answer agrees with the ranks: the assumptions are
consistent iff they hold at some rank, and then a partial ground can be derived iff it holds at all
of these ranks. For full grounds only one direction is true. -/
def RanksAgree (T : List (Seq n)) : Prop :=
  let D := derivable T
  Closed D ∧ ((∃ s ∈ all n, s ∉ D) ↔ (ranks T).Nonempty) ∧
  (∀ A C, weakPartial A C ∈ D ↔ ∀ rank ∈ ranks T, rank A ≤ rank C) ∧
  (∀ A C, strictPartial A C ∈ D ↔ ∀ rank ∈ ranks T, rank A < rank C) ∧
  ∀ s ∈ D, ∀ rank ∈ ranks T, HoldsAtRank rank s.toSequent

instance (T : List (Seq n)) : Decidable (RanksAgree T) := by unfold RanksAgree; infer_instance

-- All sets of at most two of the 24 sequents with two atoms.
#guard (all 2).length = 24
#guard (all 2).all fun s => (all 2).all fun t => decide (RanksAgree [s, t])
#guard decide (RanksAgree ([] : List (Seq 2)))

/-- Nothing but identity can be derived without assumptions. -/
example : derivable ([] : List (Seq 2)) =
    [weakFull {0} 0, weakFull {1} 1, weakPartial 0 0, weakPartial 1 1] := by decide +kernel

/-- What follows from `{0} < 1`: also `{0, 1} ≤ 1`, by amalgamation with `1 ≤ 1`, but not
`{0, 1} < 1`, and nothing about grounds of `0`. -/
example : ∀ s ∈ all 2, s ∈ derivable [strictFull {0} 1] ↔
    s ∈ [weakFull {0} 0, weakFull {1} 1, weakFull {0} 1, strictFull {0} 1, weakFull {0, 1} 1,
      weakPartial 0 0, weakPartial 0 1, strictPartial 0 1, weakPartial 1 1] := by decide +kernel

/-- What can be grounded in nothing: from `∅ < 0` the only new weak ground is `∅ ≤ 0`, and `0` has
no partial ground besides itself. -/
example : ∀ s ∈ all 2, s ∈ derivable [strictFull ∅ 0] ↔
    s ∈ [weakFull {0} 0, weakFull {1} 1, weakFull ∅ 0, strictFull ∅ 0,
      weakPartial 0 0, weakPartial 1 1] := by decide +kernel

/-- Partial grounds do not add up to a full ground: from `0 ≺ 1` no full ground of `1` follows
except `1 ≤ 1`. -/
example : ∀ s ∈ all 2, s ∈ derivable [strictPartial 0 1] ↔
    s ∈ [weakFull {0} 0, weakFull {1} 1, weakPartial 0 0, weakPartial 1 1, weakPartial 0 1,
      strictPartial 0 1] := by decide +kernel

/-- A conjunction with its two conjuncts as full ground, taken together. -/
def conjunction : List (Seq 3) := [strictFull {0, 1} 2]

-- Each conjunct is a strict partial ground, but neither is a full ground, not even a weak one. The
-- full grounds of the conjunction are the conjuncts, with or without the conjunction itself.
#guard decide (Closed (derivable conjunction))
#guard (derivable conjunction).toFinset = {weakFull {0} 0, weakFull {1} 1, weakFull {2} 2,
  weakFull {0, 1} 2, weakFull {0, 1, 2} 2, strictFull {0, 1} 2, weakPartial 0 0, weakPartial 1 1,
  weakPartial 2 2, weakPartial 0 2, weakPartial 1 2, strictPartial 0 2, strictPartial 1 2}

end Seq

end PureLogic

end GroundingTest.Exhaustive
