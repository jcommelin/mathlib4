/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic

/-!
# Increasing and decreasing filtrations

This file defines `IncFiltration ι α` and `DecFiltration ι α`, the structures of increasing and
decreasing filtrations of a complete lattice `α` indexed by a preorder `ι`.

## Main definitions

* `IncFiltration ι α` : an increasing filtration; `F i` is monotone in `i`, and `F.lt i` stores
  the join `⨆ j < i, F j` as data.
* `DecFiltration ι α` : a decreasing filtration; `F i` is antitone in `i`, and `F.gt i` stores
  the join `⨆ j > i, F j` as data.
* `FunLike` instance for both.
* Basic lemmas: `le_of_le`, `lt_eq`, `le_lt`, `lt_le_self`, `monotone` / `antitone`.

## Notes

The previous step (`lt` / `gt`) is stored as data rather than computed, so that graded pieces of
related filtrations are definitionally equal (not merely isomorphic). See the design doc §1.

### Branch A approach: `insert_to_dual_translation` + `@[to_dual (dont_translate := α)]`

The key insight is that `to_dual` on `IncFiltration ι α` would naively give
`IncFiltration ιᵒᵈ α` (swapping the preorder on `ι`), not `DecFiltration ι α`.
We work around this by:
1. Using `insert_to_dual_translation IncFiltration DecFiltration` to register the structure pairing.
2. Using `insert_to_dual_translation` for each field that differs between the two structures.
3. Using `@[to_dual (dont_translate := α)]` on lemmas so that `to_dual` does not dualize `α`
   (which would incorrectly swap `⨆` with `⨅`).

This generates most `DecFiltration` API from `IncFiltration` lemmas.
Exceptions: `monotone`/`antitone` (different implicit arg conventions for `Monotone`/`Antitone`)
and `coe_mk` (structural fields differ) are written separately.
-/

@[expose] public section

insert_to_dual_translation IncFiltration DecFiltration

to_dual_name_hint Inc Dec, Lt Gt

/-- An increasing filtration with values in `α`, indexed by `ι`.
`lt i` is the join `⨆ j < i, toFun j`, stored as data so that graded pieces of related
filtrations are definitionally equal. -/
structure IncFiltration (ι α : Type*) [Preorder ι] [CompleteLattice α] where
  /-- The underlying function of the filtration. -/
  toFun : ι → α
  /-- Monotonicity: `i ≤ j → F i ≤ F j`. -/
  le_of_le' ⦃i j : ι⦄ : i ≤ j → toFun i ≤ toFun j
  /-- The previous step: the join of all `F j` with `j < i`. -/
  lt : ι → α := fun i ↦ ⨆ (j) (_ : j < i), toFun j
  /-- Proof that `lt` equals the formula `⨆ j < i, F j`. -/
  lt_eq' (i : ι) : lt i = ⨆ (j) (_ : j < i), toFun j := by intros; rfl

/-- A decreasing filtration with values in `α`, indexed by `ι`.
`gt i` is the join `⨆ j > i, toFun j`, stored as data. -/
structure DecFiltration (ι α : Type*) [Preorder ι] [CompleteLattice α] where
  /-- The underlying function of the filtration. -/
  toFun : ι → α
  /-- Antitonicity condition: `j ≤ i → F i ≤ F j`. -/
  le_of_le' ⦃i j : ι⦄ : j ≤ i → toFun i ≤ toFun j
  /-- The next step: the join of all `F j` with `j > i`. -/
  gt : ι → α := fun i ↦ ⨆ (j) (_ : i < j), toFun j
  /-- Proof that `gt` equals the formula `⨆ j > i, F j`. -/
  gt_eq' (i : ι) : gt i = ⨆ (j) (_ : i < j), toFun j := by intros; rfl

/- Register field-level pairings for `to_dual`. -/
insert_to_dual_translation IncFiltration.le_of_le' DecFiltration.le_of_le'
insert_to_dual_translation IncFiltration.lt DecFiltration.gt
insert_to_dual_translation IncFiltration.lt_eq' DecFiltration.gt_eq'

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

instance : FunLike (IncFiltration ι α) ι α where
  coe F := F.toFun
  coe_injective F G h := by
    cases F; cases G
    simp only at h
    subst h
    congr 1
    funext i
    simp [*]

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

instance : FunLike (DecFiltration ι α) ι α where
  coe F := F.toFun
  coe_injective F G h := by
    cases F; cases G
    simp only at h
    subst h
    congr 1
    funext i
    simp [*]

end DecFiltration

/- Register the FunLike instance pairing for `to_dual`. -/
insert_to_dual_translation IncFiltration.instFunLike DecFiltration.instFunLike

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

@[simp]
theorem coe_mk (f : ι → α) (hf : ∀ ⦃i j : ι⦄, i ≤ j → f i ≤ f j) (lt : ι → α)
    (hlt : ∀ i, lt i = ⨆ (j : ι), ⨆ (_ : j < i), f j) (i : ι) :
    (⟨f, hf, lt, hlt⟩ : IncFiltration ι α) i = f i := rfl

/-- `@[to_dual (dont_translate := α) (attr := ext)]` generates `DecFiltration.ext`. -/
@[to_dual (dont_translate := α) (attr := ext)]
theorem ext {F G : IncFiltration ι α} (h : ∀ i, F i = G i) : F = G :=
  DFunLike.ext F G h

/-- Monotonicity: `i ≤ j → F i ≤ F j`. -/
@[to_dual (dont_translate := α)]
theorem le_of_le (F : IncFiltration ι α) ⦃i j : ι⦄ (h : i ≤ j) : F i ≤ F j :=
  F.le_of_le' h

/-- `F.lt i` equals the join of all `F j` with `j < i`. -/
@[to_dual (dont_translate := α) (attr := simp)]
theorem lt_eq (F : IncFiltration ι α) (i : ι) :
    F.lt i = ⨆ (j) (_ : j < i), F j :=
  F.lt_eq' i

/-- `F.lt i` is at most `F i`. -/
@[to_dual (dont_translate := α)]
theorem lt_le_self (F : IncFiltration ι α) (i : ι) : F.lt i ≤ F i := by
  rw [F.lt_eq']
  exact iSup_le fun j => iSup_le fun hj => F.le_of_le' (le_of_lt hj)

/-- For any `j < i`, `F j ≤ F.lt i`. -/
@[to_dual (dont_translate := α)]
theorem le_lt (F : IncFiltration ι α) {i j : ι} (h : j < i) : F j ≤ F.lt i := by
  rw [F.lt_eq']
  exact le_iSup_of_le j (le_iSup_of_le h le_rfl)

/-- `F` is monotone as a function `ι → α`.
Note: `Monotone` does not translate to `Antitone` via `@[to_dual]` due to implicit argument
conventions; `DecFiltration.antitone` is stated separately. -/
theorem monotone (F : IncFiltration ι α) : Monotone (F : ι → α) :=
  fun _ _ h => F.le_of_le h

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

@[simp]
theorem coe_mk (f : ι → α) (hf : ∀ ⦃i j : ι⦄, j ≤ i → f i ≤ f j) (gt : ι → α)
    (hgt : ∀ i, gt i = ⨆ (j : ι), ⨆ (_ : i < j), f j) (i : ι) :
    (⟨f, hf, gt, hgt⟩ : DecFiltration ι α) i = f i := rfl

/-- `F` is antitone as a function `ι → α`. -/
theorem antitone (F : DecFiltration ι α) : Antitone (F : ι → α) :=
  fun _ _ h => F.le_of_le h

end DecFiltration

end
