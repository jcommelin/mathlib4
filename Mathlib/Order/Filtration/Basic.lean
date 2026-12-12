/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Filtration.Bounded

/-!
# Basic constructions on filtrations

This file defines the `shift`, `const`, and `reindex` constructions on `IncFiltration`
and `DecFiltration`.

## Main definitions

* `IncFiltration.shift F n` : the filtration with steps `F (i + n)`, storing `F.lt (i + n)`
  as the `lt` field so that `(F.shift n).gr i = F.gr (i + n)` is a definitional equality.
* `DecFiltration.shift F n` : the analogous construction for decreasing filtrations, storing
  `F.gt (i + n)`. Both `shift` variants are hand-written (the `to_dual` engine cannot
  auto-generate `lt` / `gt` bodies that reference `F.lt` / `F.gt` from the dual structure).
* `IncFiltration.const a` : the constant filtration with every step equal to `a`.
* `IncFiltration.reindex F e` : reindex a filtration along an order isomorphism.
* `IncFiltration.ofGrading G` : build a filtration from an indexed family `G`.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace DecFiltration

section Shift

variable {ι : Type*} [AddCommGroup ι] [PartialOrder ι] [IsOrderedAddMonoid ι]
variable {α : Type*} [CompleteLattice α]

/-- Shift a decreasing filtration by `n`: the new filtration has steps `F (i + n)`.
Stores `F.gt (i + n)` as the `gt` field so that `(F.shift n).gr i = F.gr (i + n)`
is a definitional equality. -/
def shift (F : DecFiltration ι α) (n : ι) : DecFiltration ι α where
  toFun i := F (i + n)
  le_of_le' _ _ h := F.le_of_le' (add_le_add_left h n)
  gt i := F.gt (i + n)
  gt_eq' i := by
    rw [F.gt_eq]
    apply le_antisymm
    · apply iSup_le; intro j; apply iSup_le; intro hj
      -- hj : i + n < j; let k = j - n; then k + n = j and i < k
      refine le_iSup₂_of_le (j - n) ?_ ?_
      · have : i + n < j - n + n := by rwa [sub_add_cancel]
        exact (add_lt_add_iff_right n).mp this
      · simp [sub_add_cancel]
    · apply iSup_le; intro k; apply iSup_le; intro hk
      exact le_iSup₂_of_le (k + n) ((add_lt_add_iff_right n).mpr hk) le_rfl

@[simp]
theorem shift_apply (F : DecFiltration ι α) (n i : ι) : F.shift n i = F (i + n) := rfl

/-- The `gt` field of `F.shift n` at `i` equals `F.gt (i + n)`. -/
@[simp]
theorem shift_gt (F : DecFiltration ι α) (n i : ι) : (F.shift n).gt i = F.gt (i + n) := rfl

end Shift

end DecFiltration

namespace IncFiltration

section Shift

variable {ι : Type*} [AddCommGroup ι] [PartialOrder ι] [IsOrderedAddMonoid ι]
variable {α : Type*} [CompleteLattice α]

/-- Shift an increasing filtration by `n`: the new filtration has steps `F (i + n)`.
Stores `F.lt (i + n)` as the `lt` field so that `(F.shift n).gr i = F.gr (i + n)`
is a definitional equality. -/
def shift (F : IncFiltration ι α) (n : ι) : IncFiltration ι α where
  toFun i := F (i + n)
  le_of_le' _ _ h := F.le_of_le' (add_le_add_left h n)
  lt i := F.lt (i + n)
  lt_eq' i := by
    rw [F.lt_eq]
    apply le_antisymm
    · apply iSup_le; intro j; apply iSup_le; intro hj
      -- j < i + n; let k = j - n; then k + n = j and k < i
      refine le_iSup₂_of_le (j - n) ?_ ?_
      · have : j - n + n < i + n := by rwa [sub_add_cancel]
        exact (add_lt_add_iff_right n).mp this
      · simp [sub_add_cancel]
    · apply iSup_le; intro k; apply iSup_le; intro hk
      exact le_iSup₂_of_le (k + n) ((add_lt_add_iff_right n).mpr hk) le_rfl

@[simp]
theorem shift_apply (F : IncFiltration ι α) (n i : ι) : F.shift n i = F (i + n) := rfl

/-- The `lt` field of `F.shift n` at `i` equals `F.lt (i + n)`. -/
@[simp]
theorem shift_lt (F : IncFiltration ι α) (n i : ι) : (F.shift n).lt i = F.lt (i + n) := rfl

end Shift

section Basic

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- Constant filtration with every step equal to `a`. Requires `[NoMinOrder ι]` so the
previous step `lt i` is also `a`. -/
def const [NoMinOrder ι] (a : α) : IncFiltration ι α where
  toFun _ := a
  le_of_le' _ _ _ := le_rfl
  lt _ := a
  lt_eq' i := by
    -- `lt` is stored as the constant `a`; the goal unfolds to `a = ⨆ j < i, a`.
    show a = ⨆ j, ⨆ (_ : j < i), a
    obtain ⟨j, hj⟩ := exists_lt i
    exact (le_iSup₂_of_le j hj (le_refl a)).antisymm (iSup₂_le fun _ _ => le_refl a)

/-- Reindex a filtration along an order isomorphism. -/
def reindex (F : IncFiltration ι α) {κ : Type*} [Preorder κ] (e : κ ≃o ι) :
    IncFiltration κ α where
  toFun k := F (e k)
  le_of_le' _ _ h := F.le_of_le (e.monotone h)
  lt k := F.lt (e k)
  lt_eq' k := by
    rw [F.lt_eq]
    apply le_antisymm
    · apply iSup_le; intro j; apply iSup_le; intro hj
      -- hj : j < e k; want F j ≤ ⨆ l < k, F (e l)
      -- e.symm j < k: since e.symm (e k) = k and e.symm.strictMono hj
      exact le_iSup₂_of_le (e.symm j)
            (e.symm_apply_apply k ▸ e.symm.strictMono hj)
            (by simp)
    · apply iSup_le; intro l; apply iSup_le; intro hl
      exact le_iSup₂_of_le (e l) (e.lt_iff_lt.mpr hl) le_rfl

@[simp]
theorem reindex_apply (F : IncFiltration ι α) {κ : Type*} [Preorder κ] (e : κ ≃o ι) (k : κ) :
    F.reindex e k = F (e k) := rfl

/-- The `lt` field of `F.reindex e` at `k` equals `F.lt (e k)`. -/
@[simp]
theorem reindex_lt (F : IncFiltration ι α) {κ : Type*} [Preorder κ] (e : κ ≃o ι) (k : κ) :
    (F.reindex e).lt k = F.lt (e k) := rfl

/-- Build a filtration from an indexed family `G`, with steps `⨆ j ≤ i, G j`. Uses default `lt`. -/
def ofGrading (G : ι → α) : IncFiltration ι α where
  toFun i := ⨆ j ≤ i, G j
  le_of_le' _ _ h := iSup_le fun j => iSup_le fun hj => le_iSup₂_of_le j (hj.trans h) le_rfl

@[simp]
theorem const_apply [NoMinOrder ι] (a : α) (i : ι) : (const a : IncFiltration ι α) i = a := rfl

@[simp]
theorem const_lt [NoMinOrder ι] (a : α) (i : ι) : (const a : IncFiltration ι α).lt i = a := rfl

@[simp]
theorem ofGrading_apply (G : ι → α) (i : ι) : ofGrading G i = ⨆ j ≤ i, G j := rfl

end Basic

end IncFiltration

namespace DecFiltration

section Basic

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- Build a decreasing filtration from an indexed family `G`, with steps `⨆ j ≥ i, G j`.
Dual of `IncFiltration.ofGrading`. Uses default `gt`. -/
def ofGrading (G : ι → α) : DecFiltration ι α where
  toFun i := ⨆ j ≥ i, G j
  le_of_le' _ _ h := iSup_le fun j => iSup_le fun hj => le_iSup₂_of_le j (hj.trans h) le_rfl

@[simp]
theorem ofGrading_apply (G : ι → α) (i : ι) : ofGrading G i = ⨆ j ≥ i, G j := rfl

/-- Constant decreasing filtration with every step equal to `a`. -/
def const [NoMaxOrder ι] (a : α) : DecFiltration ι α where
  toFun _ := a
  le_of_le' _ _ _ := le_rfl
  gt _ := a
  gt_eq' i := by
    -- `gt` is stored as the constant `a`; the goal unfolds to `a = ⨆ j > i, a`.
    show a = ⨆ j, ⨆ (_ : i < j), a
    obtain ⟨j, hj⟩ := exists_gt i
    exact (le_iSup₂_of_le j hj (le_refl a)).antisymm (iSup₂_le fun _ _ => le_refl a)

@[simp]
theorem const_apply [NoMaxOrder ι] (a : α) (i : ι) : (const a : DecFiltration ι α) i = a := rfl

@[simp]
theorem const_gt [NoMaxOrder ι] (a : α) (i : ι) : (const a : DecFiltration ι α).gt i = a := rfl

/-- Reindex a decreasing filtration along an order isomorphism. -/
def reindex (F : DecFiltration ι α) {κ : Type*} [Preorder κ] (e : κ ≃o ι) :
    DecFiltration κ α where
  toFun k := F (e k)
  le_of_le' _ _ h := F.le_of_le (e.monotone h)
  gt k := F.gt (e k)
  gt_eq' k := by
    rw [F.gt_eq]
    apply le_antisymm
    · apply iSup_le; intro j; apply iSup_le; intro hj
      -- hj : e k < j; want F j ≤ ⨆ l > k, F (e l) = ⨆ l, ⨆ (_ : k < l), F (e l)
      exact le_iSup₂_of_le (e.symm j)
            (e.symm_apply_apply k ▸ e.symm.strictMono hj)
            (by simp)
    · apply iSup_le; intro l; apply iSup_le; intro hl
      exact le_iSup₂_of_le (e l) (e.lt_iff_lt.mpr hl) le_rfl

@[simp]
theorem reindex_apply (F : DecFiltration ι α) {κ : Type*} [Preorder κ] (e : κ ≃o ι) (k : κ) :
    F.reindex e k = F (e k) := rfl

/-- The `gt` field of `F.reindex e` at `k` equals `F.gt (e k)`. -/
@[simp]
theorem reindex_gt (F : DecFiltration ι α) {κ : Type*} [Preorder κ] (e : κ ≃o ι) (k : κ) :
    (F.reindex e).gt k = F.gt (e k) := rfl

end Basic

end DecFiltration

end
