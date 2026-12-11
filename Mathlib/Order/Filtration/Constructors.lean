/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.Order.Filtration.Defs

/-!
# Constructors for filtrations

This file provides constructors that set the `lt`/`gt` field to a concrete value.

## Main definitions

* `IncFiltration.ofPred f hf` : filtration with `lt i = f (Order.pred i)`.
* `DecFiltration.ofSucc f hf` : filtration with `gt i = f (Order.succ i)`.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- Build an increasing filtration from `f` with `lt i = f (Order.pred i)`. -/
def ofPred [PredOrder ι] [NoMinOrder ι]
    (f : ι → α) (hf : ∀ ⦃i j : ι⦄, i ≤ j → f i ≤ f j) : IncFiltration ι α where
  toFun := f
  le_of_le' := hf
  lt i := f (Order.pred i)
  lt_eq' i := by
    apply le_antisymm
    · exact le_iSup₂_of_le (Order.pred i) (Order.pred_lt i) le_rfl
    · apply iSup_le; intro j; apply iSup_le; intro hj
      exact hf (Order.le_pred_of_lt hj)

@[simp]
theorem ofPred_apply [PredOrder ι] [NoMinOrder ι]
    (f : ι → α) (hf : ∀ ⦃i j : ι⦄, i ≤ j → f i ≤ f j) (i : ι) :
    ofPred f hf i = f i := rfl

@[simp]
theorem ofPred_lt [PredOrder ι] [NoMinOrder ι]
    (f : ι → α) (hf : ∀ ⦃i j : ι⦄, i ≤ j → f i ≤ f j) (i : ι) :
    (ofPred f hf).lt i = f (Order.pred i) := rfl

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- Build a decreasing filtration from `f` with `gt i = f (Order.succ i)`. -/
def ofSucc [SuccOrder ι] [NoMaxOrder ι]
    (f : ι → α) (hf : ∀ ⦃i j : ι⦄, j ≤ i → f i ≤ f j) : DecFiltration ι α where
  toFun := f
  le_of_le' := hf
  gt i := f (Order.succ i)
  gt_eq' i := by
    apply le_antisymm
    · exact le_iSup₂_of_le (Order.succ i) (Order.lt_succ i) le_rfl
    · apply iSup_le; intro j; apply iSup_le; intro hj
      exact hf (Order.succ_le_of_lt hj)

@[simp]
theorem ofSucc_apply [SuccOrder ι] [NoMaxOrder ι]
    (f : ι → α) (hf : ∀ ⦃i j : ι⦄, j ≤ i → f i ≤ f j) (i : ι) :
    ofSucc f hf i = f i := rfl

@[simp]
theorem ofSucc_gt [SuccOrder ι] [NoMaxOrder ι]
    (f : ι → α) (hf : ∀ ⦃i j : ι⦄, j ≤ i → f i ≤ f j) (i : ι) :
    (ofSucc f hf).gt i = f (Order.succ i) := rfl

end DecFiltration

end
