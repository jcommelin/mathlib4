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

This file defines the `shift` construction on `IncFiltration` and `DecFiltration`.

## Main definitions

* `IncFiltration.shift F n` : the filtration with steps `F (i + n)`.
* `DecFiltration.shift F n` : the analogous construction for decreasing filtrations.

## Design note

The design doc (§1) states that `(F.shift n).lt i` should store `F.lt (i + n)` so that
`(F.shift n).gr i = F.gr (i + n)` is a definitional equality.  Proving `lt_eq'` for this
choice requires that right-addition by `n` is an order isomorphism (true for ordered additive
groups).  In this prototype we use the default `lt`, making `lt_eq'` hold by `rfl`.  The
definitional equality `(F.shift n).gr i = F.gr (i + n)` is then only propositional.

A variant `IncFiltration.shiftWithLt` that stores `F.lt (i + n)` and proves `lt_eq'` via
the order isomorphism is left as OPEN in the prototype.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- Shift an increasing filtration by `n`: the new filtration has steps `F (i + n)`.
Uses the default `lt`, so `(shift F n).lt i = ⨆ j < i, F (j + n)`. -/
def shift [Add ι] [AddRightMono ι]
    (F : IncFiltration ι α) (n : ι) : IncFiltration ι α where
  toFun i := F (i + n)
  le_of_le' _ _ h := F.le_of_le' (add_le_add_left h n)

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- Shift a decreasing filtration by `n`: the new filtration has steps `F (i + n)`.
Uses the default `gt`, so `(shift F n).gt i = ⨆ j > i, F (j + n)`. -/
def shift [Add ι] [AddRightMono ι]
    (F : DecFiltration ι α) (n : ι) : DecFiltration ι α where
  toFun i := F (i + n)
  le_of_le' _ _ h := F.le_of_le' (add_le_add_left h n)

end DecFiltration

end
