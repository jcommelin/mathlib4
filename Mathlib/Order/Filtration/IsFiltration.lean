/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Filtration.Defs
public import Mathlib.RingTheory.FilteredAlgebra.Basic

/-!
# Bridge between `IncFiltration` and `IsFiltration`

This file provides the bridge between our `IncFiltration ι α` structure and the existing
`IsFiltration` typeclass from `Mathlib.RingTheory.FilteredAlgebra.Basic`.

## Main results

* `IncFiltration.instIsFiltration` : for `IncFiltration ι (Submodule R M)`, the coercion
  `⇑F` and the previous step `F.lt` satisfy `IsFiltration`.

## Check §6.6

The key question from the design doc (§6.6): can Lean infer
`instance (F : IncFiltration ι (Submodule R M)) : IsFiltration ⇑F F.lt` ?

Result: **YES**. The `SetLike` order on `Submodule R M` agrees definitionally with the
`CompleteLattice` order (both are `∀ x, x ∈ a → x ∈ b`). The `mono`, `is_le`, and `is_sup`
fields follow directly from `IncFiltration`'s API.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

variable {ι R M : Type*} [Preorder ι] [Ring R] [AddCommGroup M] [Module R M]

/-- For filtrations with values in `Submodule R M`, an `IncFiltration` automatically
satisfies `IsFiltration ⇑F F.lt`.

This confirms the §6.6 requirement: the `SetLike` order on `Submodule` agrees definitionally
with the `CompleteLattice` order, so no compatibility hypothesis is needed. -/
instance IncFiltration.instIsFiltration (F : IncFiltration ι (Submodule R M)) :
    IsFiltration ⇑F F.lt where
  mono := F.monotone
  is_le {_} {j} hij := F.le_lt hij
  is_sup B j hB := by
    rw [F.lt_eq]
    exact iSup_le fun k => iSup_le fun hk => hB k hk

end
