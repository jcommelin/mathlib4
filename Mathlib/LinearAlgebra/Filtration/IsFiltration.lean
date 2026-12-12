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

This file provides the instance connecting `IncFiltration ι (Submodule R M)` to the existing
`IsFiltration` typeclass from `Mathlib.RingTheory.FilteredAlgebra.Basic`.

## Main results

* `IncFiltration.instIsFiltration` : every `IncFiltration ι (Submodule R M)` satisfies
  `IsFiltration ⇑F F.lt`.

The `SetLike` order on `Submodule R M` agrees definitionally with the `CompleteLattice` order
(both are `∀ x, x ∈ a → x ∈ b`), so no compatibility hypothesis is needed.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

variable {ι R M : Type*} [Preorder ι] [Ring R] [AddCommGroup M] [Module R M]

/-- Every `IncFiltration ι (Submodule R M)` satisfies `IsFiltration ⇑F F.lt`.
The `SetLike` order on `Submodule` agrees definitionally with the `CompleteLattice` order,
so the `mono`, `is_le`, and `is_sup` fields follow directly from `IncFiltration`'s API. -/
instance IncFiltration.instIsFiltration (F : IncFiltration ι (Submodule R M)) :
    IsFiltration ⇑F F.lt where
  mono := F.monotone
  is_le {_} {j} hij := F.le_lt hij
  is_sup B j hB := by
    rw [F.lt_eq]
    exact iSup_le fun k => iSup_le fun hk => hB k hk

end
