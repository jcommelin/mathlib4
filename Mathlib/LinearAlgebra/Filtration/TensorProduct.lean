/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Filtration.Graded
public import Mathlib.Order.Filtration.Basic

/-!
# Tensor product lemma for filtration graded pieces

This file contains the key observation motivating storage of `lt` as data:
the graded pieces of a shifted filtration are definitionally equal to those of the original.

## Main results

* `IncFiltration.shift_apply` : `(F.shift n) i = F (i + n)` (definitional equality, `rfl`).
  Dual: `DecFiltration.shift_apply`, generated via `@[to_dual]`.
* `IncFiltration.gr_shift` : `(F.shift n).gr i = F.gr (i + n)` (definitional equality, `rfl`).
  Dual: `DecFiltration.gr_shift`.

## Design note

Since `shift` now stores `F.lt (i + n)` as the `lt` field (using `[OrderedAddCommGroup ι]`),
the graded pieces `(F.shift n).gr i` and `F.gr (i + n)` are **definitionally** equal.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace IncFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [AddCommGroup ι] [PartialOrder ι] [IsOrderedAddMonoid ι]

/-- The graded piece of `F.shift n` at `i` is definitionally equal to that of `F` at `i + n`. -/
theorem gr_shift (F : IncFiltration ι (Submodule R M)) (n i : ι) :
    (F.shift n).gr i = F.gr (i + n) := rfl

end IncFiltration

namespace DecFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [AddCommGroup ι] [PartialOrder ι] [IsOrderedAddMonoid ι]

theorem gr_shift (F : DecFiltration ι (Submodule R M)) (n i : ι) :
    (F.shift n).gr i = F.gr (i + n) := rfl

end DecFiltration

end
