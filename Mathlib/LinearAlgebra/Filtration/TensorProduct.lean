/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Filtration.Graded
public import Mathlib.Order.Filtration.Basic

/-!
# Graded pieces of shifted filtrations

This file establishes the definitional equality `(F.shift n).gr i = F.gr (i + n)`.

## Main results

* `IncFiltration.gr_shift` : `(F.shift n).gr i = F.gr (i + n)` (definitional equality, `rfl`).
* `DecFiltration.gr_shift` : the same for decreasing filtrations.

This holds because `shift` stores `F.lt (i + n)` / `F.gt (i + n)` as the `lt` / `gt` field
(see `Order.Filtration.Basic`), so `(F.shift n).gr i` and `F.gr (i + n)` unfold to the same
quotient type at kernel transparency.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace IncFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [AddCommGroup ι] [PartialOrder ι] [IsOrderedAddMonoid ι]

/-- The graded piece of `F.shift n` at `i` equals that of `F` at `i + n` (definitional equality). -/
@[simp]
theorem gr_shift (F : IncFiltration ι (Submodule R M)) (n i : ι) :
    (F.shift n).gr i = F.gr (i + n) := rfl

end IncFiltration

namespace DecFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [AddCommGroup ι] [PartialOrder ι] [IsOrderedAddMonoid ι]

/-- The graded piece of `F.shift n` at `i` equals that of `F` at `i + n` (definitional equality). -/
@[simp]
theorem gr_shift (F : DecFiltration ι (Submodule R M)) (n i : ι) :
    (F.shift n).gr i = F.gr (i + n) := rfl

end DecFiltration

end
