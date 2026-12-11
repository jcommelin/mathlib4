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
the steps of a shifted filtration are definitionally the steps of the original.

## Main results

* `IncFiltration.shift_apply` : `(F.shift n) i = F (i + n)` (definitional equality, `rfl`).
  Dual: `DecFiltration.shift_apply`, generated via `@[to_dual]`.
* `IncFiltration.lt_shift_eq_iSup` : `(F.shift n).lt i = ⨆ j < i, F (j + n)`.
  Dual: `DecFiltration.gt_shift_eq_iSup` is written explicitly (the `iSup`→`iInf` name
  heuristic fires but the dual also uses `iSup` since `gt` is defined with `⨆`).

## Notes on the prototype (Branch A)

The design doc (§1) aims for `(F.shift n).gr i = F.gr (i + n)` to be a **definitional**
equality by storing `F.lt (i + n)` in `(F.shift n).lt`. In this prototype, `shift` uses the
default `lt`, making `(F.shift n).lt i = ⨆ j < i, F (j + n)`, which differs from
`F.lt (i + n) = ⨆ j < i + n, F j`. Equality of these requires that `(· + n)` is an order
isomorphism on `ι`, which holds for ordered groups
(see `add_lt_add_right` / `lt_of_add_lt_add_right`).

The definitional equality goal is recorded as OPEN; it would require a `shiftWithLt` variant
in `Basic.lean`.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace IncFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [Preorder ι] [Add ι] [AddRightMono ι]

/-- The steps of `F.shift n` at `i` are definitionally equal to `F (i + n)`. -/
@[to_dual (dont_translate := R M) (attr := simp)]
theorem shift_apply (F : IncFiltration ι (Submodule R M)) (n i : ι) :
    F.shift n i = F (i + n) := rfl

/-- The default `lt` of `F.shift n` is `⨆ j < i, F (j + n)`.
Note: this differs from `F.lt (i + n) = ⨆ j < i + n, F j`. -/
theorem lt_shift_eq_iSup (F : IncFiltration ι (Submodule R M)) (n i : ι) :
    (F.shift n).lt i = ⨆ (j : ι), ⨆ (_ : j < i), F (j + n) := by
  rw [(F.shift n).lt_eq']
  rfl

end IncFiltration

namespace DecFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [Preorder ι] [Add ι] [AddRightMono ι]

/-- The default `gt` of `F.shift n` is `⨆ j > i, F (j + n)`.
Note: written explicitly since `iSup`→`iInf` name heuristic fires on
`lt_shift_eq_iSup` but the dual also uses `iSup` (gt is `⨆ j > i, ...`). -/
theorem gt_shift_eq_iSup (F : DecFiltration ι (Submodule R M)) (n i : ι) :
    (F.shift n).gt i = ⨆ (j : ι), ⨆ (_ : i < j), F (j + n) := by
  rw [(F.shift n).gt_eq']
  rfl

end DecFiltration

end
