/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Filtration.Defs

/-!
# Module-valued graded pieces of filtrations

This file defines the graded pieces `gr` for filtrations with values in `Submodule R M`.

## Main definitions

* `IncFiltration.gr F i` : the graded piece `F i / (F.lt i ∩ F i)` as a module.
  Defined as `↥(F i) ⧸ (F.lt i).comap (F i).subtype`.
* `DecFiltration.gr F i` : the analogous construction `F i / (F.gt i ∩ F i)`.
  Written explicitly (since `to_dual` on a def with specific type parameters cannot auto-generate
  the body), then registered via `insert_to_dual_translation` for downstream `@[to_dual]` use.

## Instances

Both `AddCommGroup` and `Module R` instances on `gr` are provided for `IncFiltration` and
`DecFiltration` via `inferInstanceAs` (the `to_dual` engine cannot auto-generate these because
`inferInstanceAs` bodies are not rewritten during translation).
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace IncFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [Preorder ι]

/-- The graded piece of an increasing filtration at step `i`:
the quotient of `F i` by `F.lt i ∩ F i`, i.e., `F i / (F.lt i).comap (F i).subtype`. -/
def gr (F : IncFiltration ι (Submodule R M)) (i : ι) : Type _ :=
  ↥(F i) ⧸ (F.lt i).comap (F i).subtype

end IncFiltration

namespace DecFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [Preorder ι]

/-- The graded piece of a decreasing filtration at step `i`:
the quotient of `F i` by `F.gt i ∩ F i`, i.e., `F i / (F.gt i).comap (F i).subtype`. -/
def gr (F : DecFiltration ι (Submodule R M)) (i : ι) : Type _ :=
  ↥(F i) ⧸ (F.gt i).comap (F i).subtype

end DecFiltration

/- Register the gr pairing for downstream `@[to_dual]` use on instances and lemmas. -/
insert_to_dual_translation IncFiltration.gr DecFiltration.gr

namespace IncFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [Preorder ι]

/-- `F.gr i` is an `AddCommGroup`, inherited from the quotient module structure. -/
instance instAddCommGroupGr (F : IncFiltration ι (Submodule R M)) (i : ι) :
    AddCommGroup (F.gr i) :=
  inferInstanceAs (AddCommGroup (↥(F i) ⧸ (F.lt i).comap (F i).subtype))

/-- `F.gr i` is an `R`-module, inherited from the quotient module structure. -/
instance instModuleGr (F : IncFiltration ι (Submodule R M)) (i : ι) : Module R (F.gr i) :=
  inferInstanceAs (Module R (↥(F i) ⧸ (F.lt i).comap (F i).subtype))

end IncFiltration

namespace DecFiltration

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable {ι : Type*} [Preorder ι]

/-- `F.gr i` is an `AddCommGroup`, inherited from the quotient module structure. -/
instance instAddCommGroupGr (F : DecFiltration ι (Submodule R M)) (i : ι) :
    AddCommGroup (F.gr i) :=
  inferInstanceAs (AddCommGroup (↥(F i) ⧸ (F.gt i).comap (F i).subtype))

/-- `F.gr i` is an `R`-module, inherited from the quotient module structure. -/
instance instModuleGr (F : DecFiltration ι (Submodule R M)) (i : ι) : Module R (F.gr i) :=
  inferInstanceAs (Module R (↥(F i) ⧸ (F.gt i).comap (F i).subtype))

end DecFiltration

end
