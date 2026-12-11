/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.Order.Filtration.Defs

/-!
# Lattice-level graded pieces of filtrations

This file defines the lattice-level graded piece `grIcc` for both `IncFiltration` and
`DecFiltration`.

## Main definitions

* `IncFiltration.grIcc F i` : the interval `Set.Icc (F.lt i) (F i)` in `α`.
* `DecFiltration.grIcc F i` : the interval `Set.Icc (F.gt i) (F i)` in `α`.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

open Set

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- The lattice-level graded piece at `i`: the interval `[F.lt i, F i]` in `α`.
This is a subset of `α`; for a module-valued filtration, the actual graded piece is a
quotient module (see `LinearAlgebra.Filtration.Graded`). -/
def grIcc (F : IncFiltration ι α) (i : ι) : Set α := Icc (F.lt i) (F i)

@[simp]
theorem mem_grIcc {F : IncFiltration ι α} {i : ι} {x : α} :
    x ∈ F.grIcc i ↔ F.lt i ≤ x ∧ x ≤ F i :=
  mem_Icc

theorem lt_le_self_grIcc (F : IncFiltration ι α) (i : ι) :
    F.lt i ∈ F.grIcc i :=
  ⟨le_refl _, F.lt_le_self i⟩

theorem self_mem_grIcc (F : IncFiltration ι α) (i : ι) :
    F i ∈ F.grIcc i :=
  ⟨F.lt_le_self i, le_refl _⟩

theorem grIcc_trivial_iff (F : IncFiltration ι α) (i : ι) :
    F.grIcc i = {F i} ↔ F.lt i = F i := by
  simp [grIcc, Icc_eq_singleton_iff]

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- The lattice-level graded piece at `i`: the interval `[F.gt i, F i]` in `α`. -/
def grIcc (F : DecFiltration ι α) (i : ι) : Set α := Icc (F.gt i) (F i)

@[simp]
theorem mem_grIcc {F : DecFiltration ι α} {i : ι} {x : α} :
    x ∈ F.grIcc i ↔ F.gt i ≤ x ∧ x ≤ F i :=
  mem_Icc

theorem gt_le_self_grIcc (F : DecFiltration ι α) (i : ι) :
    F.gt i ∈ F.grIcc i :=
  ⟨le_refl _, F.gt_le_self i⟩

theorem self_mem_grIcc (F : DecFiltration ι α) (i : ι) :
    F i ∈ F.grIcc i :=
  ⟨F.gt_le_self i, le_refl _⟩

theorem grIcc_trivial_iff (F : DecFiltration ι α) (i : ι) :
    F.grIcc i = {F i} ↔ F.gt i = F i := by
  simp [grIcc, Icc_eq_singleton_iff]

end DecFiltration

end
