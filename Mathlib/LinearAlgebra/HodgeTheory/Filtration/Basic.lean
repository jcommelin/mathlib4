/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.OrderDual

/-!
# Filtration classes for Hodge theory

This file introduces the two filtration classes used in the definition of mixed Hodge structures.
Both use plain `OrderHom` (bundled monotone maps) with no dependence on `IncFiltration`,
`DecFiltration`, or `OrderAntiHom`.

## Main definitions

* `WeightFiltration K V` : an increasing, exhaustive, separated `ℤ`-filtration of the
  `K`-vector space `V` by `K`-submodules.  Stored as `ℤ →o Submodule K V`.

* `HodgeFiltration VC` : a decreasing, exhaustive, separated `ℤ`-filtration of the complex
  vector space `VC` by `ℂ`-submodules.  Stored as `ℤᵒᵈ →o Submodule ℂ VC` (order dual),
  which is the standard Mathlib pattern for bundled antitone maps.

## Design

The decreasing Hodge filtration is represented as a monotone map on `ℤᵒᵈ`, the order dual
of `ℤ`.  This is the standard Mathlib approach (approach B): a map `f : ℤ → α` is antitone
iff `f ∘ OrderDual.ofDual : ℤᵒᵈ →o α` is monotone.  The abbreviation `HodgeFiltration.F p`
hides the `OrderDual.toDual` coercion.

## Notation / Accessors

* `WeightFiltration.W k` : the `k`-th step of the weight filtration.
* `HodgeFiltration.F p` : the `p`-th step of the Hodge filtration.
-/

@[expose] public section

/-! ### Weight filtration -/

/-- An **increasing**, **exhaustive** (`∃ k, W k = ⊤`), **separated** (`∃ k, W k = ⊥`)
`ℤ`-filtration of the `K`-vector space `V` by `K`-submodules.
Stored as a bundled monotone map `ℤ →o Submodule K V`. -/
class WeightFiltration (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The underlying monotone map. -/
  toHom : ℤ →o Submodule K V
  /-- Separatedness: the filtration reaches `⊥` for sufficiently negative index. -/
  exists_eq_bot : ∃ k : ℤ, toHom k = ⊥
  /-- Exhaustiveness: the filtration reaches `⊤` for sufficiently large index. -/
  exists_eq_top : ∃ k : ℤ, toHom k = ⊤

namespace WeightFiltration

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [WeightFiltration K V]

/-- The `k`-th step of the weight filtration. -/
abbrev W (k : ℤ) : Submodule K V := WeightFiltration.toHom (K := K) (V := V) k

theorem monotone : Monotone (W (K := K) (V := V)) :=
  fun _ _ h => toHom.monotone h

end WeightFiltration

/-! ### Hodge filtration -/

/-- A **decreasing**, **exhaustive** (`∃ p, F p = ⊤`), **separated** (`∃ p, F p = ⊥`)
`ℤ`-filtration of the complex vector space `VC` by `ℂ`-submodules.
Stored as a bundled monotone map `ℤᵒᵈ →o Submodule ℂ VC` (the order dual of `ℤ`), which is
the standard Mathlib pattern for bundled antitone maps.  The index `p : ℤ` is converted to
`OrderDual.toDual p : ℤᵒᵈ` before lookup; the abbreviation `F` hides this. -/
class HodgeFiltration (VC : Type*) [AddCommGroup VC] [Module ℂ VC] where
  /-- The underlying monotone map on the order dual. -/
  toHom : ℤᵒᵈ →o Submodule ℂ VC
  /-- Exhaustiveness: the filtration reaches `⊤` for sufficiently negative index. -/
  exists_eq_top : ∃ p : ℤ, toHom (OrderDual.toDual p) = ⊤
  /-- Separatedness: the filtration reaches `⊥` for sufficiently large index. -/
  exists_eq_bot : ∃ p : ℤ, toHom (OrderDual.toDual p) = ⊥

namespace HodgeFiltration

variable {VC : Type*} [AddCommGroup VC] [Module ℂ VC] [HodgeFiltration VC]

/-- The `p`-th step of the Hodge filtration. -/
abbrev F (p : ℤ) : Submodule ℂ VC := HodgeFiltration.toHom (VC := VC) (OrderDual.toDual p)

theorem antitone : Antitone (F (VC := VC)) :=
  fun _ _ h => toHom.monotone (OrderDual.toDual_le_toDual.mpr h)

end HodgeFiltration

end
