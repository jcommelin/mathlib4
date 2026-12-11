/-
Copyright (c) 2025 Mathlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mathlib Contributors
-/
module

public import Mathlib.Order.Filtration.Defs

/-!
# Boundedness conditions for filtrations

This file defines the three basic boundedness conditions for filtrations:

* `IncFiltration.IsExhaustive F` : `⨆ i, F i = ⊤`
* `IncFiltration.IsSeparated F` : `⨅ i, F i = ⊥`
* `IncFiltration.IsBounded F` : there exist `i, j` with `F i = ⊤` and `F j = ⊥`

and their `DecFiltration` counterparts.

`IsBounded → IsExhaustive` and `IsBounded → IsSeparated` are instances.
-/

@[expose] public section

to_dual_name_hint Inc Dec, Lt Gt

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- An increasing filtration is exhaustive if the supremum of all steps is `⊤`. -/
class IsExhaustive (F : IncFiltration ι α) : Prop where
  /-- The supremum of all steps equals `⊤`. -/
  iSup_eq_top : ⨆ i, F i = ⊤

/-- An increasing filtration is separated if the infimum of all steps is `⊥`. -/
class IsSeparated (F : IncFiltration ι α) : Prop where
  /-- The infimum of all steps equals `⊥`. -/
  iInf_eq_bot : ⨅ i, F i = ⊥

/-- An increasing filtration is bounded if some step equals `⊤` and some step equals `⊥`. -/
class IsBounded (F : IncFiltration ι α) : Prop where
  /-- Some step equals `⊤`. -/
  exists_eq_top : ∃ i, F i = ⊤
  /-- Some step equals `⊥`. -/
  exists_eq_bot : ∃ i, F i = ⊥

instance (F : IncFiltration ι α) [h : IsBounded F] : IsExhaustive F where
  iSup_eq_top := by
    obtain ⟨i, hi⟩ := h.exists_eq_top
    exact top_le_iff.mp (hi ▸ le_iSup (fun j => F j) i)

instance (F : IncFiltration ι α) [h : IsBounded F] : IsSeparated F where
  iInf_eq_bot := by
    obtain ⟨i, hi⟩ := h.exists_eq_bot
    exact le_bot_iff.mp (hi ▸ iInf_le (fun j => F j) i)

end IncFiltration

namespace DecFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- A decreasing filtration is exhaustive if the supremum of all steps is `⊤`. -/
class IsExhaustive (F : DecFiltration ι α) : Prop where
  /-- The supremum of all steps equals `⊤`. -/
  iSup_eq_top : ⨆ i, F i = ⊤

/-- A decreasing filtration is separated if the infimum of all steps is `⊥`. -/
class IsSeparated (F : DecFiltration ι α) : Prop where
  /-- The infimum of all steps equals `⊥`. -/
  iInf_eq_bot : ⨅ i, F i = ⊥

/-- A decreasing filtration is bounded if some step equals `⊤` and some step equals `⊥`. -/
class IsBounded (F : DecFiltration ι α) : Prop where
  /-- Some step equals `⊤`. -/
  exists_eq_top : ∃ i, F i = ⊤
  /-- Some step equals `⊥`. -/
  exists_eq_bot : ∃ i, F i = ⊥

instance (F : DecFiltration ι α) [h : IsBounded F] : IsExhaustive F where
  iSup_eq_top := by
    obtain ⟨i, hi⟩ := h.exists_eq_top
    exact top_le_iff.mp (hi ▸ le_iSup (fun j => F j) i)

instance (F : DecFiltration ι α) [h : IsBounded F] : IsSeparated F where
  iInf_eq_bot := by
    obtain ⟨i, hi⟩ := h.exists_eq_bot
    exact le_bot_iff.mp (hi ▸ iInf_le (fun j => F j) i)

end DecFiltration

end
