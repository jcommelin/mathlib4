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

The `DecFiltration` counterparts are written explicitly (since `@[to_dual]` cannot generate
typeclass/structure definitions). The instances `IsBounded → IsExhaustive` and
`IsBounded → IsSeparated` are generated from their `IncFiltration` versions via
`@[to_dual (dont_translate := α)]`.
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

end DecFiltration

/- Register the class pairings for downstream `@[to_dual]` use. -/
insert_to_dual_translation IncFiltration.IsExhaustive DecFiltration.IsExhaustive
insert_to_dual_translation IncFiltration.IsSeparated DecFiltration.IsSeparated
insert_to_dual_translation IncFiltration.IsBounded DecFiltration.IsBounded
insert_to_dual_translation
  IncFiltration.IsExhaustive.iSup_eq_top DecFiltration.IsExhaustive.iSup_eq_top
insert_to_dual_translation
  IncFiltration.IsSeparated.iInf_eq_bot DecFiltration.IsSeparated.iInf_eq_bot
insert_to_dual_translation
  IncFiltration.IsBounded.exists_eq_top DecFiltration.IsBounded.exists_eq_top
insert_to_dual_translation
  IncFiltration.IsBounded.exists_eq_bot DecFiltration.IsBounded.exists_eq_bot

namespace IncFiltration

variable {ι α : Type*} [Preorder ι] [CompleteLattice α]

/-- A bounded increasing filtration is exhaustive. -/
@[to_dual (dont_translate := α)]
instance instIsExhaustiveOfIsBounded (F : IncFiltration ι α) [h : IsBounded F] :
    IsExhaustive F where
  iSup_eq_top := by
    obtain ⟨i, hi⟩ := h.exists_eq_top
    exact top_le_iff.mp (hi ▸ le_iSup (fun j => F j) i)

/-- A bounded increasing filtration is separated. -/
@[to_dual (dont_translate := α)]
instance instIsSeparatedOfIsBounded (F : IncFiltration ι α) [h : IsBounded F] :
    IsSeparated F where
  iInf_eq_bot := by
    obtain ⟨i, hi⟩ := h.exists_eq_bot
    exact le_bot_iff.mp (hi ▸ iInf_le (fun j => F j) i)

end IncFiltration

end
