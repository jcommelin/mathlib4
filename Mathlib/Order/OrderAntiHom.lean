/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Order.Hom.Basic

/-!
# Bundled antitone maps

This file defines `OrderAntiHom`, the bundled antitone analogue of `OrderHom`.

## Main definitions

* `OrderAntiHom α β` (notation: `α →ₐo β`): a bundled antitone function between preorders.
-/

@[expose] public section

/-- A bundled antitone function between preorders. -/
structure OrderAntiHom (α β : Type*) [Preorder α] [Preorder β] where
  toFun : α → β
  antitone' : Antitone toFun

infixr:25 " →ₐo " => OrderAntiHom

namespace OrderAntiHom
variable {α β : Type*} [Preorder α] [Preorder β]

instance : FunLike (α →ₐo β) α β where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

theorem antitone (f : α →ₐo β) : Antitone f := f.antitone'

@[ext] theorem ext {f g : α →ₐo β} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

end OrderAntiHom

end
