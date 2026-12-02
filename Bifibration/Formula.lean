/-
  Formulas of the sequent calculus (Section 1.1).
  S ◁ A means S is a formula lying over object A of C.
-/

import Bifibration.Category

namespace Bif

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable (p : CatFunctor DObj CObj)

/-
  Formulas of the sequent calculus, indexed by the base C-object they lie over.

  The atom constructor takes an explicit equality `p.obj X = A` rather than
  forcing the index to be `p.obj X` directly. This lets pattern matching on two
  atoms not require their underlying D-objects to coincide — otherwise Lean's
  matcher would need to invert `p.obj`, which isn't generally injective.
-/
inductive Formula : CObj → Type where
  | atom : {A : CObj} → (X : DObj) → p.obj X = A → Formula A
  | push : {A B : CObj} → Category.Hom A B → Formula A → Formula B
  | pull : {A B : CObj} → Category.Hom A B → Formula B → Formula A

/-- Size of a formula (number of connectives + 1). Termination measure for
  recursion over formulas — cut, and the focused prover. -/
def Formula.size {p : CatFunctor DObj CObj} : {A : CObj} → Formula p A → Nat
  | _, .atom _ _ => 1
  | _, .push _ S => S.size + 1
  | _, .pull _ T => T.size + 1

end Bif
