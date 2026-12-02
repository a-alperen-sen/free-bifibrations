/-
  Cut / composition of derivations (Section 1.6 of the paper).

  Structured as five mutually-supporting recursive functions, one per
  constructor of the *left* derivation. Splitting like this — rather than
  a single 25-case match — lets Lean generate the equation lemmas we
  need for downstream proofs (the monolithic version's splitter chokes
  on the impossible cross-constructor combinations).

  Termination uses a lex measure: (left.size + right.size, dispatch_depth)
  where dispatch_depth tags `cut` (which only delegates) above the
  helpers (which do the real work). This way `cut → cutAx/cutMulR/cutDivR`
  decreases on the tag with equal first component.
-/

import Bifibration.Derivation

namespace Bif

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable {p : CatFunctor DObj CObj}

open Category Derivation

/-- Size of a derivation (number of inference rules). -/
def Derivation.size : {A B : CObj} → {S : Formula p A} → {h : Hom A B} →
    {T : Formula p B} → Derivation S h T → Nat
  | _, _, _, _, _, .ax _ _ _ => 1
  | _, _, _, _, _, .divL _ α => α.size + 1
  | _, _, _, _, _, .mulR _ α => α.size + 1
  | _, _, _, _, _, .mulL _ α => α.size + 1
  | _, _, _, _, _, .divR _ α => α.size + 1

/-- The axiom-axiom principal cut, extracted as a separate function so that
  `cutAx` itself has only simple patterns that unfold cleanly. -/
def cutAxAx {X Y Z : DObj} {A B C : CObj}
    (eqX : p.obj X = A) (eqY : p.obj Y = B) (eqZ : p.obj Z = C)
    (δ : Hom X Y) (eqY' : p.obj Y = B) (ε : Hom Y Z) :
    Derivation (.atom X eqX) (comp (eqX ▸ eqY ▸ p.map δ) (eqY' ▸ eqZ ▸ p.map ε)) (.atom Z eqZ) := by
  cases eqX; cases eqY; cases eqZ; cases (Subsingleton.elim eqY' rfl)
  exact castArrow (p.map_comp δ ε) (.ax rfl rfl (comp δ ε))

mutual

/-- Cut when left is an axiom. -/
def cutAx {X Y : DObj} {A B : CObj} (eqX : p.obj X = A) (eqY : p.obj Y = B) (δ : Hom X Y) :
    {C : CObj} → {h : Hom B C} → {U : Formula p C} →
    Derivation (.atom Y eqY) h U →
    Derivation (.atom X eqX) (comp (eqX ▸ eqY ▸ p.map δ) h) U
  | _, _, _, .ax eqY' eqZ ε => cutAxAx eqX eqY eqZ δ eqY' ε
  | _, _, _, .mulR f β =>
      castArrow (comp_assoc _ _ _) (.mulR f (cutAx eqX eqY δ β))
  | _, _, _, .divR g β =>
      .divR g (castArrow (comp_assoc _ _ _).symm (cutAx eqX eqY δ β))
termination_by _ _ _ right => (1 + right.size, 0)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

/-- Cut when left is a Rf⁺ rule. -/
def cutMulR {A B C : CObj} {S : Formula p A} {h : Hom A B} {S' : Formula p B}
    (f : Hom B C) (α : Derivation S h S') :
    {D : CObj} → {k : Hom C D} → {U : Formula p D} →
    Derivation (.push f S') k U → Derivation S (comp (comp h f) k) U
  | _, _, _, .divL _ β =>
      castArrow (comp_assoc _ _ _).symm (cutLR α β)
  | _, _, _, .mulR f' β =>
      castArrow (comp_assoc _ _ _) (.mulR f' (cutMulR f α β))
  | _, _, _, .divR g β =>
      .divR g (castArrow (comp_assoc _ _ _).symm (cutMulR f α β))
termination_by _ _ _ right => (α.size + 1 + right.size, 0)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

/-- Cut when left is a Rg⁻ rule. -/
def cutDivR {A B C : CObj} {S : Formula p A} {f : Hom A B} {g : Hom B C} {T' : Formula p C}
    (α : Derivation S (comp f g) T') :
    {D : CObj} → {k : Hom B D} → {U : Formula p D} →
    Derivation (.pull g T') k U → Derivation S (comp f k) U
  | _, _, _, .mulL _ β =>
      castArrow (comp_assoc _ _ _) (cutLR α β)
  | _, _, _, .mulR f' β =>
      castArrow (comp_assoc _ _ _) (.mulR f' (cutDivR α β))
  | _, _, _, .divR g' β =>
      .divR g' (castArrow (comp_assoc _ _ _).symm (cutDivR α β))
termination_by _ _ _ right => (α.size + 1 + right.size, 0)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

/-- General cut: dispatches on left's constructor. -/
def cutLR : {A B C : CObj} → {S : Formula p A} → {g : Hom A B} → {T : Formula p B} →
    {h : Hom B C} → {U : Formula p C} →
    Derivation S g T → Derivation T h U → Derivation S (comp g h) U
  | _, _, _, _, _, _, _, _, .ax eqX eqY δ, right => cutAx eqX eqY δ right
  | _, _, _, _, _, _, _, _, .mulR f α, right => cutMulR f α right
  | _, _, _, _, _, _, _, _, .divR _ α, right => cutDivR α right
  | _, _, _, _, _, _, _, _, .mulL g α, right =>
      castArrow (comp_assoc _ _ _).symm (.mulL g (cutLR α right))
  | _, _, _, _, _, _, _, _, .divL f α, right =>
      .divL f (castArrow (comp_assoc _ _ _) (cutLR α right))
termination_by _ _ _ _ _ _ _ _ left right => (left.size + right.size, 1)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

end

/-- Cut / composition of derivations: `cut α β` composes α : S ⇒_g T
  with β : T ⇒_h U to produce S ⇒_{gh} U. -/
@[reducible] def cut := @cutLR

end Bif
