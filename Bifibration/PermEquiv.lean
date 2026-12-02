/-
  Permutation equivalence on derivations (Section 1.5).

  The smallest congruence containing the four generating equations (1.2)–(1.5).
  Each equation permutes a left rule past a right rule:
    (1.2) mulL past mulR  — associativity of two multiplications
    (1.3) divL past mulR  — division past multiplication
    (1.4) mulL past divR  — multiplication past division
    (1.5) divL past divR  — two divisions
-/

import Bifibration.Derivation

namespace Bif

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable {p : CatFunctor DObj CObj}

open Category Derivation in
/-- Permutation equivalence on derivations (Section 1.5).
  The smallest congruence containing the four generating equations. -/
inductive PermEquiv : {A B : CObj} → {S : Formula p A} → {T : Formula p B} →
    {h : Hom A B} → Derivation S h T → Derivation S h T → Prop where
  -- Generating equations --
  /-- (1.2) (f.α).h ~ f.(α.h) — associativity of mulL and mulR.
    LHS over (fg)h, RHS over f(gh), cast by comp_assoc. -/
  | assocML {B C D E : CObj} {T : Formula p C} {T' : Formula p D}
      {g : Hom C D} (f : Hom B C) (h : Hom D E) (α : Derivation T g T') :
      PermEquiv (.mulR h (.mulL f α))
                (castArrow (comp_assoc f g h).symm (.mulL f (.mulR h α)))
  /-- (1.3) (f\g α).h ~ f\gh (α.h) — divL commutes past mulR.
    Both sides over gh; RHS needs internal cast on mulR h α. -/
  | commDivLMulR {A B C D : CObj} {S : Formula p A} {T : Formula p C}
      {g : Hom B C} (f : Hom A B) (h : Hom C D) (α : Derivation S (comp f g) T) :
      PermEquiv (.mulR h (.divL f α))
                (.divL f (castArrow (comp_assoc f g h) (.mulR h α)))
  /-- (1.4) (f.α) fg/h ~ f.(α g/h) — mulL commutes past divR.
    Both sides over fg; LHS needs internal cast on mulL f α. -/
  | commMulLDivR {B C D E : CObj} {S : Formula p C} {T : Formula p E}
      {g : Hom C D} (f : Hom B C) (h : Hom D E) (α : Derivation S (comp g h) T) :
      PermEquiv (.divR h (castArrow (comp_assoc f g h).symm (.mulL f α)))
                (.mulL f (.divR h α))
  /-- (1.5) (f\gh α) g/h ~ f\g (α fg/h) — divL commutes past divR.
    Both sides over g; RHS needs internal cast on α. -/
  | commDivLDivR {A B C D : CObj} {S : Formula p A} {T : Formula p D}
      {g : Hom B C} (f : Hom A B) (h : Hom C D)
      (α : Derivation S (comp f (comp g h)) T) :
      PermEquiv (.divR h (.divL f α))
                (.divL f (.divR h (castArrow (comp_assoc f g h).symm α)))
  -- Congruence rules --
  /-- Congruence under mulR (α.f) -/
  | congMulR {A B C : CObj} {S : Formula p A} {T : Formula p B} {h : Hom A B}
      {α₁ α₂ : Derivation S h T} (f : Hom B C) :
      PermEquiv α₁ α₂ → PermEquiv (.mulR f α₁) (.mulR f α₂)
  /-- Congruence under divL (f\_ α) -/
  | congDivL {A B C : CObj} {S : Formula p A} {g : Hom B C} {T : Formula p C}
      (f : Hom A B) {α₁ α₂ : Derivation S (comp f g) T} :
      PermEquiv α₁ α₂ → PermEquiv (.divL f α₁) (.divL f α₂)
  /-- Congruence under mulL (g.α) -/
  | congMulL {B C D : CObj} {T : Formula p C} {T' : Formula p D} {h : Hom C D}
      {α₁ α₂ : Derivation T h T'} (g : Hom B C) :
      PermEquiv α₁ α₂ → PermEquiv (.mulL g α₁) (.mulL g α₂)
  /-- Congruence under divR (α _/g) -/
  | congDivR {A B C : CObj} {S : Formula p A} {f : Hom A B} {T : Formula p C}
      (g : Hom B C) {α₁ α₂ : Derivation S (comp f g) T} :
      PermEquiv α₁ α₂ → PermEquiv (.divR g α₁) (.divR g α₂)
  -- Equivalence closure --
  /-- Reflexivity -/
  | refl {A B : CObj} {S : Formula p A} {T : Formula p B} {h : Hom A B}
      (α : Derivation S h T) : PermEquiv α α
  /-- Symmetry -/
  | symm {A B : CObj} {S : Formula p A} {T : Formula p B} {h : Hom A B}
      {α₁ α₂ : Derivation S h T} : PermEquiv α₁ α₂ → PermEquiv α₂ α₁
  /-- Transitivity -/
  | trans {A B : CObj} {S : Formula p A} {T : Formula p B} {h : Hom A B}
      {α₁ α₂ α₃ : Derivation S h T} :
      PermEquiv α₁ α₂ → PermEquiv α₂ α₃ → PermEquiv α₁ α₃

end Bif
