/-
  Derivations / proof terms (Sections 1.2 & 1.3).

  `Derivation S h T` represents a derivation of the sequent S ⇒_h T,
  where S ◁ A, T ◁ B, and h : A → B.

  Term syntax correspondence:
    ax δ      ↔  δ         (axiom)
    divL f α  ↔  f\g α     (Lf⁺: division on the left)
    mulR f α  ↔  α.f       (Rf⁺: multiplication on the right)
    mulL g α  ↔  g.α       (Lg⁻: multiplication on the left)
    divR g α  ↔  α f/g     (Rg⁻: division on the right)
-/

import Bifibration.Formula

namespace Bif

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable {p : CatFunctor DObj CObj}

open Category in
inductive Derivation : {A B : CObj} → Formula p A → Hom A B → Formula p B → Type where
  | ax : {X Y : DObj} → {A B : CObj} → (eqX : p.obj X = A) → (eqY : p.obj Y = B) →
      (δ : Hom X Y) →
      Derivation (.atom X eqX) (eqX ▸ eqY ▸ p.map δ) (.atom Y eqY)
  | divL : {A B C : CObj} → {S : Formula p A} → {g : Hom B C} → {T : Formula p C} →
      (f : Hom A B) → Derivation S (comp f g) T →
      Derivation (.push f S) g T
  | mulR : {A' A B : CObj} → {S : Formula p A'} → {h : Hom A' A} → {S' : Formula p A} →
      (f : Hom A B) → Derivation S h S' →
      Derivation S (comp h f) (.push f S')
  | mulL : {B C D : CObj} → {T : Formula p C} → {h : Hom C D} → {T' : Formula p D} →
      (g : Hom B C) → Derivation T h T' →
      Derivation (.pull g T) (comp g h) T'
  | divR : {A B C : CObj} → {S : Formula p A} → {f : Hom A B} → {T : Formula p C} →
      (g : Hom B C) → Derivation S (comp f g) T →
      Derivation S f (.pull g T)

namespace Derivation

/-- Transport a derivation along an equality of the base arrow. -/
def castArrow {A B : CObj} {S : Formula p A} {T : Formula p B} {h h' : Category.Hom A B}
    (eq : h = h') (d : Derivation S h T) : Derivation S h' T :=
  eq ▸ d

open Category in
/-- Identity derivation on a formula (Definition 1.2).
  id_X       = ax (id_D X)
  id_{f⁺S}   = f \ (id_S . f)
  id_{g⁻T}   = (g . id_T) / g -/
def identity {A : CObj} : (S : Formula p A) → Derivation S (id A) S
  | .atom X eq => by cases eq; exact castArrow p.map_id (.ax rfl rfl (id X))
  | .push f S => .divL f (castArrow (by simp [id_comp, comp_id]) (.mulR f (identity S)))
  | .pull g T => .divR g (castArrow (by simp [id_comp, comp_id]) (.mulL g (identity T)))

open Category in
/-- Cartesian lifting: f_S : S ⇒_f f⁺S -/
def cartLifting {A B : CObj} (f : Category.Hom A B) (S : Formula p A) :
    Derivation S f (.push f S) :=
  castArrow (id_comp f) (.mulR f (identity S))

open Category in
/-- Opcartesian lifting: g^T : g⁻T ⇒_g T -/
def opcartLifting {B C' : CObj} (g : Category.Hom B C') (T : Formula p C') :
    Derivation (.pull g T) g T :=
  castArrow (comp_id g) (.mulL g (identity T))

end Derivation

end Bif
