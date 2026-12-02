/-
  Interpretation of formulas and derivations in a bifibration (Section 1.4).

  Defines:
  - `Bifibration`: displayed category over C with pushforward/pullback
  - `BifibMorphism`: a map θ : D → E compatible with p
  - `interpFormula`: interpretation of formulas
  - `interpDeriv`: interpretation of derivations
-/

import Bifibration.Derivation

namespace Bif

/-- A bifibration over C, axiomatized as a displayed category with pushforward
  and pullback satisfying universal properties. Only includes axioms needed
  for interpretation and Lemma 1.5. -/
structure Bifibration (CObj : Type) [Category CObj] where
  /-- Objects of the total category, indexed by base objects -/
  Obj : CObj → Type
  /-- Displayed morphisms, indexed by base arrows -/
  DHom : {A B : CObj} → Obj A → Category.Hom A B → Obj B → Type
  /-- Composition of displayed morphisms over composed base arrows -/
  dcomp : {A B C : CObj} → {f : Category.Hom A B} → {g : Category.Hom B C} →
          {S : Obj A} → {T : Obj B} → {U : Obj C} →
          DHom S f T → DHom T g U → DHom S (Category.comp f g) U
  /-- Associativity of displayed composition.

    The two sides sit over `comp (comp f g) h` and `comp f (comp g h)`, which
    are only propositionally equal, so the equation cannot be stated
    homogeneously as it stands. Rather than fall back on `HEq`, we resolve the
    associativity *inside* the structure: transport the left-associated triple
    along `comp_assoc` (this is `castDHom`, which is only definable once the
    structure is complete, so it appears here as a bare `▸`) and state an
    ordinary `=`.

    This is what an instance has to prove, and a cast equality is markedly
    less painful to discharge than an `HEq`. -/
  dcomp_assoc : {A B C D : CObj} →
    {f : Category.Hom A B} → {g : Category.Hom B C} → {h : Category.Hom C D} →
    {S : Obj A} → {T : Obj B} → {U : Obj C} → {V : Obj D} →
    (α : DHom S f T) → (β : DHom T g U) → (γ : DHom U h V) →
    Category.comp_assoc f g h ▸ dcomp (dcomp α β) γ = dcomp α (dcomp β γ)
  -- Pushforward (opcartesian structure) --
  /-- Pushforward object: f⁺S -/
  pushObj : {A B : CObj} → Category.Hom A B → Obj A → Obj B
  /-- Opcartesian lifting: S → f⁺S over f -/
  pushArr : {A B : CObj} → (f : Category.Hom A B) → (S : Obj A) →
            DHom S f (pushObj f S)
  /-- Left division: given α : S → T over fg, the unique f⁺S → T over g -/
  pushDiv : {A B C : CObj} → {S : Obj A} → {T : Obj C} →
            (f : Category.Hom A B) → {g : Category.Hom B C} →
            DHom S (Category.comp f g) T → DHom (pushObj f S) g T
  /-- Cancellation: pushArr f S ; pushDiv f α = α -/
  pushDiv_cancel : {A B C : CObj} → {S : Obj A} → {T : Obj C} →
            (f : Category.Hom A B) → {g : Category.Hom B C} →
            (α : DHom S (Category.comp f g) T) →
            dcomp (pushArr f S) (pushDiv f α) = α
  /-- Uniqueness: pushDiv f is the only morphism satisfying cancellation -/
  pushDiv_unique : {A B C : CObj} → {S : Obj A} → {T : Obj C} →
            (f : Category.Hom A B) → {g : Category.Hom B C} →
            (α : DHom S (Category.comp f g) T) →
            (β : DHom (pushObj f S) g T) →
            dcomp (pushArr f S) β = α → β = pushDiv f α
  -- Pullback (cartesian structure) --
  /-- Pullback object: g⁻T -/
  pullObj : {B C : CObj} → Category.Hom B C → Obj C → Obj B
  /-- Cartesian lifting: g⁻T → T over g -/
  pullArr : {B C : CObj} → (g : Category.Hom B C) → (T : Obj C) →
            DHom (pullObj g T) g T
  /-- Right division: given α : S → T over fg, the unique S → g⁻T over f -/
  pullDiv : {A B C : CObj} → {S : Obj A} → {T : Obj C} →
            {f : Category.Hom A B} → (g : Category.Hom B C) →
            DHom S (Category.comp f g) T → DHom S f (pullObj g T)
  /-- Cancellation: pullDiv g α ; pullArr g T = α -/
  pullDiv_cancel : {A B C : CObj} → {S : Obj A} → {T : Obj C} →
            {f : Category.Hom A B} → (g : Category.Hom B C) →
            (α : DHom S (Category.comp f g) T) →
            dcomp (pullDiv g α) (pullArr g T) = α
  /-- Uniqueness: pullDiv g is the only morphism satisfying cancellation -/
  pullDiv_unique : {A B C : CObj} → {S : Obj A} → {T : Obj C} →
            {f : Category.Hom A B} → (g : Category.Hom B C) →
            (α : DHom S (Category.comp f g) T) →
            (β : DHom S f (pullObj g T)) →
            dcomp β (pullArr g T) = α → β = pullDiv g α

/-- Transport a displayed morphism along a base arrow equality. -/
def Bifibration.castDHom {CObj : Type} [Category CObj] (E : Bifibration CObj)
    {A B : CObj} {S : E.Obj A} {T : E.Obj B} {h h' : Category.Hom A B}
    (eq : h = h') (α : E.DHom S h T) : E.DHom S h' T :=
  eq ▸ α

/-- A morphism θ from the input functor p : D → C to a bifibration E over C.
  Maps D-objects to E-objects over the same base, and D-arrows to E-arrows
  over the same base arrow. -/
structure BifibMorphism {CObj : Type} [Category CObj] {DObj : Type} [Category DObj]
    (p : CatFunctor DObj CObj) (E : Bifibration CObj) where
  obj : (X : DObj) → E.Obj (p.obj X)
  map : {X Y : DObj} → (δ : Category.Hom X Y) → E.DHom (obj X) (p.map δ) (obj Y)

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable {p : CatFunctor DObj CObj}

/-- Interpretation of a formula in a bifibration (Section 1.4).
  ⟦X⟧ = θ(X), ⟦f⁺S⟧ = f⁺⟦S⟧, ⟦g⁻T⟧ = g⁻⟦T⟧. -/
def interpFormula (E : Bifibration CObj) (θ : BifibMorphism p E)
    {A : CObj} : Formula p A → E.Obj A
  | .atom X eq => eq ▸ θ.obj X
  | .push f S => E.pushObj f (interpFormula E θ S)
  | .pull g T => E.pullObj g (interpFormula E θ T)

/-- Interpretation of a derivation in a bifibration (Section 1.4).
  ⟦δ⟧ = θ(δ), ⟦α.f⟧ = ⟦α⟧;f_⟦S⟧, ⟦f\α⟧ = f\⟦α⟧,
  ⟦g.α⟧ = g^⟦T⟧;⟦α⟧, ⟦α/g⟧ = ⟦α⟧/g. -/
def interpDeriv (E : Bifibration CObj) (θ : BifibMorphism p E)
    {A B : CObj} {S : Formula p A} {h : Category.Hom A B} {T : Formula p B} :
    Derivation S h T → E.DHom (interpFormula E θ S) h (interpFormula E θ T)
  | .ax eqX eqY δ => by cases eqX; cases eqY; exact θ.map δ
  | .mulR f α => E.dcomp (interpDeriv E θ α) (E.pushArr f _)
  | .divL f α => E.pushDiv f (interpDeriv E θ α)
  | .mulL g α => E.dcomp (E.pullArr g _) (interpDeriv E θ α)
  | .divR g α => E.pullDiv g (interpDeriv E θ α)

/-- Interpretation commutes with castArrow: interpreting a cast derivation
  is the same as casting the interpretation. -/
theorem interpDeriv_castArrow (E : Bifibration CObj) (θ : BifibMorphism p E)
    {A B : CObj} {S : Formula p A} {T : Formula p B} {h h' : Category.Hom A B}
    (eq : h = h') (d : Derivation S h T) :
    interpDeriv E θ (Derivation.castArrow eq d) = E.castDHom eq (interpDeriv E θ d) := by
  cases eq; rfl

end Bif
