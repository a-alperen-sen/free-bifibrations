/-
  Lemma 1.5 (paper): interpretation in any bifibration respects
  permutation equivalence.

  Proof: induction on `PermEquiv`. The four generating equations each
  hold in any bifibration: (1.2) is associativity of displayed
  composition; (1.3)–(1.5) follow from uniqueness of left/right
  division (Proposition 1.3 of the paper).
-/

import Bifibration.Interpretation
import Bifibration.PermEquiv

namespace Bif

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable {p : CatFunctor DObj CObj}

namespace Bifibration

variable (E : Bifibration CObj)

/-- Casting along `eq.symm` undoes casting along `eq`. -/
@[simp] theorem castDHom_castDHom_symm
    {A B : CObj} {S : E.Obj A} {T : E.Obj B}
    {h h' : Category.Hom A B} (eq : h = h') (α : E.DHom S h T) :
    E.castDHom eq.symm (E.castDHom eq α) = α := by
  cases eq; rfl

/-- Casting along `eq` undoes casting along `eq.symm`. -/
@[simp] theorem castDHom_symm_castDHom
    {A B : CObj} {S : E.Obj A} {T : E.Obj B}
    {h h' : Category.Hom A B} (eq : h = h') (α : E.DHom S h' T) :
    E.castDHom eq (E.castDHom eq.symm α) = α := by
  cases eq; rfl

/-- Associativity of displayed composition, phrased with `castDHom`.

  This is the structure's `dcomp_assoc` field verbatim — `castDHom eq` is by
  definition `eq ▸ _` — kept under its own name because that is how every
  proof below wants to see it. -/
theorem dcomp_assoc_eq
    {A B C D : CObj}
    {f : Category.Hom A B} {g : Category.Hom B C} {h : Category.Hom C D}
    {S : E.Obj A} {T : E.Obj B} {U : E.Obj C} {V : E.Obj D}
    (α : E.DHom S f T) (β : E.DHom T g U) (γ : E.DHom U h V) :
    E.castDHom (Category.comp_assoc f g h) (E.dcomp (E.dcomp α β) γ) =
      E.dcomp α (E.dcomp β γ) :=
  E.dcomp_assoc α β γ

/-- Mirror of `dcomp_assoc_eq`: the right-associated triple equals the
  left-associated one cast along `comp_assoc.symm`. -/
theorem dcomp_assoc_eq_symm
    {A B C D : CObj}
    {f : Category.Hom A B} {g : Category.Hom B C} {h : Category.Hom C D}
    {S : E.Obj A} {T : E.Obj B} {U : E.Obj C} {V : E.Obj D}
    (α : E.DHom S f T) (β : E.DHom T g U) (γ : E.DHom U h V) :
    E.dcomp (E.dcomp α β) γ =
      E.castDHom (Category.comp_assoc f g h).symm (E.dcomp α (E.dcomp β γ)) := by
  rw [← dcomp_assoc_eq, castDHom_castDHom_symm]

end Bifibration

open Bifibration in
/-- **Lemma 1.5.** Interpretation in any bifibration respects permutation
  equivalence: if `α₁ ~ α₂`, then `⟦α₁⟧ = ⟦α₂⟧`. -/
theorem interpDeriv_permEquiv {E : Bifibration CObj} (θ : BifibMorphism p E)
    {A B : CObj} {S : Formula p A} {T : Formula p B} {h : Category.Hom A B}
    {α₁ α₂ : Derivation S h T} (eq : PermEquiv α₁ α₂) :
    interpDeriv E θ α₁ = interpDeriv E θ α₂ := by
  induction eq with
  | assocML f h α =>
      -- ⟦(f.α).h⟧ = (f.α);h_;  RHS is a cast of f.(α.h)
      simp only [interpDeriv, interpDeriv_castArrow]
      exact dcomp_assoc_eq_symm E _ _ _
  | commDivLMulR f h α =>
      -- LHS = dcomp (pushDiv f ⟦α⟧) (pushArr h _)
      -- RHS = pushDiv f (castDHom comp_assoc (dcomp ⟦α⟧ (pushArr h _)))
      simp only [interpDeriv, interpDeriv_castArrow]
      apply E.pushDiv_unique
      rw [← dcomp_assoc_eq, E.pushDiv_cancel]
  | commMulLDivR f h α =>
      -- LHS = pullDiv h (castDHom comp_assoc.symm (dcomp (pullArr f _) ⟦α⟧))
      -- RHS = dcomp (pullArr f _) (pullDiv h ⟦α⟧)
      simp only [interpDeriv, interpDeriv_castArrow]
      symm
      apply E.pullDiv_unique
      rw [dcomp_assoc_eq_symm, E.pullDiv_cancel]
  | commDivLDivR f h α =>
      -- LHS = pullDiv h (pushDiv f ⟦α⟧)
      -- RHS = pushDiv f (pullDiv h (castDHom comp_assoc.symm ⟦α⟧))
      simp only [interpDeriv, interpDeriv_castArrow]
      symm
      apply E.pullDiv_unique
      apply E.pushDiv_unique
      rw [← dcomp_assoc_eq, E.pushDiv_cancel, E.pullDiv_cancel,
          castDHom_symm_castDHom]
  | congMulR f _ ih => simp only [interpDeriv]; rw [ih]
  | congDivL f _ ih => simp only [interpDeriv]; rw [ih]
  | congMulL g _ ih => simp only [interpDeriv]; rw [ih]
  | congDivR g _ ih => simp only [interpDeriv]; rw [ih]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Bif
