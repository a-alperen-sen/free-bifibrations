/-
  Alternating normal form for `Formula`, with its normalization isomorphism
  as a pair of derivations.

  Upstream's `altFrm` collapses adjacent `push`es and adjacent `pull`s into a
  single composite arrow. Typed, that is not enough: `altFrm S`
  is a *different formula* from `S`, so search on the normal form returns a
  `Derivation (altFrm S) h (altFrm T)`, not the `Derivation S h T` the caller
  asked for. What closes the gap is that the two are isomorphic in `Bif(p)`:
  there are derivations both ways over the identity arrow.

  So formula and derivations are built by one recursion, packaged in `AltOf`.
  Defining `altFrm` first and the derivations after would force a dependent
  match on `altFrm S'`, whose *value* occurs in the type of the result;
  building all three together never needs them related after the fact.

  Uses `cutLR` from `Cut.lean` — the cut *function*, which computes, and none
  of its unproven properties.
-/

import Bifibration.Cut

namespace Bif

open Category Derivation

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable {p : CatFunctor DObj CObj}

/-- Is the formula strictly alternating — no `push` directly under a `push`,
  no `pull` directly under a `pull`? This is the informal precondition of
  focused search, made checkable. -/
def Formula.isAlt : {A : CObj} → Formula p A → Bool
  | _, .atom _ _ => true
  | _, .push _ (.push _ _) => false
  | _, .push _ S => S.isAlt
  | _, .pull _ (.pull _ _) => false
  | _, .pull _ T => T.isAlt

/-- A formula together with its alternating normal form and the isomorphism
  between them, both halves over the identity arrow. -/
structure AltOf {A : CObj} (S : Formula p A) where
  /-- The alternating normal form. -/
  frm : Formula p A
  /-- `S ⇒_id frm`. -/
  to : Derivation S (id A) frm
  /-- `frm ⇒_id S`. -/
  fro : Derivation frm (id A) S

/-- Normalize a formula, building the isomorphism as we go.

  The `push`/`push` case is the interesting one. With `altOf S' = push g R'`,
  the normal form is `push (comp g f) R'`, and the forward map is the
  functoriality arrow `push g R' ⇒_f push (comp g f) R'`, namely
  `divL g (cartLifting (comp g f) R')`, cut after `to'`. Backwards, one cuts
  `cartLifting g R'` before `mulR f fro'`. The `pull` cases are dual, using
  `opcartLifting`. -/
def altOf : {A : CObj} → (S : Formula p A) → AltOf S
  | _, .atom X eq => ⟨.atom X eq, identity _, identity _⟩
  | _, .push f S' =>
      match altOf S' with
      | ⟨.push g R', to', fro'⟩ =>
          ⟨.push (comp g f) R',
           .divL f (castArrow (by simp [id_comp, comp_id])
             (cutLR to' (.divL g (cartLifting (comp g f) R')))),
           .divL (comp g f) (castArrow (by simp [id_comp, comp_id])
             (cutLR (cartLifting g R') (castArrow (id_comp f) (.mulR f fro'))))⟩
      | ⟨R, to', fro'⟩ =>
          ⟨.push f R,
           .divL f (castArrow (by simp [id_comp, comp_id]) (.mulR f to')),
           .divL f (castArrow (by simp [id_comp, comp_id]) (.mulR f fro'))⟩
  | _, .pull g T' =>
      match altOf T' with
      | ⟨.pull h R', to', fro'⟩ =>
          ⟨.pull (comp g h) R',
           .divR (comp g h) (castArrow (by simp [id_comp, comp_id])
             (cutLR (opcartLifting g T') (cutLR to' (opcartLifting h R')))),
           .divR g (castArrow (by simp [id_comp, comp_id])
             (cutLR (.divR h (opcartLifting (comp g h) R')) fro'))⟩
      | ⟨R, to', fro'⟩ =>
          ⟨.pull g R,
           .divR g (castArrow (by simp [id_comp, comp_id]) (.mulL g to')),
           .divR g (castArrow (by simp [id_comp, comp_id]) (.mulL g fro'))⟩

/-- The alternating normal form of a formula. -/
def Formula.alt {A : CObj} (S : Formula p A) : Formula p A := (altOf S).frm

/-- `isAlt` of a `push` does not look at the arrow, only at what is under it. -/
theorem isAlt_push_congr {A B B' : CObj} {f : Hom A B} {f' : Hom A B'}
    {S : Formula p A} : (Formula.push f S).isAlt = (Formula.push f' S).isAlt := by
  cases S <;> rfl

/-- Dually for `pull`. -/
theorem isAlt_pull_congr {A A' B : CObj} {g : Hom A B} {g' : Hom A' B}
    {T : Formula p B} : (Formula.pull g T).isAlt = (Formula.pull g' T).isAlt := by
  cases T <;> rfl

/-- Normalization does what it says: `altOf` lands in alternating form. This is
  the invariant `iprove` relies on, so it is what makes `Search.prove`'s
  normalization step meaningful rather than merely type-correct. -/
theorem isAlt_altOf : {A : CObj} → (S : Formula p A) → (altOf S).frm.isAlt = true
  | _, .atom _ _ => rfl
  | _, .push f S' => by
      have ih := isAlt_altOf S'
      unfold altOf
      split
      · rename_i _ g R' _ _ heq
        rw [heq] at ih
        exact isAlt_push_congr.trans ih
      · rename_i R to' fro' hne heq
        rw [heq] at ih
        clear heq
        cases R with
        | atom => rfl
        | push g R'' => exact (hne _ g R'' to' fro' rfl HEq.rfl HEq.rfl).elim
        | pull g T'' => exact ih
  | _, .pull g T' => by
      have ih := isAlt_altOf T'
      unfold altOf
      split
      · rename_i _ h R' _ _ heq
        rw [heq] at ih
        exact isAlt_pull_congr.trans ih
      · rename_i R to' fro' hne heq
        rw [heq] at ih
        clear heq
        cases R with
        | atom => rfl
        | pull h R'' => exact (hne _ h R'' to' fro' rfl HEq.rfl HEq.rfl).elim
        | push h S'' => exact ih
