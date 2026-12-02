/-
  Focused proof search (Section 3) over the indexed `Formula` of Section 1,
  returning actual `Derivation`s.

  `iprove qi S h T : List (Derivation S h T)` — every element is a derivation
  of exactly the sequent asked for, checked by Lean. Focused search is a
  certified decision procedure for the sequent calculus, not a producer of
  transcripts that happen to look like proofs.

  This is a port of `Bif/Prover.hs` upstream, which — like the Lean port that
  preceded this one — searches over an unindexed formula type and records each
  step as inert data. Two things that version got for free have to be paid for
  here:

  * **Divisions carry their equation.** The focusing rules build a derivation
    over `comp σ g` when the goal is over `f`; the division enumerator must
    supply the proof that these agree, and `Derivation.castArrow` transports
    along it. Hence `divL σ f : List {g // comp σ g = f}` rather than
    `List arr`.
  * **The focus state is indexed.** `factLE a b c d` asks for `u` with
    `c = a;u` and `b = u;d`, so the two factorizations share endpoints but not
    the middle object, and `FState A B` existentially quantifies that object.

  `factLE` itself stays `Bool`-valued and proof-free: it only prunes the
  search, so it can change which derivations are found but never whether a
  returned one is valid. Soundness is structural; completeness is what the
  regression counts test.

  Not carried over from upstream: the experimental 2-cell phase (`cprove` /
  `Rule.cell`). The Section 1 calculus has no notion of a 2-cell, so there is
  nothing for it to build; `fprove` is called directly.
-/

import Bifibration.Alt

namespace Bif.Prover

open Category Derivation

variable {CObj : Type} [Category CObj] {DObj : Type} [Category DObj]

/-- Inversion-phase state: which side, if any, the previous focus phase acted
  on. `BotI` means "no constraint". -/
inductive IState where
  | LI | RI | BotI
  deriving Repr, DecidableEq

/-- Focus-phase state for a sequent from `A` to `B`: the factorization
  inherited from the previous focus phase. The middle object is existential —
  two factorizations of the same arrow need not agree on it. -/
inductive FState (CObj : Type) [Category CObj] : CObj → CObj → Type where
  | LF {A X B : CObj} : Hom A X → Hom X B → FState CObj A B
  | RF {A X B : CObj} : Hom A X → Hom X B → FState CObj A B
  | BotF {A B : CObj} : FState CObj A B

/-- The structure proof search needs on top of a category: enumerable
  factorizations, carrying the equation that makes them typecheck, plus the
  axioms of the generating functor `p`. -/
structure Search (CObj : Type) [Category CObj] (DObj : Type) [Category DObj]
    (p : CatFunctor DObj CObj) where
  /-- All `g` with `f = σ;g`. -/
  divL : {A B C : CObj} → (σ : Hom A B) → (f : Hom A C) → List {g : Hom B C // comp σ g = f}
  /-- All `g` with `f = g;τ`. -/
  divR : {A B C : CObj} → (f : Hom A C) → (τ : Hom B C) → List {g : Hom A B // comp g τ = f}
  /-- All `g` with `f = σ;g;τ`. -/
  divLR : {A B C D : CObj} → (σ : Hom A B) → (τ : Hom C D) → (f : Hom A D) →
    List {g : Hom B C // comp (comp σ g) τ = f}
  /-- `factLE a b c d` — is there `u` with `c = a;u` and `b = u;d`? Pruning
    only; never affects the validity of a derivation. -/
  factLE : {A X Y B : CObj} → Hom A X → Hom X B → Hom A Y → Hom Y B → Bool
  /-- The axiom rule: all derivations of an atomic sequent. -/
  axm : {X Y : DObj} → {A B : CObj} → (eqX : p.obj X = A) → (eqY : p.obj Y = B) →
    (h : Hom A B) → List (Derivation (Formula.atom X eqX) h (Formula.atom Y eqY))

namespace Search

variable {p : CatFunctor DObj CObj} (S : Search CObj DObj p)

/-- Carry an inversion state into the focus phase, tagging it with the
  factorization the inversion produced. -/
def toF {A X B : CObj} : IState → Hom A X → Hom X B → FState CObj A B
  | .LI, a, b => .LF a b
  | .RI, a, b => .RF a b
  | .BotI, _, _ => .BotF

/-- Is the new factorization `(c,d)` already subsumed by a stored *left*
  focus? (`stored ≤ new`.) -/
def blockedL {A Y B : CObj} : FState CObj A B → Hom A Y → Hom Y B → Bool
  | .LF a b, c, d => S.factLE a b c d
  | _, _, _ => false

/-- Is the new factorization `(a,b)` already subsumed by a stored *right*
  focus? (`new ≤ stored`.) -/
def blockedR {A X B : CObj} : FState CObj A B → Hom A X → Hom X B → Bool
  | .RF c d, a, b => S.factLE a b c d
  | _, _, _ => false

mutual

/-- Inversion mode. A `push` on the left and a `pull` on the right are
  invertible, so they are stripped eagerly: the corresponding `Derivation`
  rules are `divL` and `divR`, which *compute* the premise's arrow rather than
  factoring it, so no equation is needed here. -/
def iprove : IState → {A B : CObj} → (Fs : Formula p A) → (h : Hom A B) → (Ft : Formula p B) →
    List (Derivation Fs h Ft)
  | .BotI, _, _, .push pi Fs', f, .pull rho Ft' =>
      (fprove .BotF Fs' (comp (comp pi f) rho) Ft').map
        (fun d => .divL pi (.divR rho d))
  | qi, _, _, .push pi Fs', f, Ft =>
      (fprove (toF qi pi f) Fs' (comp pi f) Ft).map (fun d => .divL pi d)
  | qi, _, _, Fs, f, .pull rho Ft' =>
      (fprove (toF qi f rho) Fs (comp f rho) Ft').map (fun d => .divR rho d)
  | .BotI, _, _, Fs, f, Ft => fprove .BotF Fs f Ft
  | .LI, A, _, Fs, f, Ft => fprove (.LF (id A) f) Fs f Ft
  | .RI, _, B, Fs, f, Ft => fprove (.RF f (id B)) Fs f Ft
termination_by _ _ _ Fs _ Ft => (Fs.size + Ft.size, 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp [Formula.size]; try omega)
    | exact Prod.Lex.right _ (by omega)

/-- Focus mode. `Fs` is an atom or a `pull`, `Ft` an atom or a `push`, so a
  non-invertible rule is needed together with a factorization of the sequent
  arrow — and it is the factorization's equation that `castArrow` consumes. -/
def fprove : {A B : CObj} → FState CObj A B → (Fs : Formula p A) → (h : Hom A B) →
    (Ft : Formula p B) → List (Derivation Fs h Ft)
  | _, _, _, .atom X eqX, f, .atom Y eqY => S.axm eqX eqY f
  | _, _, qf, .pull sigma Fs', f, .push tau Ft' =>
      (S.divLR sigma tau f).flatMap (fun ⟨g, hg⟩ =>
        if !S.blockedL qf (comp sigma g) tau && !S.blockedR qf sigma (comp g tau) then
          (iprove .BotI Fs' g Ft').map (fun d => castArrow hg (.mulR tau (.mulL sigma d)))
        else []) ++
      (S.divL sigma f).flatMap (fun ⟨g, hg⟩ =>
        if !S.blockedR qf sigma g then
          (iprove .LI Fs' g (.push tau Ft')).map (fun d => castArrow hg (.mulL sigma d))
        else []) ++
      (S.divR f tau).flatMap (fun ⟨g, hg⟩ =>
        if !S.blockedL qf g tau then
          (iprove .RI (.pull sigma Fs') g Ft').map (fun d => castArrow hg (.mulR tau d))
        else [])
  | _, _, qf, .pull sigma Fs', f, Ft =>
      (S.divL sigma f).flatMap (fun ⟨g, hg⟩ =>
        if !S.blockedR qf sigma g then
          (iprove .LI Fs' g Ft).map (fun d => castArrow hg (.mulL sigma d))
        else [])
  | _, _, qf, Fs, f, .push tau Ft' =>
      (S.divR f tau).flatMap (fun ⟨g, hg⟩ =>
        if !S.blockedL qf g tau then
          (iprove .RI Fs g Ft').map (fun d => castArrow hg (.mulR tau d))
        else [])
  | _, _, _, _, _, _ => []
termination_by _ _ _ Fs _ Ft => (Fs.size + Ft.size, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (simp [Formula.size]; try omega)
    | exact Prod.Lex.right _ (by omega)

end

/-- Search on arbitrary formulas: normalize both sides to alternating form,
  search there, then transport the result back along the normalization
  isomorphism. The transport is two cuts, which is why this needs `Cut.lean`.

  `iprove` itself assumes its formulas are alternating — on a non-alternating
  formula it is still sound, but it under-counts, since the focusing rules
  never collapse a `push` under a `push`. This is the wrapper that makes the
  assumption true. -/
def prove {A B : CObj} (Fs : Formula p A) (h : Hom A B) (Ft : Formula p B) :
    List (Derivation Fs h Ft) :=
  (S.iprove .BotI (altOf Fs).frm h (altOf Ft).frm).map (fun d =>
    castArrow (by simp [id_comp, comp_id])
      (cutLR (altOf Fs).to (cutLR d (altOf Ft).fro)))

end Search

end Bif.Prover
