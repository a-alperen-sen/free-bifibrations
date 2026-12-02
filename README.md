# Formalizing Free Bifibrations in Lean 4

A Lean 4 formalization of the sequent calculus from "The free bifibration on a
functor" by Bryce Clarke, Gabriel Scherer, and Noam Zeilberger
([arXiv:2511.07314](https://arxiv.org/abs/2511.07314)).

Supervised by Prof. Noam Zeilberger, LIX (PARTOUT team), École Polytechnique.

## Status

Section 1 is formalized through **Lemma 1.5** (interpretation respects
permutation equivalence) — the original target — plus **cut admissibility**
(`cut_total` in `RelCut.lean`). The remaining cut properties (Lemmas 1.9–1.12)
are not proven; see below.

The Haskell focusing prover —
[`noamz/free-bifibrations`](https://github.com/noamz/free-bifibrations),
Section 3 of the paper — is **ported** under `Bifibration/Prover/`, and
reproduces every count the Haskell test suite asserts.

**Thread 1 — typed prover: done.** Focused search returns `Derivation S h T`,
so every proof it finds is checked by Lean against the Section 1 calculus, and
the OEIS counts are counts of *verified* derivations. `Alt.lean` supplies the
missing piece: the alternating normal form on `Formula` together with the
isomorphism `S ⇒_id altFrm S ⇒_id S` as a pair of derivations, so search on
arbitrary (non-alternating) formulas transports back to the sequent the caller
asked for. Both concrete instances are now genuine categories with their laws
proved — planar trees (`PTree.lean`) and order-preserving maps (`Ambi.lean`) —
and **the untyped layer has been deleted**: there is one prover, and it is
typed.

**Thread 2 — relational cut: partly done, with a clean diagnosis for the
rest.** `RelCut.lean` defines `Cut α β γ` ("γ is an admissible result of
cutting α against β") as an inductive `Prop`, proves `Cut.arrow_eq`
(`k = comp g h`, recovered after the fact rather than maintained through a
recursion) and proves **`cut_total`** — cut admissibility. The functional
`cutLR` already established admissibility (a total function of that type is a
constructive proof); what is new is that it is now a theorem about an
independently stated specification, so that the non-determinism of the
commutative cases is expressible and Lemmas 1.9–1.12 become statable at all. `cut_unique` and
Lemma 1.9 do **not** go through, and the obstruction turns out to sit one
level below where the earlier postmortem placed it: not in `Cut` but in
`Derivation`, every one of whose constructors puts a *computed* arrow
(`comp f g`, or `p.map δ` transported) in its conclusion's index. Inverting a
`Cut` on a known constructor therefore asks the elaborator to solve
`comp g h = comp h' f'`, and `comp` is a class projection, not a constructor.
Building cuts is fine; *inverting* them is not, and 1.9 needs inversion. The
fix — free arrow indices plus factorization equations throughout `Derivation`
— is mechanical but touches every module. `RelCut.lean` and `TODO.md` record
it in full.

Deliberately **not** happening: migrating the base category to Mathlib. (The
`HEq` in the displayed structure, once on the same list, turned out to be a
ten-line change and was done.)

## Design decisions

- **Category hand-rolled, no Mathlib.** `Category.lean` defines a minimal
  `Category` class and `CatFunctor` from scratch, keeping builds fast and the
  project dependency-free. A Mathlib migration was considered and dropped.

- **Diagrammatic composition order.** `comp f g` means "first f, then g",
  matching the paper. (Mathlib's `≫` is also diagrammatic.)

- **Formula indexed by base object.** `Formula p A` is a formula over object
  `A`; the index enforces well-sortedness by construction.

- **Derivation indexed by source, morphism, and target.** `Derivation S h T`
  represents `S ⇒_h T`. Indexing by the morphism `h` makes well-formedness
  automatic, at the cost of explicit `castArrow`s (transport along
  associativity of composition) when stating the permutation-equivalence
  generators. We chose localized cast pain over distributed `overMor`
  obligations.

- **Permutation equivalence is homogeneous.** `PermEquiv` relates two
  derivations over the same arrow; the four generators (1.2)–(1.5) handle
  regrouping via `castArrow` inside the constructors.

- **Bifibration axiomatized minimally** as a displayed category with
  pushforward/pullback and their universal properties (cancellation +
  uniqueness). `dcomp_assoc` states associativity as a *homogeneous* equation:
  its two sides sit over `comp (comp f g) h` and `comp f (comp g h)`, so the
  left-associated triple is transported along `comp_assoc` inside the
  structure rather than the axiom being stated with `HEq`. An instance then
  discharges a cast equality instead of a heterogeneous one, and no proof
  downstream needs `eq_of_heq`.

- **Cut exists both ways.** `Cut.lean` defines cut as five mutually recursive
  *functions* with a lexicographic termination measure; it computes, and
  `Alt.lean` uses it. `RelCut.lean` defines the same thing as an inductive
  `Prop` relating two derivations to an admissible result, with the output
  base arrow left a *free index* and `k = comp g h` recovered afterwards by
  `Cut.arrow_eq`. The relation drops the `decreasing_by` obligation
  (termination becomes the separate `cut_total` theorem, proved), removes the
  cast pressure from a dependent return type, and makes explicit that the
  composite is unique only up to permutation equivalence — when the left
  derivation ends in a left rule and the right in a right rule, both
  commutative constructors apply and the same pair relates to two different
  results. The cost is computational content: a relation cannot be `#eval`'d,
  and `Exists` admits no large elimination. Both forms are kept: the function
  for anything that must run, the relation for reasoning.

- **The prover searches over `Formula` and returns `Derivation`.** There is
  no separate transcript type. What a general category does not provide, and
  search does need, is *enumerable factorizations*; that is isolated in the
  `Search` structure, whose `divL`/`divR`/`divLR` return not arrows but
  arrows-with-their-equation (`{g // comp σ g = f}`), so the certificate
  search needs is produced by the instance rather than assumed. `factLE`
  stays `Bool`-valued and proof-free: it only prunes, so it can change which
  derivations are found but never whether a found one is valid.

- **Concrete instances are real categories.** `PTree.lean` and `Ambi.lean`
  each define their base and generating categories with `id_comp`, `comp_id`
  and `comp_assoc` proved, rather than supplying a record of operations the
  way the Haskell does. For order-preserving maps this drove the
  representation: upstream stores a map `m → n` as its list of *fibre sizes*,
  where composition is `partBy` (regroup a partition of a partition); storing
  the list of *images* instead makes composition `f.idx.map (nth g.idx)`, so
  associativity is `List.map_map` and the unit laws are `map` against a range.
  The two encodings describe the same maps; only one of them has tractable
  category laws.

- **Upstream's `Bif/Frm.hs` is missing from the repository**, so `altFrm` had
  to be reconstructed from its use sites and the paper. In the typed setting
  the reconstruction's one real degree of freedom — the composition order when
  two `push`es collapse — is *forced*: `push f (push g R)` can only become
  `push (comp g f) R`, since nothing else typechecks. The A014307 count in
  `AmbiTests.lean` confirms the forced order is the intended one (flipping it
  moves `n = 5` from 226 to 222); order-preserving maps do not commute, which
  is why the additive planar-tree instance cannot see the difference.

## File structure

```
Bifibration/
  Category.lean         Category class, CatFunctor structure
  Formula.lean          Formula inductive type (Section 1.1)
  Derivation.lean       Derivation type, identity, cartesian/opcartesian liftings
  PermEquiv.lean        Permutation equivalence (Section 1.5)
  Interpretation.lean   Bifibration structure, interpretation of formulas/derivations
  Lemma15.lean          Lemma 1.5 (interpretation respects permutation equivalence)
  Cut.lean              Cut / composition of derivations, as a function (Section 1.6)
  RelCut.lean           Cut as a relation; Cut.arrow_eq, cut_total (admissibility)
  Alt.lean              Alternating normal form + the normalization isomorphism
  Prover/                 (focused search — returns Derivations)
    Search.lean         Search structure, iprove / fprove / prove over Formula
    PTree.lean          Planar trees / Dyck words (Section 5.2) as a category
    PTreeTests.lean     A001700, A059481, A003517, A000588, A026014, A001792,
                        A000589, A000590, equation (5.1)
    Ambi.lean           Order-preserving maps (Section 5.3) as a category
    AmbiTests.lean      A014307, the posets F[3,0] and F[4,0]
```

## Progress

- [x] Project scaffold (Lake project, lean-toolchain)
- [x] Category infrastructure (Category class, CatFunctor structure)
- [x] Formula type (atom, push, pull — Section 1.1)
- [x] Derivation type (ax, divL, mulR, mulL, divR — Sections 1.2–1.3)
- [x] Identity derivations (Definition 1.2)
- [x] Cartesian and opcartesian liftings (f_S, g^T)
- [x] Permutation equivalence (Section 1.5)
- [x] Bifibration structure (displayed category + universal properties)
- [x] Interpretation of formulas and derivations (Section 1.4)
- [x] Lemma 1.5 (interpretation respects permutation equivalence)
- [x] Cut / composition, as a function (Section 1.6)
- [x] Prover: focused search (`iprove` / `fprove` / `prove`)
- [x] Prover: proof-carrying divisions, dependent focus state
- [x] Prover: search returning Section 1 `Derivation`s (certified search)
- [x] Prover: the planar-tree example as a real category, counts re-verified
- [x] Prover: normalization isomorphism `S ≅ altFrm S` as derivations (`Alt.lean`)
- [x] Prover: `isAlt` predicate + `isAlt_altOf` (normalization lands in normal form)
- [x] Prover: typed search on arbitrary formulas, all PTree OEIS counts reproduced
- [x] Cut as a relation (`RelCut.lean`), `Cut.arrow_eq`
- [x] **Cut admissibility** (`cut_total`)
- [x] Prover: order-preserving maps as a real category (`Ambi.lean`), with
      `seq` associativity and both unit laws proved
- [x] Prover: Section 5.3 counts (A014307, `F[3,0]`, `F[4,0]`) as derivations
- [x] Prover: **untyped layer retired** — one prover, typed
- [ ] (stretch) Completeness and non-redundancy of focused search
- [ ] `cut_unique` and Lemmas 1.9–1.12 — blocked on free-indexing `Derivation`
- [ ] Prover: pretty-printing, 2-cell instance, diagram output (optional)

## Building

```
lake build
```

Lean toolchain `leanprover/lean4:v4.15.0`, **no dependencies**. The build runs
the prover's regression tests (they are `#guard`s), so a green build means the
proof counts still match the Haskell prototype's; it takes about fifteen
seconds from clean.

To search interactively:

```lean
import Bifibration.Prover.PTree
open Bif.Prover
#eval (tprove treeS 0 treeT).length   -- 11, equation (5.1)

-- and the results really are derivations of the sequent asked for:
example : List (Derivation (tord 2) 0 (tord 2)) := tprove (tord 2) 0 (tord 2)
```

## References

- Paper: https://arxiv.org/abs/2511.07314 ([PDF](https://inria.hal.science/hal-05357986/document))
- Haskell prototype: https://github.com/noamz/free-bifibrations
