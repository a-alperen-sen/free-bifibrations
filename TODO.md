# TODO

Two threads. **Thread 1 — typed prover** (search returns `Derivation`) is
**done**: both concrete instances are real categories, the alternating normal
form and its isomorphism are proved, and the untyped layer is deleted.
**Thread 2 — relational cut** has `Cut`,
`Cut.arrow_eq` and `cut_total` (cut admissibility); Lemmas 1.9–1.12 are
blocked on a datatype change to `Derivation`, diagnosed below.

Settled, not happening: migrating the base category to Mathlib, and the
displayed-category contribution.

Settled, done: `Bifibration.dcomp_assoc`'s `HEq` is now a cast-based `=`. It
had been dropped, but the homogeneous statement already existed downstream as
`Lemma15.dcomp_assoc_eq`, so moving it into the structure was a ten-line
change that only *removed* code (`castDHom_heq` and the `eq_of_heq` bridge
are gone). Independent of the prover — nothing under `Prover/` imports
`Interpretation.lean`.

Also done: deleted the empty `CutProperties.lean`.

## Thread 1: typed prover — search returns `Derivation`

**Decision (level 2).** The prover should return derivations of the Section 1
calculus, not a separate `Proof` transcript. `Frm.lean` goes away and
`Formula.lean` takes its place, so search has the type

```lean
def iprove (qi : IState) {A B : CObj} (S : Formula p A) (h : Hom A B) (T : Formula p B) :
    List (Derivation S h T)
```

Every element of that list is a derivation of exactly the sequent asked for,
checked by Lean. This joins the two halves of the project: focused search
becomes a certified decision procedure for the calculus we already formalized,
and the OEIS counts become counts of *verified* derivations.

**Level 1 (indexing `Proof` by its own sequent) is skipped.** It was floated
as a waypoint, but `Derivation` subsumes an indexed `Proof` — the whole of
level 1's work would be deleted when level 2 lands, and it de-risks none of
the parts of level 2 that are actually hard (the category instances and
`altFrm`, below). Go direct.

### Status

Done, and building:

- [x] `Prover/Search.lean` — `Search` (proof-carrying `divL`/`divR`/`divLR`,
      `factLE`, `axm`), indexed `FState A B`, and the mutually recursive
      `iprove`/`fprove` returning `List (Derivation Fs h Ft)`.
- [x] `Prover/PTree.lean` — the Section 5.2 example as a real category:
      `TObj` (one object, arrows `Int` under addition) and `TAtom` (terminal),
      both with their laws proved, plus `tp : TAtom ⥤ TObj` and the `Search`
      instance.
- [x] `Prover/PTreeTests.lean` — A001700, A059481, A003517, A000588, A026014,
      A001792, A000589, A000590, the pair-counting sequence and equation
      (5.1), all recomputed by typed search; every count matches.
- [x] `Alt.lean` — alternating normal form, `isAlt`, the normalization
      isomorphism, and `Search.prove` (normalize, search, transport back).
- [x] `Prover/Ambi.lean` + `AmbiTests.lean` — Section 5.3 as a real category;
      A014307 and the `F[3,0]` / `F[4,0]` upset partitions, as derivations.
- [x] The untyped layer is deleted and `Bif.Prover.Typed` has become
      `Bif.Prover`.

Two things learned while building it:

- **Instance search keys on `Category.Hom` and never unfolds it.** `Hom A B`
  is definitionally `Int`, but the discrimination tree looks up
  `LE (Category.Hom …)`, finds nothing, and gives up before any unfolding
  could happen — so this is not fixed by reducibility. It *is* fixed by
  registering instances under that key: `PTree.lean` declares `OfNat`, `Add`,
  `Sub`, `LE`, `Decidable (· ≤ ·)` and `DecidableEq` on `Hom A B`, built from
  the one-line `toI` / `ofI`, so arrows take ordinary notation
  (`f - sigma`, `tprove S 0 T`) and the division proofs are `arr_ext (by simp; omega)`.
  `toI`/`ofI` survive only inside that block and at two genuine boundaries
  (`tp.map`, and `twordFrm` reading raw `Int` data). Any further concrete
  category needs its own such block; `Ambi.lean` needed only `DecidableEq`,
  since its arrows carry no arithmetic notation.
- **The 2-cell phase (`cprove`, `Rule.cell`) does not carry over.** The
  Section 1 calculus has no 2-cells, so there is nothing for it to build.
  Dropped from the typed version rather than faked.

### Remaining

Nothing. The thread is closed; what follows records how the last two pieces
went, because both taught something.

#### Order-preserving maps: the representation was the whole problem

The estimate was "genuine work — `seqOP` associativity and the identity laws
as real lemmas about the list representation". That was right about the cost
and wrong about where to pay it. Upstream stores a map `m → n` as its list of
**fibre sizes**, and composition is `partBy`: cut `f`'s fibre list into
consecutive blocks of the sizes `g` lists, and sum each block. Associativity
of that is "regroup a partition of a partition", and it is genuinely nasty.

Storing the list of **images** instead — length `m`, entries `< n`, weakly
increasing — makes composition

```lean
seq f g = ⟨f.idx.map (nth g.idx), …⟩
```

so `seq_assoc` is `List.map_map` plus a pointwise rewrite, `idm_seq` is
"reading a list off at its own indices returns it", and `seq_idm` is `map`
against a range. The two encodings describe the same maps. About 130 lines of
elementary lemmas about `nth`, `rngFrom` and `sortedFrom` pay for all three
laws plus the fact that `seq` preserves monotonicity, and they went in with no
backtracking.

The lesson is worth keeping: the fibre-size encoding is the right one for the
*paper*, where composition is described in prose and never computed with. It
is the wrong one for a formalization, and switching cost less than proving the
laws would have.

#### What is *not* proved about the instances

`factLE` is `Bool`-valued and proof-free, by design — it prunes the search, so
it can change which derivations are found but never whether a found one is
valid. And the enumerators (`allOPM`, `monoLists`) are not proved *exhaustive*:
`divL` returns arrows carrying `comp σ g = f`, so everything returned is
correct, but nothing says nothing was missed. That gap is exactly the
completeness stretch goal below, and it is why the OEIS counts remain evidence
rather than proof.

### The `altFrm` wrinkle — closed

`Alt.lean` builds the normal form and both halves of the isomorphism in one
recursion, packaged as

```lean
structure AltOf (S : Formula p A) where
  frm : Formula p A
  to  : Derivation S (id A) frm
  fro : Derivation frm (id A) S
```

so the formula and its two derivations are never related after the fact — the
dependent match on `altFrm S'` that the two-step version would need does not
arise. `Search.prove` then normalizes both sides, searches, and transports the
results back with two `cutLR`s. Both halves went in on the first attempt.

Also proved: `isAlt` (the alternating predicate, so the precondition is now
checkable rather than a comment) and `isAlt_altOf` — normalization really does
land in alternating form. The two `push`/`pull` congruence lemmas
(`isAlt_push_congr`, `isAlt_pull_congr`, "`isAlt` does not look at the arrow")
are what make that induction go through.

The regression test the wrinkle deserved is now in `PTreeTests.lean`:

```lean
#guard (tproveAlt (tord 2) 0 (twordFrm [-1, -1, 1, 1])).length == 0   -- raw search under-counts
#guard (tprove    (tord 2) 0 (twordFrm [-1, -1, 1, 1])).length == 1   -- normalizing search agrees
```

and the whole `dwords`-based half of `PTreeTests.lean` — A003517, A026014,
A001792, A000589, the pair-counting sequence, equation (5.1) — now runs on the
typed prover with identical counts.

## Stretch goal: completeness of focused search

Typed search is **sound by construction** — its return type is
`List (Derivation Fs h Ft)`, so a returned derivation cannot be invalid, and
there is nothing left to prove. Nothing currently establishes the converse.

Two statements, both open:

- **Completeness** — search misses nothing:
  ```lean
  theorem iprove_complete {A B : CObj} {S : Formula p A} {h : Hom A B} {T : Formula p B}
      (alt : Alternating S) (alt' : Alternating T) (d : Derivation S h T) :
      ∃ d' ∈ treeSearch.iprove .BotI S h T, PermEquiv d d'
  ```
- **Non-redundancy** — search does not enumerate the same morphism twice:
  distinct elements of the output list are not `~`-equivalent. This is what
  the `factLE` pruning exists for, and it is the half that would actually
  justify calling the output a list of *morphisms* of `Bif(p)` rather than of
  derivations.

The OEIS counts are joint evidence for both — miss a derivation and the
counts drop, double-count a `~`-class and they rise, and they agree with the
Haskell across ten sequences — but evidence is not proof.

**This depends on thread 2.** The standard focusing-completeness argument runs
through identity expansion and cut admissibility, and in this calculus
**Lemma 1.11 (η-expansion) is exactly the ingredient** that lets atomic axioms
suffice: `α ~ f\g (f_S · α)` for `α : f⁺S ⇒_g T` is the statement that a
derivation can always be re-expanded into focused shape. So the sensible order
is 1.9–1.12 first, completeness after — which is the one place where the two
threads genuinely meet, rather than merely coexisting.

The `Alternating` predicate and the proof that normalization establishes it
are **done** — `Formula.isAlt` and `isAlt_altOf` in `Alt.lean`. Completeness
would be stated against `S.isAlt = true`.

## Thread 2: cut as a relation

`RelCut.lean`.

- [x] Define `Cut` inductively, one constructor per cut case (three principal,
      four commutative), with the output arrow a **free index** and no
      definitional constraint. Non-determinism is explicit: a
      left-rule/right-rule pair relates to *both* results.
- [x] `Cut.arrow_eq` — `k = comp g h`, recovered afterwards as an ordinary
      equation. Casts appear in exactly two constructors (`divLLeft`,
      `divRRight`), each carrying its `comp_assoc` as an explicit field.
- [x] `cut_total` — cut admissibility. Went in first try, structured like
      `Cut.lean` (one helper per left constructor). Note the honest framing:
      `cutLR`, being a total function, was already a constructive proof of
      admissibility. What `cut_total` adds is that admissibility now holds of
      an *independently specified* relation — so the commutative cases'
      non-determinism is on the record, and `cut_unique` / 1.9–1.12 become
      well-formed statements rather than claims about one program's output.
- [ ] `cut_unique`, and Lemmas **1.9**, **1.10**, **1.11**, **1.12**.
      **Blocked** — see below.
- [ ] Bridge to the function: `Cut α β (cutLR α β)`. Needs proof-irrelevance
      plumbing for `cutLR`'s internal `castArrow`s; not attempted, and
      `cut_total` already gives everything the bridge was wanted for.

### Where it stops, and what would unblock it

The reformulation delivered exactly what was predicted for *constructing*
cuts, and nothing for *inverting* them — which is what 1.9 needs.

`induction`/`cases` on a `Cut` whose derivation indices are variables works
(that is how `arrow_eq` is proved). `cases` on a `Cut` whose derivation index
is a **constructor application** fails, at every constructor:

```lean
example ... (hc : Cut (.mulL g α) β γ) : True := by cases hc
-- dependent elimination failed, failed to solve equation
--   comp g h = comp h' f'
```

The equation is not about `Cut`. Every `Derivation` constructor puts a
*computed* arrow in its conclusion's index — `comp f g` for the four rules,
`eqX ▸ eqY ▸ p.map δ` for `ax` — and `comp` is a class projection, so
dependent elimination has nothing to invert. So the earlier postmortem's
diagnosis was half right: the blocker is real, but it lives in `Derivation`,
not in `Cut`, and moving cut to a relation cannot reach it.

**The fix**, and it is the same trick prescribed for `Cut` one level down:

```lean
| mulR {k : Hom A' B} (f : Hom A B) (α : Derivation S h S') (hk : k = comp h f) :
    Derivation S k (.push f S')
```

every arrow index a bare variable, every factorization a propositional field,
`subst`ed after `cases`. Then all of `Derivation`'s indices are variables and
inversion is routine.

**Cost, honestly.** Mechanical but wide: `Derivation.lean` first, then
`PermEquiv`, `Interpretation`, `Lemma15`, `Cut`, `Alt`, `Prover/Search`,
`Prover/PTree`, `Prover/Ambi` all move with it, and each constructor application in those
files gains an `hk` argument (usually `rfl`). Call it a full session before
anything builds again, and only *then* does the 1.9 attempt start. That is
past the remaining budget, so it is written down rather than begun — and it
is a good question for Zeilberger, since it is a design decision about the
core datatype, not a proof tactic.

## Port the Haskell prover (Section 3)

Source: `https://github.com/noamz/free-bifibrations`, `Bif/`. Target: a new,
**executable** layer under `Bifibration/Prover/`, namespace `Bif.Prover`,
independent of the dependently-typed `Formula`/`Derivation`.

### Ground rules

- As ported, the prover's `Frm ob arr` is unindexed — `dom`/`cod` come from
  the `FPCat` record, not from the type — and `Proof` is unindexed too. This
  was the right call for getting a faithful, running port, and is what
  thread 1 revisits.
- Everything must `#eval`. Correctness evidence is the OEIS-checked counts
  the Haskell tests assert, replayed as `#guard`. These counts also serve as
  the regression test for thread 1: reindexing must not move them.
- `Bif/Frm.hs` is **missing upstream**; `Frm` and `altFrm` are reconstructed
  from use sites and the paper. Flag the reconstruction to Zeilberger.

### Done

- [x] `Prover/Frm.lean` — `Frm` + `altFrm` (reconstructed; see below).
- [x] `Prover/Search.lean` — `Sequent`/`Rule`/`Proof`, `IState`/`FState`,
      `FPCat`, and `iprove`/`cprove`/`fprove`/`prove`.
- [x] `Prover/PTree.lean` + `PTreeTests.lean` — Section 5.2, all four `tests*`
      groups reproduced (A001700, A059481, A003517, A000588, A026014, A001792,
      A000589, A000590, and the 11 morphisms `treeS → treeT`).
- [x] `Prover/Ambi.lean` + `AmbiTests.lean` — Section 5.3, A014307 and the
      `F[3,0]` / `F[4,0]` upset partitions.
- [x] Modules added to `Bifibration.lean`; full build ≈ 5 s, tests included.

The `altFrm` reconstruction is **validated**: order-preserving maps do not
commute, and flipping either branch of `altFrm` changes the A014307 count at
`n = 5` from 226 to 222. The additive `PTree` instance cannot see the
difference, so `AmbiTests.lean` is what pins it down.

### Remaining

- [x] Make it typed — thread 1 above. Done; the untyped modules are gone.
- [ ] Ask Zeilberger to confirm the reconstructed `Frm.hs`, or to publish it.
      Less urgent than it was: typing *forces* the composition order that was
      the reconstruction's one real degree of freedom, and A014307 confirms
      the forced order is the intended one. What is still unconfirmed is
      whether upstream's `altFrm` normalizes in some way the paper does not
      describe.
- [ ] Optional upstream modules, in rough order of usefulness:
      `Pretty.hs` (formula/sequent/proof printing — would make `#eval` output
      readable, currently `Repr`), `Cell.hs` (a concrete 2-cell instance;
      `Search.lean` already carries the `cell` field and `cprove`),
      `PTreeDiags.hs` / `AmbiDiags.hs` (LaTeX/SVG output).
- [ ] Relating focused search to `Derivation` is thread 1 — no longer
      optional; it is the point.
- [ ] Optional: performance. Every division in `Ambi.lean` is a brute-force
      enumeration, as upstream; `F[5,0]` is out of reach. `F[4,0]` takes about
      five seconds, comparable to the untyped version it replaced.

### Original step list (kept as a record; the untyped modules it describes
were deleted once the typed layer covered them)

- [x] `Prover/Frm.lean` — `Frm ob arr = Atm | Push arr .. | Pull arr ..`,
      plus `altFrm`: collapse adjacent `Push`/`Push` and `Pull`/`Pull` into a
      single composite arrow, giving the strictly alternating normal form.
- [x] `Prover/Search.lean` — port `Prover.hs`:
  - [x] `Sequent`, `Rule` (`Invert | LFoc | LRFoc | RFoc | Cell`), `Proof`
        (`Done | Step`), `proofOf`, `toSequents`.
  - [x] `IState` / `FState` and the `i2f`, `isLF`, `isRF` helpers — the
        state that forbids re-doing a focus phase already subsumed by an
        earlier one.
  - [x] `FPCat ob arr cell`: `dom`, `cod`, `idArr`, `factLE`, `divLR`,
        `divL`, `divR`, `cell`, plus a `comp` field (Haskell takes
        composition from `Semigroup arr`; a field avoids typeclass plumbing).
  - [x] `iprove` / `cprove` / `fprove` / `prove`, mutually recursive.
        Termination: lex on `(Frm.size s + Frm.size t, phase)` with
        `iprove = 2 > cprove = 1 > fprove = 0`; `fprove` only recurses into
        strict subformulas, the other two pass the size through.
        Haskell's `fprove` is non-exhaustive — add the missing cases
        returning `[]`.
- [x] `Prover/PTree.lean` — port `PTree.hs` (Section 5.2, planar trees):
      `Frm Unit (Sum Int)` with the arithmetic `FPCat`, Dyck-word
      generation, `wordFrm`, `ord`, `line`, and the four `tests*` groups as
      `#guard` (A001700, A059481, A003517, A000588, A026014, A001792,
      A000589, A000590, and the 11 morphisms `treeS → treeT` from (5.1)).
- [x] `Prover/Ambi.lean` — port `Ambi.hs` (Section 5.3, order-preserving
      maps `OP`): `allOPs`, `seqOP`, the brute-force `FPCat`, `afrms`,
      `ambipos`, and the A014307 test. Lower priority; coordinate with
      Alizée, whose thesis is this example.
- [x] Add the new modules to `Bifibration.lean`.
