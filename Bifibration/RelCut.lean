/-
  Cut as a *relation* (Section 1.6), rather than as the function of `Cut.lean`.

  `Cut α β γ` reads: *γ is a valid result of cutting α against β.* Nothing is
  computed and nothing reduces, which buys three things the functional version
  had to fight for (see the "Cut postmortem" in `CLAUDE.md`):

  * **No termination obligation.** An `inductive … : Prop` carries none;
    well-foundedness becomes the separate theorem `cut_total`, proved only
    where it is actually needed.
  * **Non-determinism is expressible.** When α ends in a left rule and β in a
    right rule, both `mulLLeft`/`divLLeft` and `mulRRight`/`divRRight` apply,
    so the same pair relates to two different results. Cut is a function only
    on `~`-classes; the relation admits both and defers the quotient.
  * **The output arrow is a free index.** The conclusion of each constructor
    lies over whatever arrow it lies over, with no definitional constraint
    threaded through a recursion. `cut_arrow` recovers `k = comp g h`
    afterwards, as an ordinary equation.

  Casts appear in exactly two constructors, `divLLeft` and `divRRight`, and
  only because `divL`/`divR` consume a premise over a *composite* arrow while
  the recursive result arrives over an associated-the-other-way one. Each
  carries its equation `hk` as an explicit field, discharged at construction
  time by `comp_assoc`.
-/

import Bifibration.Cut
import Bifibration.PermEquiv

namespace Bif

open Category Derivation

variable {CObj : Type} [Category CObj]
variable {DObj : Type} [Category DObj]
variable {p : CatFunctor DObj CObj}

/-- `Cut α β γ`: γ is an admissible result of cutting `α : S ⇒_g T` against
  `β : T ⇒_h U`. Three principal cases (`axax`, `mulRDivL`, `divRMulL`) and
  four commutative ones (`mulLLeft`, `divLLeft`, `mulRRight`, `divRRight`). -/
inductive Cut : {A B D : CObj} → {S : Formula p A} → {T : Formula p B} → {U : Formula p D} →
    {g : Hom A B} → {h : Hom B D} → {k : Hom A D} →
    Derivation S g T → Derivation T h U → Derivation S k U → Prop where
  /-- Principal: axiom against axiom — compose in `D`. -/
  | axax {X Y Z : DObj} {A B D : CObj} (eqX : p.obj X = A) (eqY eqY' : p.obj Y = B)
      (eqZ : p.obj Z = D) (δ : Hom X Y) (ε : Hom Y Z) :
      Cut (.ax eqX eqY δ) (.ax eqY' eqZ ε) (.ax eqX eqZ (comp δ ε))
  /-- Principal: `Rf⁺` meets `Lf⁺` — the cut formula `f⁺S'` disappears. -/
  | mulRDivL {A B C D : CObj} {S : Formula p A} {S' : Formula p B} {U : Formula p D}
      {h : Hom A B} {k : Hom C D} {m : Hom A D}
      (f : Hom B C) {α : Derivation S h S'} {β : Derivation S' (comp f k) U}
      {γ : Derivation S m U} :
      Cut α β γ → Cut (.mulR f α) (.divL f β) γ
  /-- Principal: `Rg⁻` meets `Lg⁻` — the cut formula `g⁻T'` disappears. -/
  | divRMulL {A B C D : CObj} {S : Formula p A} {T' : Formula p C} {U : Formula p D}
      {f : Hom A B} {h : Hom C D} {m : Hom A D}
      (g : Hom B C) {α : Derivation S (comp f g) T'} {β : Derivation T' h U}
      {γ : Derivation S m U} :
      Cut α β γ → Cut (.divR g α) (.mulL g β) γ
  /-- Commutative: `Lg⁻` on the left — push the cut under it. -/
  | mulLLeft {B C D E : CObj} {T : Formula p C} {T' : Formula p D} {U : Formula p E}
      {h : Hom C D} {j : Hom D E} {m : Hom C E}
      (g : Hom B C) {α : Derivation T h T'} {β : Derivation T' j U} {γ : Derivation T m U} :
      Cut α β γ → Cut (.mulL g α) β (.mulL g γ)
  /-- Commutative: `Lf⁺` on the left. `divL` wants its premise over `comp f _`,
    while the recursive result arrives over `comp (comp f g) j`; `hk` is the
    associativity that reconciles them. -/
  | divLLeft {A B C E : CObj} {S : Formula p A} {T : Formula p C} {U : Formula p E}
      {g : Hom B C} {j : Hom C E} {m : Hom A E}
      (f : Hom A B) {α : Derivation S (comp f g) T} {β : Derivation T j U}
      {γ : Derivation S m U} (hc : Cut α β γ) (hk : m = comp f (comp g j)) :
      Cut (.divL f α) β (.divL f (castArrow hk γ))
  /-- Commutative: `Rf⁺` on the right. -/
  | mulRRight {A B C D : CObj} {S : Formula p A} {T : Formula p B} {S' : Formula p C}
      {g : Hom A B} {h : Hom B C} {m : Hom A C}
      (f : Hom C D) {α : Derivation S g T} {β : Derivation T h S'} {γ : Derivation S m S'} :
      Cut α β γ → Cut α (.mulR f β) (.mulR f γ)
  /-- Commutative: `Rg⁻` on the right — dual to `divLLeft`, same cast. -/
  | divRRight {A B C E : CObj} {S : Formula p A} {T : Formula p B} {T₁ : Formula p E}
      {g : Hom A B} {h : Hom B C} {m : Hom A E}
      (g' : Hom C E) {α : Derivation S g T} {β : Derivation T (comp h g') T₁}
      {γ : Derivation S m T₁} (hc : Cut α β γ) (hk : m = comp (comp g h) g') :
      Cut α (.divR g' β) (.divR g' (castArrow hk γ))

/-- The result of a cut lies over the composite arrow: this is the statement
  that the functional `cut`'s return type got for free, recovered here as an
  ordinary equation, provable *after* the fact rather than maintained
  definitionally through the recursion. -/
theorem Cut.arrow_eq {A B D : CObj} {S : Formula p A} {T : Formula p B} {U : Formula p D}
    {g : Hom A B} {h : Hom B D} {k : Hom A D}
    {α : Derivation S g T} {β : Derivation T h U} {γ : Derivation S k U} :
    Cut α β γ → k = comp g h := by
  intro hc
  induction hc with
  | axax eqX eqY eqY' eqZ δ ε =>
      cases eqX; cases eqY; cases eqZ; exact p.map_comp δ ε
  | mulRDivL f _ ih => exact ih.trans (comp_assoc _ _ _).symm
  | divRMulL g _ ih => exact ih.trans (comp_assoc _ _ _)
  | mulLLeft g _ ih => exact congrArg _ ih |>.trans (comp_assoc _ _ _).symm
  | divLLeft f _ hk ih => rfl
  | mulRRight f _ ih => subst ih; exact comp_assoc _ _ _
  | divRRight g' _ hk ih => rfl

/-! ### Cut admissibility

  `cut_total` is the statement that every pair of composable derivations has
  *some* admissible cut. Its proof is the termination argument that
  `Cut.lean`'s `decreasing_by` had to carry inline — here it is discharged
  once, as a theorem, and the relation itself stays obligation-free.

  Structured exactly like `Cut.lean`: one helper per constructor of the *left*
  derivation, so that only type-compatible right cases ever have to be
  written. -/

mutual

/-- Left derivation is an axiom. -/
theorem cut_total_ax {X Y : DObj} {A B : CObj} (eqX : p.obj X = A) (eqY : p.obj Y = B)
    (δ : Hom X Y) : {C : CObj} → {h : Hom B C} → {U : Formula p C} →
    (β : Derivation (.atom Y eqY) h U) →
    ∃ (k : Hom A C) (γ : Derivation (.atom X eqX) k U), Cut (.ax eqX eqY δ) β γ
  | _, _, _, .ax eqY' eqZ ε => ⟨_, _, .axax eqX eqY eqY' eqZ δ ε⟩
  | _, _, _, .mulR f β =>
      match cut_total_ax eqX eqY δ β with
      | ⟨_, _, hc⟩ => ⟨_, _, .mulRRight f hc⟩
  | _, _, _, .divR g' β =>
      match cut_total_ax eqX eqY δ β with
      | ⟨_, _, hc⟩ => ⟨_, _, .divRRight g' hc (hc.arrow_eq.trans (comp_assoc _ _ _).symm)⟩
termination_by _ _ _ right => (1 + right.size, 0)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

/-- Left derivation is `Rf⁺`. Against `Lf⁺` this is the principal cut. -/
theorem cut_total_mulR {A B C : CObj} {S : Formula p A} {h : Hom A B} {S' : Formula p B}
    (f : Hom B C) (α : Derivation S h S') :
    {D : CObj} → {k : Hom C D} → {U : Formula p D} → (β : Derivation (.push f S') k U) →
    ∃ (m : Hom A D) (γ : Derivation S m U), Cut (.mulR f α) β γ
  | _, _, _, .divL _ β =>
      match cut_total_lr α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .mulRDivL f hc⟩
  | _, _, _, .mulR f' β =>
      match cut_total_mulR f α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .mulRRight f' hc⟩
  | _, _, _, .divR g' β =>
      match cut_total_mulR f α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .divRRight g' hc (hc.arrow_eq.trans (comp_assoc _ _ _).symm)⟩
termination_by _ _ _ right => (α.size + 1 + right.size, 0)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

/-- Left derivation is `Rg⁻`. Against `Lg⁻` this is the principal cut. -/
theorem cut_total_divR {A B C : CObj} {S : Formula p A} {f : Hom A B} {g : Hom B C}
    {T' : Formula p C} (α : Derivation S (comp f g) T') :
    {D : CObj} → {k : Hom B D} → {U : Formula p D} → (β : Derivation (.pull g T') k U) →
    ∃ (m : Hom A D) (γ : Derivation S m U), Cut (.divR g α) β γ
  | _, _, _, .mulL _ β =>
      match cut_total_lr α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .divRMulL g hc⟩
  | _, _, _, .mulR f' β =>
      match cut_total_divR α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .mulRRight f' hc⟩
  | _, _, _, .divR g' β =>
      match cut_total_divR α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .divRRight g' hc (hc.arrow_eq.trans (comp_assoc _ _ _).symm)⟩
termination_by _ _ _ right => (α.size + 1 + right.size, 0)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

/-- **Cut admissibility.** Every composable pair of derivations has an
  admissible cut. Dispatches on the left derivation's last rule; the two left
  rules commute past the cut for *any* right derivation. -/
theorem cut_total_lr : {A B C : CObj} → {S : Formula p A} → {g : Hom A B} → {T : Formula p B} →
    {h : Hom B C} → {U : Formula p C} → (α : Derivation S g T) → (β : Derivation T h U) →
    ∃ (k : Hom A C) (γ : Derivation S k U), Cut α β γ
  | _, _, _, _, _, _, _, _, .ax eqX eqY δ, β => cut_total_ax eqX eqY δ β
  | _, _, _, _, _, _, _, _, .mulR f α, β => cut_total_mulR f α β
  | _, _, _, _, _, _, _, _, .divR _ α, β => cut_total_divR α β
  | _, _, _, _, _, _, _, _, .mulL g α, β =>
      match cut_total_lr α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .mulLLeft g hc⟩
  | _, _, _, _, _, _, _, _, .divL f α, β =>
      match cut_total_lr α β with
      | ⟨_, _, hc⟩ => ⟨_, _, .divLLeft f hc (hc.arrow_eq.trans (comp_assoc _ _ _))⟩
termination_by _ _ _ _ _ _ _ _ left right => (left.size + right.size, 1)
decreasing_by all_goals (simp_wf; simp [Derivation.size]; try omega)

end

/-- Cut admissibility, in the form the paper states it: `α : S ⇒_g T` and
  `β : T ⇒_h U` compose, and the composite lies over `comp g h`. -/
theorem cut_total {A B C : CObj} {S : Formula p A} {g : Hom A B} {T : Formula p B}
    {h : Hom B C} {U : Formula p C} (α : Derivation S g T) (β : Derivation T h U) :
    ∃ γ : Derivation S (comp g h) U, Cut α β γ := by
  obtain ⟨k, γ, hc⟩ := cut_total_lr α β
  cases hc.arrow_eq
  exact ⟨γ, hc⟩

/-! ### Where this stops: `cut_unique` and Lemma 1.9

  `cut_total` went through on the first attempt, which is the reformulation
  paying off exactly as predicted: no `decreasing_by`, no cast threaded through
  a recursion, and the non-determinism of the commutative cases costs nothing
  because nothing has to choose.

  The *other* half does not go through, and the reason is worth recording
  precisely, because it is not the reason the postmortem predicted.

  Both remaining lemmas need **inversion** on `Cut` — given a `Cut` whose left
  or right derivation is a known constructor application, enumerate which
  constructors could have produced it:

  ```lean
  theorem cut_unique (h₁ : Cut α β γ₁) (h₂ : Cut α β γ₂) :
      PermEquiv (castArrow (h₁.arrow_eq.trans h₂.arrow_eq.symm) γ₁) γ₂

  theorem cut_perm_left (hp : PermEquiv α₁ α₂) (h₁ : Cut α₁ β γ₁) (h₂ : Cut α₂ β γ₂) :
      PermEquiv (castArrow (h₁.arrow_eq.trans h₂.arrow_eq.symm) γ₁) γ₂   -- Lemma 1.9
  ```

  `induction` and `cases` on a `Cut` whose derivation indices are *variables*
  both work — that is how `Cut.arrow_eq` is proved. But `cases` on a `Cut`
  whose derivation index is a constructor application fails:

  ```lean
  example ... (hc : Cut (.mulL g α) β γ) : True := by cases hc   -- ✗
  -- dependent elimination failed, failed to solve equation
  --   inst✝.3 g h = inst✝.3 h✝ f✝            (i.e. comp g h = comp h' f')
  ```

  The equation the unifier cannot solve is not about `Cut` at all. It is
  `comp g h = comp h' f'` — and `comp` is a class projection, not a
  constructor, so dependent elimination has nothing to invert. **Every**
  `Derivation` constructor puts a computed arrow in its conclusion's index
  (`comp f g` for the four rules, `eqX ▸ eqY ▸ p.map δ` for `ax`), so this
  blocks inversion at every constructor, not just at `ax`.

  So the postmortem's diagnosis was half right. Moving cut from a function to
  a relation does dissolve the blockers for *building* a cut. It does not
  dissolve them for *inverting* one, and inversion is what 1.9 needs. The
  obstruction lives one level lower than expected: in `Derivation`, not in
  `Cut`.

  The fix is the same free-index-plus-equation trick, applied to `Derivation`:

  ```lean
  | mulR {k : Hom A' B} (f : Hom A B) (α : Derivation S h S') (hk : k = comp h f) :
      Derivation S k (.push f S')
  ```

  — every arrow index a bare variable, every factorization a propositional
  field, `subst`ed in each branch after `cases`. That makes all of
  `Derivation`'s indices variables and inversion becomes routine.

  It is mechanical but not small: `Derivation.lean` and then all of
  `PermEquiv`, `Interpretation`, `Lemma15`, `Cut`, `Alt`, `Prover/Search`,
  `Prover/PTree` and `Prover/Ambi` move with it. That is the decision point,
  and it is a
  bigger commitment than the remaining budget. See `TODO.md`. -/

end Bif
