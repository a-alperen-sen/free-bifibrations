/-
  The planar-tree example (Section 5.2) as an actual category, so that typed
  search can run on it.

  Upstream (`Bif/PTree.hs`) gives this instance as a record of operations —
  arrows are `Int`, and nothing checks that they form a category. Here:

  * `C` is the one-object category whose arrows are the integers under
    addition (`id = 0`, `comp = (+)`), with its three laws proved;
  * `D` is the terminal category — one object, one arrow — since the only
    axiom of the tree instance is `n = 0`;
  * `p : D ⥤ C` sends the point to the point and the identity to `0`.

  `C` and `D` need distinct carrier types (`TObj`, `TAtom`) rather than both
  being `Unit`: two `Category Unit` instances would be ambiguous.

  `Hom A B` is *definitionally* `Int` but not *syntactically*. Instance search
  keys on the head symbol `Category.Hom` and never unfolds it, so `Int`'s own
  `≤`, `-` and numerals do not apply to arrows — not for lack of reducibility,
  but because the discrimination tree looks up `LE (Category.Hom …)` and finds
  nothing. The fix is to register instances under that key, which is what the
  block below does; `toI` / `ofI` are the single defeq step they are built
  from, and are not needed anywhere else.

  Since `TObj` has one object, the `Search` fields case their (implicit)
  objects down to `pt` first, which makes every arrow a `Hom pt pt` and the
  arithmetic homogeneous.
-/

import Bifibration.Prover.Search

namespace Bif.Prover

open Category Derivation

/-- The single object of the base category. -/
inductive TObj | pt
  deriving DecidableEq, Repr

/-- The single object of the generating category. -/
inductive TAtom | star
  deriving DecidableEq, Repr

/-- The base category: one object, arrows the integers under addition. -/
instance : Category TObj where
  Hom _ _ := Int
  id _ := 0
  comp f g := f + g
  id_comp f := Int.zero_add f
  comp_id f := Int.add_zero f
  comp_assoc f g h := Int.add_assoc f g h

/-- The generating category: terminal. -/
instance : Category TAtom where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- An arrow of the base category, as an integer. -/
def toI {A B : TObj} (f : Hom A B) : Int := f
/-- An integer, as an arrow of the base category. -/
def ofI {A B : TObj} (n : Int) : Hom A B := n

/-! Arrows *are* integers; these register that fact under the `Category.Hom`
key so ordinary notation works on them. -/

instance {A B : TObj} {n : Nat} : OfNat (Hom A B) n := ⟨ofI (OfNat.ofNat n)⟩
instance {A B : TObj} : Add (Hom A B) := ⟨fun x y => ofI (toI x + toI y)⟩
instance {A B : TObj} : Sub (Hom A B) := ⟨fun x y => ofI (toI x - toI y)⟩
instance {A B : TObj} : LE (Hom A B) := ⟨fun x y => toI x ≤ toI y⟩
instance {A B : TObj} (x y : Hom A B) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (toI x ≤ toI y))
instance {A B : TObj} : DecidableEq (Hom A B) := inferInstanceAs (DecidableEq Int)

/-- Two arrows are equal when their integers are. -/
theorem arr_ext {A B : TObj} {f g : Hom A B} (h : toI f = toI g) : f = g := h

@[simp] theorem toI_ofI {A B : TObj} (n : Int) : toI (ofI (A := A) (B := B) n) = n := rfl
@[simp] theorem toI_add {A B : TObj} (x y : Hom A B) : toI (x + y) = toI x + toI y := rfl
@[simp] theorem toI_sub {A B : TObj} (x y : Hom A B) : toI (x - y) = toI x - toI y := rfl
@[simp] theorem toI_le {A B : TObj} (x y : Hom A B) : (x ≤ y) = (toI x ≤ toI y) := rfl
@[simp] theorem toI_comp {A B C : TObj} (f : Hom A B) (g : Hom B C) :
    toI (comp f g) = toI f + toI g := rfl

/-- The generating functor: the point to the point, the identity to `0`. -/
def tp : CatFunctor TAtom TObj where
  obj _ := .pt
  map _ := ofI 0
  map_id := rfl
  map_comp _ _ := rfl

/-- Formulas of the tree instance. -/
abbrev TFormula := Formula tp TObj.pt

/-- The one atomic formula. -/
def tatm : TFormula := .atom .star rfl

/-- Search structure. Every division has at most one solution, obtained by
  subtraction; the guard is what supplies the equation `castArrow` consumes. -/
def treeSearch : Search TObj TAtom tp where
  divL := fun {A B C} sigma f => by
    cases A; cases B; cases C
    exact if h : sigma ≤ f then [⟨f - sigma, arr_ext (by simp at h ⊢; try omega)⟩] else []
  divR := fun {A B C} f tau => by
    cases A; cases B; cases C
    exact if h : tau ≤ f then [⟨f - tau, arr_ext (by simp at h ⊢; try omega)⟩] else []
  divLR := fun {A B C D} sigma tau f => by
    cases A; cases B; cases C; cases D
    exact if h : sigma + tau ≤ f then
        [⟨f - sigma - tau, arr_ext (by simp at h ⊢; try omega)⟩]
      else []
  factLE := fun {A X Y B} a b c d => by
    cases A; cases X; cases Y; cases B
    exact a ≤ c && d ≤ b && a + b == c + d
  axm := fun {X Y _ _} eqX eqY h => by
    cases eqX; cases eqY; cases X; cases Y
    exact if hh : 0 = h then [castArrow hh (.ax rfl rfl (Category.id TAtom.star))] else []

/-- Read a word as a formula: a positive step is a push, a negative step a
  pull of the absolute value. -/
def twordFrm : List Int → TFormula
  | [] => tatm
  | s :: w => if s > 0 then .push (ofI s) (twordFrm w) else .pull (ofI (-s)) (twordFrm w)

/-- The `n`th ordinal: the unique height-1 tree with `n` edges. Already
  strictly alternating, so typed search applies to it directly. -/
def tord (n : Nat) : TFormula :=
  twordFrm ((List.replicate n [(-1 : Int), 1]).flatten)

/-- All derivations of `S ⇒_n T` found by focused search, with no
  normalization: `S` and `T` must already be strictly alternating. -/
def tproveAlt (S : TFormula) (n : Hom TObj.pt TObj.pt) (T : TFormula) :
    List (Derivation S n T) :=
  treeSearch.iprove .BotI S n T

/-- All derivations of `S ⇒_n T`, for arbitrary `S` and `T`: normalizes both
  sides first and transports the results back. This is the typed counterpart
  of upstream's `tprove`. -/
def tprove (S : TFormula) (n : Hom TObj.pt TObj.pt) (T : TFormula) :
    List (Derivation S n T) :=
  treeSearch.prove S n T

/-- All right-to-left Dyck words with `n` up-steps, as lists of ±1. -/
def dwords : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 =>
      (List.range (n + 1)).flatMap fun k =>
        if h : k ≤ n then
          (dwords k).flatMap fun w1 =>
            (dwords (n - k)).map fun w2 => (-1) :: w1 ++ 1 :: w2
        else []
termination_by n => n
decreasing_by
  · omega
  · omega

/-- The unique height-`n` Dyck path with `2n` steps. -/
def tline (n : Nat) : TFormula := twordFrm [-(n : Int), (n : Int)]

/-- Number of morphisms into `T` from each `n`-edge tree, summed. -/
def tinseq (T : TFormula) (n : Nat) : Nat :=
  ((dwords n).map twordFrm).foldl (fun acc u => acc + (tprove u 0 T).length) 0

/-- Number of morphisms out of `T` into each `n`-edge tree, summed. -/
def toutseq (T : TFormula) (n : Nat) : Nat :=
  ((dwords n).map twordFrm).foldl (fun acc u => acc + (tprove T 0 u).length) 0

/-- The trees `S` and `T` of equation (5.1), Section 5.2. -/
def treeS : TFormula := twordFrm [-2, 2, -1, 1, -2, 1, -1, 2]
/-- See `treeS`. -/
def treeT : TFormula := twordFrm [-3, 2, -1, 2, -1, 1, -2, 2]

end Bif.Prover
