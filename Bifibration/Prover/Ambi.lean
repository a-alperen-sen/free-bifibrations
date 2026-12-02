/-
  Order-preserving maps (Section 5.3) as an actual category, so that typed
  search can run on the ambisimplicial example.

  Upstream (`Bif/Ambi.hs`) gives this instance as a record of operations over
  `OP`, the list of *fibre sizes* of a map, with nothing checking that they
  form a category. That representation is the natural one for the paper, but
  composition on it is "regroup a partition of a partition" (`partBy`), and
  the category laws are a fight.

  Here an order-preserving map `m → n` is instead the list of *images* of
  `0,…,m-1`: a list of length `m`, weakly increasing, with every entry `< n`.
  The two encodings are the same map written two ways, but in this one

      comp f g = f.idx.map (nth g.idx)

  so associativity is `List.map_map`, and the unit laws are `map` against a
  range. Everything below the category instance is the price of that: a dozen
  small lemmas about `nth`, `rngFrom` and `sortedFrom`.
-/

import Bifibration.Prover.Search

namespace Bif.Prover

open Category Derivation

/-! ## Lists as maps -/

/-- The `i`th entry of `l`, or `0` past the end. Used instead of `getD` so
  that every lemma below is one induction with no bounds side conditions. -/
def nth : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth l i

/-- `rngFrom s n = [s, s+1, …, s+n-1]`. -/
def rngFrom : Nat → Nat → List Nat
  | _, 0 => []
  | s, n + 1 => s :: rngFrom (s + 1) n

/-- `sortedFrom lo l` — `l` is weakly increasing, and bounded below by `lo`. -/
def sortedFrom : Nat → List Nat → Bool
  | _, [] => true
  | lo, a :: l => decide (lo ≤ a) && sortedFrom a l

theorem nth_mem : ∀ (l : List Nat) (i : Nat), i < l.length → nth l i ∈ l
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, 0, _ => List.mem_cons_self a l
  | a :: l, i + 1, h => List.mem_cons_of_mem a (nth_mem l i (Nat.lt_of_succ_lt_succ h))

theorem nth_map (φ : Nat → Nat) : ∀ (l : List Nat) (i : Nat), i < l.length →
    nth (l.map φ) i = φ (nth l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nth_map φ l i (Nat.lt_of_succ_lt_succ h)

theorem map_eq_of_mem {φ ψ : Nat → Nat} : ∀ (l : List Nat), (∀ x ∈ l, φ x = ψ x) →
    l.map φ = l.map ψ
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.map_cons, h a (List.mem_cons_self a l)]
      exact congrArg _ (map_eq_of_mem l fun x hx => h x (List.mem_cons_of_mem a hx))

theorem map_eq_self {φ : Nat → Nat} : ∀ (l : List Nat), (∀ x ∈ l, φ x = x) → l.map φ = l
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.map_cons, h a (List.mem_cons_self a l)]
      exact congrArg _ (map_eq_self l fun x hx => h x (List.mem_cons_of_mem a hx))

theorem length_rngFrom : ∀ (n s : Nat), (rngFrom s n).length = n
  | 0, _ => rfl
  | n + 1, s => congrArg (· + 1) (length_rngFrom n (s + 1))

theorem mem_rngFrom : ∀ (n s x : Nat), x ∈ rngFrom s n → s ≤ x ∧ x < s + n
  | 0, _, _, h => absurd h (List.not_mem_nil _)
  | n + 1, s, x, h => by
      rcases List.mem_cons.1 h with h | h
      · omega
      · have := mem_rngFrom n (s + 1) x h; omega

theorem nth_rngFrom : ∀ (n s i : Nat), i < n → nth (rngFrom s n) i = s + i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, s, 0, _ => rfl
  | n + 1, s, i + 1, h => by
      show nth (rngFrom (s + 1) n) i = s + (i + 1)
      rw [nth_rngFrom n (s + 1) i (Nat.lt_of_succ_lt_succ h)]; omega

theorem sortedFrom_rngFrom : ∀ (n s lo : Nat), lo ≤ s → sortedFrom lo (rngFrom s n) = true
  | 0, _, _, _ => rfl
  | n + 1, s, lo, h => by
      show (decide (lo ≤ s) && sortedFrom s (rngFrom (s + 1) n)) = true
      simp [h, sortedFrom_rngFrom n (s + 1) s (Nat.le_succ s)]

/-- Weakening the lower bound. -/
theorem sortedFrom_le : ∀ (l : List Nat) (lo lo' : Nat), lo' ≤ lo → sortedFrom lo l = true →
    sortedFrom lo' l = true
  | [], _, _, _, _ => rfl
  | a :: l, lo, lo', hle, h => by
      simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨Nat.le_trans hle h.1, h.2⟩

theorem le_nth : ∀ (l : List Nat) (lo i : Nat), sortedFrom lo l = true → i < l.length →
    lo ≤ nth l i
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: _, lo, 0, hs, _ => by
      simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1
  | a :: l, lo, i + 1, hs, h => by
      simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact Nat.le_trans hs.1 (le_nth l a i hs.2 (Nat.lt_of_succ_lt_succ h))

theorem nth_le_nth : ∀ (l : List Nat) (lo i j : Nat), sortedFrom lo l = true → i ≤ j →
    j < l.length → nth l i ≤ nth l j
  | [], _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => Nat.le_refl _
  | a :: l, lo, 0, j + 1, hs, _, h => by
      simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact le_nth l a j hs.2 (Nat.lt_of_succ_lt_succ h)
  | _ :: _, _, _ + 1, 0, _, hij, _ => absurd hij (Nat.not_succ_le_zero _)
  | a :: l, lo, i + 1, j + 1, hs, hij, h => by
      simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact nth_le_nth l a i j hs.2 (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ h)

/-- The image of a weakly increasing list under a map monotone on the range
  the list lives in is again weakly increasing. -/
theorem sortedFrom_map {φ : Nat → Nat} {N : Nat}
    (hm : ∀ i j : Nat, i ≤ j → j < N → φ i ≤ φ j) :
    ∀ (l : List Nat) (lo : Nat), sortedFrom lo l = true → (∀ x ∈ l, x < N) →
      sortedFrom (φ lo) (l.map φ) = true
  | [], _, _, _ => rfl
  | a :: l, lo, hs, hb => by
      simp only [sortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
      simp only [List.map_cons, sortedFrom, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hm lo a hs.1 (hb a (List.mem_cons_self a l)), ?_⟩
      exact sortedFrom_map hm l a hs.2 fun x hx => hb x (List.mem_cons_of_mem a hx)

theorem nth_append_length : ∀ (pre : List Nat) (a : Nat) (l : List Nat),
    nth (pre ++ a :: l) pre.length = a
  | [], _, _ => rfl
  | _ :: pre, a, l => nth_append_length pre a l

theorem map_nth_append : ∀ (l pre : List Nat),
    (rngFrom pre.length l.length).map (nth (pre ++ l)) = l
  | [], _ => rfl
  | a :: l, pre => by
      show nth (pre ++ a :: l) pre.length ::
        (rngFrom (pre.length + 1) l.length).map (nth (pre ++ a :: l)) = a :: l
      rw [nth_append_length]
      refine congrArg _ ?_
      have h := map_nth_append l (pre ++ [a])
      simpa using h

/-- A list is recovered by reading it off at its own indices. -/
theorem map_nth_self (l : List Nat) : (rngFrom 0 l.length).map (nth l) = l :=
  map_nth_append l []

/-! ## Order-preserving maps -/

/-- An order-preserving map `m → n`: the images of `0,…,m-1`, in order. -/
structure OPM (m n : Nat) where
  /-- The image list. -/
  idx : List Nat
  hlen : idx.length = m
  hbnd : ∀ x ∈ idx, x < n
  hsrt : sortedFrom 0 idx = true

namespace OPM

theorem ext {m n : Nat} : ∀ {f g : OPM m n}, f.idx = g.idx → f = g
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

instance {m n : Nat} : DecidableEq (OPM m n) := fun f g =>
  if h : f.idx = g.idx then .isTrue (ext h) else .isFalse fun he => h (he ▸ rfl)

theorem lt_len {m n : Nat} (f : OPM m n) {j : Nat} (h : j < m) : j < f.idx.length := by
  rw [f.hlen]; exact h

/-- `nth f.idx` is monotone wherever it is meaningful. -/
theorem mono {m n : Nat} (f : OPM m n) (i j : Nat) (hij : i ≤ j) (hj : j < m) :
    nth f.idx i ≤ nth f.idx j :=
  nth_le_nth f.idx 0 i j f.hsrt hij (f.lt_len hj)

/-- Identity: `[0, 1, …, n-1]`. -/
def idm (n : Nat) : OPM n n where
  idx := rngFrom 0 n
  hlen := length_rngFrom n 0
  hbnd x hx := by have := mem_rngFrom n 0 x hx; omega
  hsrt := sortedFrom_rngFrom n 0 0 (Nat.le_refl 0)

/-- Diagrammatic composition: `seq f g` is `f` then `g`. -/
def seq {m n k : Nat} (f : OPM m n) (g : OPM n k) : OPM m k where
  idx := f.idx.map (nth g.idx)
  hlen := by rw [List.length_map, f.hlen]
  hbnd x hx := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact g.hbnd _ (nth_mem g.idx y (g.lt_len (f.hbnd y hy)))
  hsrt :=
    sortedFrom_le _ _ 0 (Nat.zero_le _)
      (sortedFrom_map (N := n)
        (fun i j hij hj => nth_le_nth g.idx 0 i j g.hsrt hij (g.lt_len hj))
        f.idx 0 f.hsrt f.hbnd)

theorem idm_seq {m n : Nat} (f : OPM m n) : seq (idm m) f = f := by
  refine ext ?_
  show (rngFrom 0 m).map (nth f.idx) = f.idx
  have h := map_nth_self f.idx
  rwa [f.hlen] at h

theorem seq_idm {m n : Nat} (f : OPM m n) : seq f (idm n) = f := by
  refine ext ?_
  show f.idx.map (nth (rngFrom 0 n)) = f.idx
  exact map_eq_self f.idx fun x hx => by
    rw [nth_rngFrom n 0 x (f.hbnd x hx)]; omega

theorem seq_assoc {m n k l : Nat} (f : OPM m n) (g : OPM n k) (h : OPM k l) :
    seq (seq f g) h = seq f (seq g h) := by
  refine ext ?_
  show (f.idx.map (nth g.idx)).map (nth h.idx)
    = f.idx.map (nth (g.idx.map (nth h.idx)))
  rw [List.map_map]
  exact map_eq_of_mem f.idx fun x hx =>
    (nth_map (nth h.idx) g.idx x (g.lt_len (f.hbnd x hx))).symm

end OPM

/-! ## The two categories and the generating functor

  `C` is the category of order-preserving maps: objects are natural numbers,
  arrows `m → n` the maps above. `D` is *discrete* on the natural numbers,
  because the only axiom of the ambisimplicial instance is the identity
  (upstream: `ambiAxm m f n` fires exactly when `m = n` and every fibre of `f`
  is a singleton). `p` is the identity on objects.

  `AObj` and `AAtom` are one-field structures rather than both being `Nat`,
  for the same reason `TObj` and `TAtom` are distinct in `PTree.lean`: two
  `Category Nat` instances would be ambiguous. -/

/-- An object of the base category: a finite ordinal. -/
structure AObj where
  /-- The ordinal's size. -/
  n : Nat
deriving DecidableEq, Repr

/-- An object of the generating category. -/
structure AAtom where
  /-- The ordinal's size. -/
  n : Nat
deriving DecidableEq, Repr

instance : Category AObj where
  Hom A B := OPM A.n B.n
  id A := OPM.idm A.n
  comp f g := OPM.seq f g
  id_comp := OPM.idm_seq
  comp_id := OPM.seq_idm
  comp_assoc := OPM.seq_assoc

/-- The generating category is discrete. -/
instance : Category AAtom where
  Hom X Y := PLift (X = Y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

instance {A B : AObj} : DecidableEq (Hom A B) := inferInstanceAs (DecidableEq (OPM A.n B.n))

/-- The generating functor: the identity on objects, sending each identity to
  the identity map. -/
def ap : CatFunctor AAtom AObj where
  obj X := ⟨X.n⟩
  map {X _} f := f.down ▸ (Category.id (AObj.mk X.n))
  map_id := rfl
  map_comp := by
    rintro X Y Z ⟨rfl⟩ ⟨h⟩
    cases h
    exact (Category.id_comp _).symm

/-! ## Enumeration

  As upstream, every factorization is found by brute force: enumerate the
  maps of the right shape and keep those that compose correctly. The
  `Decidable` instance supplies the equation that `Search` demands as a
  proof, so nothing here is trusted. -/

/-- Weakly increasing lists of length `m` with entries in `[lo, n)`. -/
def monoLists : Nat → Nat → Nat → List (List Nat)
  | _, _, 0 => [[]]
  | lo, n, m + 1 => (rngFrom lo (n - lo)).flatMap fun i => (monoLists i n m).map (i :: ·)

/-- `l` as a map `m → n`, when it is one. -/
def mkOPM? (m n : Nat) (l : List Nat) : Option (OPM m n) :=
  if h : l.length = m ∧ (∀ x ∈ l, x < n) ∧ sortedFrom 0 l = true then
    some ⟨l, h.1, h.2.1, h.2.2⟩
  else none

/-- Every order-preserving map `m → n`. -/
def allOPM (m n : Nat) : List (OPM m n) := (monoLists 0 n m).filterMap (mkOPM? m n)

/-- Search structure: brute-force divisions, and the discrete axioms. -/
def ambiSearch : Search AObj AAtom ap where
  divL := fun {_ B C} σ f =>
    (allOPM B.n C.n).filterMap fun g =>
      if h : Category.comp σ g = f then some ⟨g, h⟩ else none
  divR := fun {A B _} f τ =>
    (allOPM A.n B.n).filterMap fun g =>
      if h : Category.comp g τ = f then some ⟨g, h⟩ else none
  divLR := fun {_ B C _} σ τ f =>
    (allOPM B.n C.n).filterMap fun g =>
      if h : Category.comp (Category.comp σ g) τ = f then some ⟨g, h⟩ else none
  factLE := fun {_ X Y _} a b c d =>
    (allOPM X.n Y.n).any fun u =>
      decide (c = Category.comp a u) && decide (b = Category.comp u d)
  axm := fun {X Y _ _} eqX eqY h => by
    cases eqX; cases eqY
    exact
      if hxy : X = Y then
        (if hh : ap.map (PLift.up hxy) = h then [castArrow hh (.ax rfl rfl (PLift.up hxy))]
         else [])
      else []

/-! ## The ambisimplicial instance

  Formulas over `k` are built from the atom `n` by `n - k` layers of faces and
  degeneracies, exactly as in `Ambi.lean`. -/

/-- Formulas over the ordinal `k`. -/
abbrev AFormula (k : Nat) := Formula ap (AObj.mk k)

/-- The atomic formula on the ordinal `n`. -/
def aatm (n : Nat) : AFormula n := .atom (AAtom.mk n) rfl

/-- The `i`th face `δᵢ : k → k+1`, as an image list: `i` is skipped. -/
def delIdx (i k : Nat) : List Nat := rngFrom 0 i ++ rngFrom (i + 1) (k - i)

/-- The `i`th degeneracy `σᵢ : k+1 → k`, as an image list: `i` is hit twice. -/
def sigIdx (i k : Nat) : List Nat := rngFrom 0 i ++ i :: i :: rngFrom (i + 1) (k - 1 - i)

/-- `δᵢ : k → k+1`, as a singleton list so that a bad index is simply absent
  rather than needing a side condition. -/
def adel (i k : Nat) : List (Hom (AObj.mk k) (AObj.mk (k + 1))) :=
  (mkOPM? k (k + 1) (delIdx i k)).toList

/-- `σᵢ : k+1 → k`. See `adel`. -/
def asig (i k : Nat) : List (Hom (AObj.mk (k + 1)) (AObj.mk k)) :=
  (mkOPM? (k + 1) k (sigIdx i k)).toList

/-! ### Deduplication

  `Formula` is an indexed family whose `push`/`pull` hide their middle object,
  so it has no derivable `DecidableEq`. Formulas are compared through a flat
  code instead; the arrow's image list plus its two endpoints determine it. -/

/-- A formula, flattened enough to be compared. -/
inductive ACode where
  | atm : Nat → ACode
  | psh : Nat → Nat → List Nat → ACode → ACode
  | pll : Nat → Nat → List Nat → ACode → ACode
deriving DecidableEq, Repr

/-- Flatten a formula. -/
def acode : {A : AObj} → Formula ap A → ACode
  | _, .atom X _ => .atm X.n
  | _, @Formula.push _ _ _ _ _ A B g S => .psh A.n B.n g.idx (acode S)
  | _, @Formula.pull _ _ _ _ _ A B g T => .pll A.n B.n g.idx (acode T)

/-- Keep the first element of each class under `key`. -/
def dedupOn {α : Type} (key : α → ACode) : List α → List α
  | [] => []
  | x :: xs => x :: dedupOn key (xs.filter fun y => key y != key x)
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- `F_{n,k}`: the formulas over `k` built from the atom `n`. -/
def afrms (n k : Nat) : List (AFormula k) :=
  if h : n = k then [h ▸ aatm n]
  else if _hk : k < n then
    (afrms n (k + 1)).flatMap (fun F =>
      (List.range (k + 1)).flatMap fun i =>
        (adel i k).map fun g => Formula.pull g F) ++
    (afrms n (k + 1)).flatMap (fun F =>
      (List.range k).flatMap fun i =>
        (asig i k).map fun g => Formula.push g F)
  else []
termination_by n - k
decreasing_by all_goals omega

/-- `F_{n,k}` up to alternating normal form: one representative per class. -/
def afrmsAlt (n k : Nat) : List (AFormula k) :=
  dedupOn acode ((afrms n k).map Formula.alt)

/-- All derivations of `S ⇒_f T`. -/
def aprove {j k : Nat} (S : AFormula j) (f : Hom (AObj.mk j) (AObj.mk k)) (T : AFormula k) :
    List (Derivation S f T) :=
  ambiSearch.prove S f T

/-- The poset `F[n,k]`, as the list of principal upsets. -/
def ambipos (n k : Nat) : List (AFormula k × List (AFormula k)) :=
  let fnk := afrmsAlt n k
  fnk.map fun S => (S, fnk.filter fun T => !(aprove S (Category.id (AObj.mk k)) T).isEmpty)

end Bif.Prover
