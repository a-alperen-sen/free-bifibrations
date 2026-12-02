/-
  Regression tests for the typed ambisimplicial prover — the counts of
  `tests1` in `Bif/Ambi.hs`, now over `Derivation`.

  `F[4,0]` is the slowest thing in the build, a few seconds, because every
  factorization is found by enumerating maps and filtering.
-/

import Bifibration.Prover.Ambi

namespace Bif.Prover

open Category

/-! ### Counting formulas up to alternating normal form

  A014307. Full run to `n = 6`: `[1,1,2,7,35,226,1787]`; `n = 6` alone takes
  noticeably longer, so the build checks up to `n = 5`.

  This is the test that pins down the composition order in `altOf`:
  order-preserving maps do not commute, and reversing either branch turns the
  `n = 5` count from 226 into 222. In the typed setting the order is in fact
  forced — `Formula.push f (.push g R)` can only collapse to
  `.push (comp g f) R`, since nothing else typechecks — so what this now
  confirms is that the *forced* order is the one the paper intends. -/

#guard (List.range 6).map (fun n => (afrmsAlt n 0).length) == [1, 1, 2, 7, 35, 226]

/-! ### The posets `F[n,0]`

  Each entry is the size of a principal upset `{t | s ≤ t}`, sorted. -/

#guard ((ambipos 3 0).map (fun p => p.2.length)).mergeSort (· ≤ ·)
       == [1, 2, 2, 2, 3, 3, 7]

#guard ((ambipos 4 0).map (fun p => p.2.length)).mergeSort (· ≤ ·)
       == [1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5,
           7, 7, 7, 7, 9, 9, 9, 9, 10, 10, 10, 10, 14, 14, 14, 35]

/-! ### The category laws are proved, not assumed

  Upstream supplies `comp`, `idArr`, `dom` and `cod` as record fields, with
  nothing checking that they form a category. Here they are the fields of a
  `Category` instance, so the laws below are discharged by the instance rather
  than by inspection. -/

example (f : Hom (AObj.mk 3) (AObj.mk 2)) : comp (id (AObj.mk 3)) f = f := id_comp f

example (f : Hom (AObj.mk 3) (AObj.mk 2)) (g : Hom (AObj.mk 2) (AObj.mk 4))
    (h : Hom (AObj.mk 4) (AObj.mk 1)) : comp (comp f g) h = comp f (comp g h) :=
  comp_assoc f g h

end Bif.Prover
