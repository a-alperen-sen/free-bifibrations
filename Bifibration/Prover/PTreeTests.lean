/-
  The planar-tree regression suite (Section 5.2) — `tests1`–`tests4` of
  `Bif/PTree.hs`.

  `tprove` returns `List (Derivation S n T)`, so every count below is a count
  of *derivations of the stated sequent*, each checked by Lean, rather than a
  count of transcripts. All of them agree with the Haskell and with OEIS.

  `tprove` normalizes both formulas to alternating form and transports the
  search results back along the isomorphism of `Alt.lean`; `tproveAlt` is the
  raw search, correct only on already-alternating input. The last group is the
  regression test for exactly that difference.
-/

import Bifibration.Prover.PTree

namespace Bif.Prover

/-! ### `tests1` — morphisms between ordinals -/

/- A001700. Full run to `n = 8`: `[1,3,10,35,126,462,1716,6435]`. -/
#guard (List.range 6).map (fun n => (tprove (tord (n + 1)) 0 (tord (n + 1))).length)
       == [1, 3, 10, 35, 126, 462]

/- A059481: the triangle of morphism counts `ord m → ord n`. -/
#guard (List.range 6).map (fun n => (List.range (n + 1)).map (fun m => (tprove (tord m) 0 (tord n)).length))
       == [[1], [1, 1], [1, 2, 3], [1, 3, 6, 10], [1, 4, 10, 20, 35], [1, 5, 15, 35, 70, 126]]

/- Morphisms between all pairs of trees with `n` edges in total; not in OEIS.
  Full run to `n = 10`: `[1,1,3,9,29,98,343,1232,4514,16803,63367]`. These
  formulas come from arbitrary Dyck words, so they are *not* alternating —
  this group is what `tproveAlt` could not compute. -/
#guard (List.range 6).map (fun n =>
         ((List.range (n + 1)).flatMap (fun k =>
           ((dwords k).map twordFrm).flatMap (fun u =>
             ((dwords (n - k)).map twordFrm).map (fun v => (tprove u 0 v).length)))).foldl (· + ·) 0)
       == [1, 1, 3, 9, 29, 98]

/-! ### `tests2` — out-degree sequences -/

/- A003517. Full run to 11 terms: `[0,0,1,6,27,110,429,1638,6188,23256,87210]`. -/
#guard (List.range 8).map (toutseq (twordFrm [-2, 1, -1, 2]))
       == [0, 0, 1, 6, 27, 110, 429, 1638]

/- A003517 again, from a different tree. -/
#guard (List.range 8).map (toutseq (twordFrm [-2, 2, -1, 1]))
       == [0, 0, 1, 6, 27, 110, 429, 1638]

/- A000588. Full run: `[0,0,1,7,35,154,637,2548,9996,38760,149226]`. -/
#guard (List.range 8).map (toutseq (twordFrm [-2, 1, -1, 1, -1, 2]))
       == [0, 0, 1, 7, 35, 154, 637, 2548]

/- A026014. Full run: `[0,0,1,6,28,119,483,1911,7448,28764,110466]`. -/
#guard (List.range 8).map (toutseq (twordFrm [-2, 2, -2, 2]))
       == [0, 0, 1, 6, 28, 119, 483, 1911]

/-! ### `tests3` — in-degree sequences -/

/- A001792 with a leading 1. -/
#guard (List.range 9).map (tinseq (twordFrm [-2, 1, -1, 2]))
       == [1, 1, 3, 8, 20, 48, 112, 256, 576]

/-! ### `tests4` — tall thin trees -/

/- A000589. Full run to 13 terms:
  `[0,0,0,0,0,1,11,77,440,2244,10659,48279,211508]`. -/
#guard (List.range 8).map (toutseq (tline 5))
       == [0, 0, 0, 0, 0, 1, 11, 77]

/- A000590. Full run to 13 terms:
  `[0,0,0,0,0,0,1,13,104,663,3705,19019,92092]`. -/
#guard (List.range 9).map (toutseq (tline 6))
       == [0, 0, 0, 0, 0, 0, 1, 13, 104]

/-! ### The example of Section 5.2 -/

/- Equation (5.1): there are 11 morphisms `S → T`. -/
#guard (tprove treeS 0 treeT).length == 11

/-! ### Normalization

  `[-1,-1,1,1]` is not alternating; it normalizes to `[-2,2]`. Raw search sees
  no rule that collapses a `pull` under a `pull`, so it under-counts — the
  first two lines differ. `tprove` normalizes, and gets both right. -/

#guard (tproveAlt (tord 2) 0 (twordFrm [-1, -1, 1, 1])).length == 0
#guard (tprove    (tord 2) 0 (twordFrm [-1, -1, 1, 1])).length == 1
#guard (tprove (twordFrm [-1, -1, 1, 1]) 0 (tord 2)).length
       == (tprove (tline 2) 0 (tord 2)).length

/-! ### What the typing buys -/

/-- Search hands back derivations of exactly the sequent asked for. The
  elaborator checks this; there is nothing to run. -/
example : List (Derivation (tord 2) 0 (tord 2)) := tprove (tord 2) 0 (tord 2)

/-- And normalization really does produce alternating formulas. -/
example : (altOf (twordFrm [-1, -1, 1, 1])).frm.isAlt = true :=
  isAlt_altOf _

end Bif.Prover
