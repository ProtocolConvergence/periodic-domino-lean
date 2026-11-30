# Undecidability of the Periodic Domino Problem when south and east are indistinguishable

No algorithm decides whether a finite Wang tile set admits a tiling of the integer plane with positive row and column periods.
The problem remains undecidable even when the tiles are restricted to be: NW-deterministic, NW-commutative, SE-identical, parent-incompatible, and grandparent-incompatible.
The last two are motivated by [CircLife](https://grencez.dev/2019/circlife-20190310/), a one-dimensional local rewriting system on a ring.

```lean
import PeriodicDomino
open PeriodicDomino.Wang

#check halting_manyOne
#check restricted_undecidable
```

If the south-edge colors of two distinct rows agree along translated eastward rays, use `hasPeriodicTiling_of_matching_row_rays`.
The traces need not themselves be periodic.
For westward rays starting at columns `a` and `b`, apply the same lemma to `hf.mirror` at `-a` and `-b`, then use `(hasPeriodicTiling_mirror_iff s).mp` to return to the original tile set.

[`Symmetry.lean`](PeriodicDomino/Symmetry.lean) contains the square symmetries used in the westward-ray and column examples in [`Audit.lean`](Audit.lean).
The reduction also uses transposition: when the source period is horizontal, it turns matching columns into matching rows before the nine-tile encoding.
A clockwise quarter-turn (`hf.rotate`) and a left-right reflection (`hf.mirror`) generate all eight square symmetries.
Their composition `hf.transpose` exchanges rows and columns; for example, an east-edge trace down a column becomes a south-edge trace along a row.
`hasPeriodicTiling_rotate_iff`, `hasPeriodicTiling_mirror_iff`, and `hasPeriodicTiling_transpose_iff` transfer torus tilability back to the original tile set.
These equivalences transform the whole tile set, not individual tiles independently.

For a downstream undecidability proof, compose `halting_manyOne` with your reduction from `HasPeriodicTiling`.
If your construction only works on the restricted inputs, use `fromHalting_correct` and `fromHalting_restricted` for the same computable map.

To follow the proof, start with [`HaltingToTiling/MachineBoardCorrectness.lean`](PeriodicDomino/Internal/HaltingToTiling/MachineBoardCorrectness.lean): the program halts exactly when its NW-deterministic tiles admit a periodic tiling.
[`ActionWang.lean`](PeriodicDomino/Internal/ActionWang.lean) then encodes those tiles into a set satisfying all five restrictions.

## Development

```sh
lake exe cache get
lake build
```

Use the Lean release pinned in `lean-toolchain`.
The default build includes `Audit.lean`, which checks the exact axiom sets.

`Challenge.lean` states the results independently.
Its deliberate proof holes are not imported by `Solution.lean`.
The bundled `lake comparator` accepted the results locally with Lean, NanoDa, and con-ron.
Maintainer review is still required before submission.
