# Notes on scope

## Results of others

The library declares no axiom, and no published theorem stands as a hypothesis. The paper cites the existence of minimizers, the arcwise connectedness of continua of finite length and the structure of Steiner minimal trees. The Lean proof does not use them. It proves what it needs for finite covers and for shortest networks, and existence in Theorem 1.1 is a result.

## Change against the earlier versions

The versions of this folder at the tags `v2.00` to `v3` had nine statements as inputs of theorems (`PlanarContinuumH1`, `PlanarJordanTopology`, `MDMExistenceAndSMT` in the file `Defs/ExternalInputs.lean`). A later check found that two of them were false as written, that one contained what Theorem 8.2 says, and that one was true for every set and so said nothing. So the theorems that used them were not proved. This concerned the Lean files, not the proof in the paper. The file is gone. The steps of the paper behind the nine statements are proved here or are not needed any more, and the statements of the 29 results were compared with the paper anew.

## Where a Lean statement differs from the printed one

1. **Theorem 1.1** also says that the horseshoe is a minimizer. So a minimizer exists.
2. **Lemma 2.2.** The proof of `qStarMinus_inDiskExt` in `Proofs/Calibrations.lean` computes the distance to the disk center as exactly the radius. The compared statement gives membership and the unique equality case. **Theorem 3.1 and Lemma 6.2** take finite length as in the paper. **Theorem 6.3 (1)** also uses finite length.
3. **Lemma 4.1** has two statements. In `lem_4_1_given_cut` the cut terminal comes first in all three lists. Shortest means least total edge length among finite connected networks spanning the given points. The two lists contain exactly the terminals on each side, including the shared terminal. Lean deduces degree two, identifies one outgoing edge on each side and proves both inequalities for those pieces for any choices of largest gaps. Length here is the Euclidean edge sum, which equals Hausdorff length for embedded finite trees. This identification is the convention for tree length, without a separate measure comparison in the lemma. Nonnegativity of the potential is unnecessary. The other statement, `lem_4_1_nonfull_split`, constructs a split from degree two under `IsMinimalPlanar`. The earlier v4 tag and Palomar version 2 contain only that construction. The main proof splits into cases on the existence of a degree-two terminal. **Theorem 8.1** is for every planar full tree.
4. **Theorem 4.2** is for every compact connected set that contains the points, also for infinite length. The points are at least two different points of the unit circle.
5. **Theorems 5.1 and 5.5, Lemmas 5.6 and B.7** are for compact connected sets of finite length in the cover, with the length in its path metric. The angular reach to a half-plane is at most $\pi$, as in the paper. Lemma B.7 is for sets of every type, not only for the crossing type. It also says that the smaller tree is a shortest one inside the given set, and that no compact connected proper subset of it contains its four ends.
6. **Lemma 6.2** is a strict length bound: such a covering set is longer than the horseshoe. It names the two outer sets and the connected set between them. The bridge lies in the covering set. The angle enters through the distance of the two points.
7. **Theorem 6.3** has two parts. Part (1) is the construction, for every compact connected covering set of finite length in the closed disk, without minimality. Part (2) is the printed case of a minimizer with a point in the inner disk. By Theorem 8.2 there is no such minimizer, and Lean proves part (2) from that. The proof of Theorem 8.2 uses only the construction.
8. **Theorem 6.4** is for every finite forest with at least two outer parts. The theorem provides the attachment hulls, the transition angles and the lifts of the outer parts to the cover. The numbering puts a largest gap last. The proof in `Forest/Cyclic.lean` orders the lifted coverage intervals and attachments together. The compared statement records coverage and successive transitions without a separate assertion about the order of the whole overlapping arcs. Its scaled lift length is bounded above by the length of the corresponding outer part.
9. **Theorem 6.5** allows general disjoint arcs with the incidence conditions. They need not be attachment hulls and the trees need not be non-crossing. The bijection omits the last gap. The inequality requires that gap to be a largest one.
10. **Theorem 7.1** has three parts. Parts (1) and (2) are for every finite forest whose trees are chords. Part (3) is the printed case of a minimizer with a point in the inner disk. As in Theorem 6.3 there is no such minimizer, and Lean proves part (3) from that.

11. **Theorem 8.2** also gives the length bound for every compact connected covering set.

## The definitions

- `IsMinimalPlanar` and `IsFull` are local conditions. They do not say that a tree is shortest.
- `FiniteForest` allows one outer part and no tree. This case occurs when one part covers the circle alone.
- `Lend`, `Mfunc` and the distances to the disks and half-planes are infima, as in the paper. They are infima of nonempty sets of non-negative numbers.
- `Fmaster` is the infimum of the affine functions above the two branches, on $[0, \infty)$. Theorem 4.3 proves that it is the least concave majorant.
- `H1Real` and `.toReal` turn the length into a real number, with the value 0 for infinite length. Every statement that uses them for a given set asks for finite length, or it speaks about a minimizer or a finite forest, where the length is finite.
- Quotients, roots and inverse functions have Lean's default values outside their range. In the statements $R > r > 0$ or $R > 1$ and the conditions on the angles exclude these cases.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
