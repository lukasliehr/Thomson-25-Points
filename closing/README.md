# From 19 to 16 possible triangulations

**Maps 1922, 2047 and 13201257 are excluded.** Every triangulation of a minimizing hull is therefore one of the [16 labelled words](left.txt) that remain from the [19-map theorem](../refined/README.md). There are 11 with degrees five and six only, four with one seven and one with one four. Global optimality is still open.

| Excluded ID | Branch | Certificate | Regions | Weakest bound |
|---:|---|---|---:|---|
| 1922 | high | [local1922.xz](local1922.xz) | 218 | normalized projection error below $-14.3475$ |
| 2047 | high | [extra2047.xz](extra2047.xz) | 1,660 | 1072300890251893 / $2^{42}$ |
| 13201257 | mixed | [extra13201257.xz](extra13201257.xz) | 1,479 | 1072302768314902 / $2^{42}$ |

## What is checked

Write $U=243.8127603$. This is larger than the [candidate energy](../local/README.md), so a minimizer has $E<U$. A certificate covers the full domain of its map by closed binary subdivisions of the edge lengths. Two formats are used.

* **extraID.xz** proves $E>U$ on every region. This is the [spline bound](../consistency/README.md) on [binary covers](../enclosure/README.md) from the previous stage, with the same integer verifier. The weakest numerators are in [excluded.csv](excluded.csv).
* **localID.xz** proves on every region that $E>U$ or that the normalized squared projection error to some reference is at most one, in the format and with the verifier of the [projection comparison](../lens/UNION.md). An error at most one gives the candidate orbit by [the local theorem](../arcglobal/ENTRY.md). The largest bounds, rounded up, are in [localised.csv](localised.csv). A negative bound contradicts $E\le U$. All bounds on map 1922 are negative, so the energy alone excludes it.

[check.py](check.py) compares the words with the 19-map list, checks that each cover is complete, replays the integer bounds, and compares the ledgers and the exact list of remaining words.

~~~sh
python -B closing/check.py --jobs 12          # everything
python -B closing/check.py --map 2047 --jobs 12   # the inequalities of one map
python -B closing/check.py --tally            # files, coverage and lists only
~~~

The three maps can be verified at the same time. They take between five and six processor hours in total.

## Searching the remaining maps

[search.py](search/search.py) looks for further covers of the second kind. It is resumable, and a map is accepted only by the integer verifier. A certificate placed in this directory is picked up by the checker, which writes new ledgers after a complete run with `--write`.

~~~sh
python -B closing/search/search.py /path/to/work 73 70 2462 --jobs 12
~~~

It starts from the whole domain of a map, converges the bound of a region before cutting it, and tries several cuts. Map 1922 took 918 regions with the earlier short fits and 218 with this search. Search results are proposals, and the numerical environment can change them.

| Remaining maps | Expected difficulty |
|---|---|
| 73, 70, 2462, 66, 1912, 2028, 13002487, 56, 2450, 2464 | The smallest energies found in these domains exceed $U$ by .0105 to .0215, as on maps already excluded. The same search applies. |
| 60, 59, 1911, 1320, 57, 1921 | Low energies occur inside the certified balls. The search is far too slow near the boundary of the balls. A stronger inequality or larger certified balls are needed. |

[The numerical notes](NOTES.md) give the measurements behind this table, the inequalities that help, and the ideas that did not.
