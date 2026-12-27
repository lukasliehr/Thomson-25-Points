# From 19 to 13 possible triangulations

**Maps 70, 73, 1922, 2047, 2462 and 13201257 are excluded.** Every triangulation of a minimizing hull is therefore one of the [13 labelled words](left.txt) that remain from the [19-map theorem](../refined/README.md). There are 10 with degrees five and six only, two with one seven and one with one four. Global optimality is still open.

| Excluded ID | Branch | Certificate | Regions | Weakest bound |
|---:|---|---|---:|---|
| 70 | high | [local70.xz](local70.xz) | 802 | normalized projection error below $-4.0511$ |
| 73 | high | [local73.xz](local73.xz) | 2,072 | normalized projection error below $-8.8432$ |
| 1922 | high | [local1922.xz](local1922.xz) | 218 | normalized projection error below $-14.3475$ |
| 2047 | high | [extra2047.xz](extra2047.xz) | 1,660 | 1072300890251893 / $2^{42}$ |
| 2462 | high | [local2462.xz](local2462.xz) | 821 | normalized projection error below $-12.9033$ |
| 13201257 | mixed | [extra13201257.xz](extra13201257.xz) | 1,479 | 1072302768314902 / $2^{42}$ |

The [next stage](../bridge/map66/README.md) replaces 29 certificates on map 66. It excludes the map by energy on its original 1,454 regions, including the 21 that previously needed larger neighborhoods. A further [degree-four exclusion](../bridge/fours/README.md) leaves [eleven words](../bridge/left.txt).

## What is checked

Write $U=243.8127603$. This is larger than the [candidate energy](../local/README.md), so a minimizer has $E<U$. A certificate covers the full domain of its map by closed binary subdivisions of the edge lengths. Two formats are used.

* **extraID.xz** proves $E>U$ on every region. This is the [spline bound](../consistency/README.md) on [binary covers](../enclosure/README.md) from the previous stage, with the same integer verifier. The weakest numerators are in [excluded.csv](excluded.csv).
* **localID.xz** proves on every region that $E>U$ or that the normalized squared projection error to some reference is at most one, in the format and with the verifier of the [projection comparison](../lens/UNION.md). An error at most one gives the candidate orbit by [the local theorem](../arcglobal/ENTRY.md). The largest bounds, rounded up, are in [localised.csv](localised.csv). A negative bound contradicts $E\le U$. All bounds on these four maps are negative, so the energy alone excludes them.

[check.py](check.py) compares the words with the 19-map list, checks that each cover is complete, replays the integer bounds, and compares the ledgers and the exact list of remaining words.

~~~sh
python -B closing/check.py --jobs 12          # everything
python -B closing/check.py --map 2047 --jobs 12   # the inequalities of one map
python -B closing/check.py --tally            # files, coverage and lists only
~~~

The maps can be verified at the same time. The integer verifier takes 7 to 12 processor seconds for a region of a localID.xz, so maps 70, 73 and 2462 need 7 to 12 processor hours together. The other three take between five and six.

## Searching the remaining maps

[search.py](search/search.py) looks for further covers of the second kind. It is resumable, and a map is accepted only by the integer verifier. Regions that the verifier rejects are fitted again. A certificate placed in this directory is picked up by the checker, which writes new ledgers after a complete run with `--write`.

~~~sh
python -B closing/search/search.py WORK 2028 13002487 --jobs 12           # certified balls
python -B closing/search/search.py WORK 1912 --jobs 12 --wide             # larger balls verified by bridge/cover/
python -B closing/search/probe.py WORK 59 60 --jobs 12 --hours 1 --wide   # estimate the number of regions
~~~

It starts from the whole domain of a map, converges the bound of a region before cutting it, and tries several cuts. **[The optimiser](search/fine.h) was rewritten and takes two to three processor seconds for each region**, 6 to 10 times less than before with the same scores. As a test it found a new cover of map 1922 with 209 regions in 3.5 minutes on ten busy processors, and the integer verifier accepted all of them. It needs a processor with AVX-512 and glibc. The previous portable version is in commit `03501cc`. Search results are proposals, and the numerical environment can change them.

The next table has the expected number of regions with the larger balls. Most entries come from random descents with [probe.py](search/probe.py), where the method is described. On map 1922 it gave $208\pm5$ for a tree with 209 regions. Interrupted descents are not counted, so the numbers may be somewhat too small.

| Map | Regions expected | Standard error | Basis |
|---:|---:|---:|---|
| 13002487 | 1,000 | 100 | 34 descents |
| 56 | 6,500 | 1,000 | 47 descents |
| 2464 | 11,000 | 2,800 | 43 descents |
| 2028 | 22,000 | 3,800 | 45 descents |
| 1912 | 28,000 | | 2,563 closed regions with .093 of the dyadic measure |
| 57 | 35,000 | 6,100 | 53 descents |
| 2450 | 49,000 | 14,000 | 39 descents |
| 1921 | 5,000 to 25,000 | | two descents, and 283 closed regions with .011 of the measure |
| 1320 | 80,000 | | two descents |
| 1911 | 180,000 | | four descents |
| 60, 59 | about a million each | | two descents each |

**The last four rows can be wrong by a factor of several.** An hour of [probe.py](search/probe.py) for these five maps should come before any long run. The remaining obstacles are listed in [the numerical notes](NOTES.md#what-limits-the-search-now).
