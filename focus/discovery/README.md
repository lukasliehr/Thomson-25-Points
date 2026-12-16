# Optional coefficient searches

These programs are outside the proof. The search uses floating arithmetic and active subsets of sampled triangles. No printed optimization result serves as a bound.

Run these commands **from the focus directory** with the project's Python environment and C++20 compiler. They write generated headers, numerical starts and proposal files in this directory.

```sh
python -B discovery/prepare.py
for name in search tree extend common rowsolve; do
    g++ -std=c++20 -Ofast -march=native -I. "discovery/$name.cpp" -o "$name"
done
./search 0 .30 old early 20 240
./search 0 .30 early newroot 36 340
./tree 0 .30 newroot trial_tree 55 3 110 6
./extend 0 .30 trial_tree 165 2 110 6
./common start new_maps 23 250 .10 < cases
./rowsolve start new_rows 20 235 .50 0 .04 < rows_all
```

The adaptation to the existing consistency solver adds a signed degree-one term, degree-two term and constant. The fixed candidate search starts with the older aggregate witness. At each step select a cell with a large estimated edge error. Test a few cuts where two faces differ strongly in their maximizing shared length or where the near-maximizers have a wide spread. Keep the two children with the best estimate for the worse side, using the other side as a secondary criterion. Some numerical leaves can be replaced by an ancestor after verification. The supplied tree reflects these checks and numerical choices need not reproduce its topology.

For the other two searches the preparation script extracts already fitted matrices and the label assignments from the alignment data as warm starts. Discovery also used the earlier map coefficients, tests of several penalty scales and alternate permutations from flip paths, ranked by the three lowest nonconstant eigenvectors of the normalized graph Laplacian. None of those choices needs certification. The checked permutations are arbitrary bijections to the candidate labels. The row masks are in the original graph labeling.

## Individual rows on the remaining maps

The preparation script also writes `rows_remaining`. Each of its 875 lines gives the graph ID, cyclic word, fixed permutation and a single-bit vertex mask. To try the adaptive search on one line, use the following commands in the focus directory.

```sh
g++ -std=c++20 -Ofast -march=native -I. discovery/rowbranch.cpp -o rowbranch
head -n 1 rows_remaining | ./rowbranch start proposed 155 275 .315 0 .04
```

The arguments give the input and output directories, maximum number of splits, iteration count for the starting fit, penalty coefficient, whether to use a separate seed per row, and coefficient of the total projection error. A per-row seed is a double array named `ID_MASK`. The graph-wide starts use `ID`. The common projection coefficient .04 is fixed in the checker. The search compared different penalty coefficients, retained good trials and split selected hard rows. The [global proof](../GAUGE.md) checks the stored coefficients independently.
