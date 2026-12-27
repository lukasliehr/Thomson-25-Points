"""Generate the degree-three convolution in wide/remainder.cpp without indirect indexing."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]


def unrolled():
    # Order of the basis and of the multiply-adds exactly as in setup().
    ex = [(i, j, k, d-i-j-k) for d in range(4) for i in range(d+1)
          for j in range(d-i+1) for k in range(d-i-j+1)]
    assert len(ex) == 35
    sums = [['0.'] for _ in ex]
    for i, a in enumerate(ex):
        for j, b in enumerate(ex):
            c = tuple(x+y for x, y in zip(a, b))
            if sum(c) <= 3:
                sums[ex.index(c)].append(f'x.c[{i}] * y.c[{j}]')
    lines = [f'z.c[{k}] = ' + ' + '.join(xs) + ';' for k, xs in enumerate(sums)]
    for name, vec in [('p','x'),('q','y')]:
        for d in range(4):
            terms = [f'std::fabs({vec}.c[{k}])' for k,a in enumerate(ex) if sum(a)==d]
            lines.append(f'{name}[{d}] = ' + ' + '.join(terms) + ';')
    original = (ROOT / 'wide' / 'remainder.cpp').read_text()
    first = original.index('std::fill(z.c, z.c + N, 0.);')
    end = original.index('double tail =', first)
    return original[:first] + 'double p[4], q[4];\n    ' + '\n    '.join(lines) + '\n    ' + original[end:]


def build(root):
    root = Path(root)
    src = root / 'expanded.cpp'
    src.write_text(unrolled())
    subprocess.run(['g++', '-std=c++20', '-O3', '-march=native', '-fno-fast-math',
                    '-ffp-contract=off', src, '-o', root / 'remainder'], check=True)


if __name__ == '__main__':
    build(sys.argv[1])
