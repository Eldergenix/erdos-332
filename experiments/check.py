"""Finite checks for the paper. Run with Python 3.10+ without -O."""
from collections import Counter
from functools import lru_cache
from itertools import pairwise
import json


def gap(points):
    return max((b - a for a, b in pairwise(points)), default=0)


def differences(xs, ys):
    return sorted({x - y for x in xs for y in ys})


@lru_cache(maxsize=None)
def cost(xs):
    """Smallest positive constant allowance for the whole ordered set."""
    if len(xs) == 1:
        return 1
    peak = gap(xs)
    return min(
        max(cost(xs[:j]), cost(xs[j:]),
            peak - min(a - xs[0], xs[-1] - b))
        for j, (a, b) in enumerate(pairwise(xs), start=1)
        if b - a == peak
    )


def exhaust(bound):
    # Translation is immaterial, so the left endpoint is always zero.
    sets = [(0,) + tuple(j + 1 for j in range(bound) if (mask >> j) & 1)
            for mask in range(1 << bound)]
    info = [(xs, cost(xs), gap(xs)) for xs in sets]
    bins = {k: Counter() for k in range(1, bound + 1)}
    for xs, kx, px in info:
        for ys, ky, py in info:
            k = max(kx, ky, px - ys[-1], py - xs[-1])
            ds = differences(xs, ys)
            assert ds[0] == -ys[-1] and ds[-1] == xs[-1]
            g = gap(ds)
            assert g <= k, (xs, ys, k, g)
            bins[k]['pairs'] += 1
            if g == k:
                bins[k]['equal'] += 1
    # Controls at K=1. The first drops cross-compatibility, the second
    # drops the bridge bound. Each has a missed interior integer.
    controls = []
    for xs, ys in [((0, 1, 3, 4), (0,)), ((0, 2), (0, 2))]:
        ds = differences(xs, ys)
        assert gap(ds) > 1
        controls.append(dict(x=xs, y=ys, min_allowances=(cost(xs), cost(ys)),
                             differences=ds))
    return dict(bound=bound, sets=len(sets), ordered_pairs=len(sets)**2,
                by_minimum_k=bins, controls=controls)


def window_max(xs, width):
    # Shifting the left endpoint to the first included point never loses a point.
    first = best = 0
    for last, x in enumerate(xs):
        while x - xs[first] > width:
            first += 1
        best = max(best, last - first + 1)
    return best


def stages(E, depth):
    xs, widths, data, running_max = [0], [], [], 0
    for n in range(depth + 1):
        width = xs[-1]
        widths.append(width)
        ds = differences(xs, xs)
        assert len(xs) == 2**n and len(ds) == 3**n
        assert 3**n <= 2*width + 1
        assert gap(ds) == running_max
        counts = [window_max(xs, w) for w in widths]
        assert counts == [2**i for i in range(n + 1)]
        for w in widths[:-1]:
            assert not any(w < d < w + E(w) for d in ds)
        data.append(dict(n=n, width=width, points=len(xs), differences=len(ds),
                         max_jump=gap(ds), max_counts=counts, next_E=E(width)))
        offset = 2*width + E(width)
        running_max = max(running_max, E(width))
        xs = xs + [offset + x for x in xs]
    return data


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    functions = {'unit': lambda s: 1, 'three': lambda s: 3,
                 'log': lambda s: (s+1).bit_length(),
                 'linear': lambda s: s+1}
    report = dict(exhaustive=exhaust(9),
                  rows={name: stages(e, 9) for name, e in functions.items()})
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
