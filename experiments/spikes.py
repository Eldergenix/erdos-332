"""Check the first two pads for isolated spikes. Run with Python 3.10+."""
import json
from check import gap


def allowance(s):
    if s == 0:
        return 1
    return s.bit_length() if s >= 2 and (s & (s-1)) == 0 else 0


def nonnegative_differences(xs):
    # In the shift by a, bit d is set exactly if a+d belongs to the row.
    bits = sum(1 << a for a in xs)
    ds = 0
    for a in xs:
        ds |= bits >> a
    return [i for i in range(xs[-1]+1) if (ds >> i) & 1]


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    # First test whether the original recursion ever sees a spike.
    w = 0
    plain = []
    for _ in range(10):
        plain.append(w)
        w = 3*w + allowance(w)
    assert plain == [0] + [3**i for i in range(9)]
    xs = [0, 1, 2]
    holes, padded = [], []
    for n in range(2):
        w, p = xs[-1], gap(xs)
        d = w + p
        threshold = w + d*d + n
        s = 1 << (threshold-1).bit_length()
        q, r = divmod(s-w, d)
        assert 1 <= p < w and 0 <= r < d <= q
        ys = xs[:]
        for jump in [p]*(q-r) + [p+1]*r:
            offset = ys[-1] + jump
            ys.extend(offset + a for a in xs)
        assert ys[-1] == s and gap(ys) <= p+1
        e = allowance(s)
        assert e > n
        xs = ys + [2*s + e + y for y in ys]
        assert gap(xs) == s+e
        holes.append((s, s+e))
        ds = nonnegative_differences(xs)
        for lo, hi in holes:
            assert lo in ds and hi in ds
            assert not any(lo < a < hi for a in ds)
        padded.append(dict(step=n, span=w, peak=p, threshold=threshold, target=s,
                           allowance=e, q=q, r=r, new_points=len(xs), new_span=xs[-1],
                           jump_in_differences=gap(ds), nonnegative_differences=len(ds)))
    print(json.dumps(dict(plain_widths=plain, padded=padded), indent=2))


if __name__ == '__main__':
    main()
