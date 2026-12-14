"""Independent rational checks and the 64,004-entry witness. Run with assertions enabled."""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from fractions import Fraction as F
from io import StringIO
from itertools import permutations
from pathlib import Path

from sympy import Poly, Rational as Q, cancel, diff, symbols

a, b, c, x, y, z = symbols("a b c x y z")
r = 2*a/(b+c)
s = (a+b)/(b+c)
u = (a-b)/(a+b)
v = (b-c)/(b+c)


def U(t):
    return (t-1)*(t+5)/(2*(2*t+1))


def L(t):
    return t-1 + 3*(t-1)**2/(2*(t+2))


def P(t):
    return t-1 + (t-1)**2/(14*(t+1))


def scalar():
    assert cancel(diff(U(z), z) - 1/z - (z-1)**3/(z*(2*z+1)**2)) == 0
    assert cancel(L(z) + z*U(1/z)) == 0 and L(Q(0)) < 0
    H = cancel(182*(z**12+1)*(Q(12, 13)*(z**13-1)-P(z**12))/(z-1)**2)
    h = Poly(H, z, domain="ZZ")
    assert h.degree() == 23 and h.eval(0) == 1
    right = Poly(H.subs(z, x+Q(6, 7)), x)
    left = Poly(cancel((7+x)**23*H.subs(z, 6/(7+x))), x, domain="ZZ")
    assert min(right.all_coeffs()) > 0 and min(left.all_coeffs()) > 0
    print("Scalar identities and both degree-23 expansions passed.")


def regions(poly, name):
    """Try the coarsest partition first. The two children cover y >= z and z >= y."""
    q = Poly(poly, x, y, z, domain="ZZ")
    if min(q.coeffs()) < 0:
        assert len(name) < 6, name
        yield from regions(poly.subs(y, y+z), name+"Y")
        yield from regions(poly.subs(z, y+z), name+"Z")
        return
    assert q.is_homogeneous and q.total_degree() == 8
    yield name, {key: int(value) for key, value in q.as_dict().items()}


def table():
    cols = {}
    rows = [
        ("L", L, -Q(5, 8), Q(3, 16), 6, 24, a+b+c, 10),
        ("P", P, -Q(137, 720), Q(1, 30), 720, 2520, 2*a+b+c, 14),
    ]
    for row, func, A, B, m, scale, M, count in rows:
        def phi(t):
            return -t/2 + A*t**2 + B*t**3

        residual = func(r) - Q(3, 2)*U(s) + phi(u) - phi(v) - (u**2+v**2)/m
        D = scale*(a+b)**3*(b+c)**3*M*(2*a+3*b+c)
        N = Poly(cancel(D*residual), a, b, c, domain="ZZ")
        assert N.is_homogeneous and N.total_degree() == 8
        first = len(cols)
        for order in permutations((a, b, c)):
            tag = "".join(map(str, order))
            expr = N.as_expr().subs(dict(zip(order, [x, x+y, x+y+z])))
            for name, coeff in regions(expr, tag):
                cols[row+"_"+name] = coeff
                print(f"{row} {name:6} {len(coeff):2} nonzero   min {min(coeff.values()):7}")
        assert len(cols)-first == count
    buf = StringIO()
    csv = writer(buf, lineterminator="\n")
    csv.writerow(["x", "y", "z", *cols.keys()])
    for i in range(8, -1, -1):
        for j in range(8-i, -1, -1):
            t = i, j, 8-i-j
            csv.writerow([*t, *(d.get(t, 0) for d in cols.values())])
    return buf.getvalue()


def witness():
    """Powers of 201/200. None denotes zero. The cycle is exact even at the joins."""
    k, j = 62, 1000
    g = F(201, 200)
    T, d = g**k, 1/g
    exps = [z for i in range(j+1) for z in (k*i, None)]
    exps += list(range(k*j, -2, -1))
    n = len(exps)
    assert n == 64004 and T*d**k == 1
    triples = zip(exps, exps[1:]+exps[:1], exps[2:]+exps[:2])
    histogram = Counter()
    for t in triples:
        common = max(e for e in t if e is not None)
        aa, bb, cc = (F(0) if e is None else g**(e-common) for e in t)
        assert aa+bb > 0 and bb+cc > 0
        histogram[2*aa/(bb+cc)] += 1
    # Each cap is an integer divided by ten million. Comparing powers is exact.
    cases = [(2/T, j, 15036788), (2/(d+d*d), k*j, 10079773),
             (F(2), 1, 20885476), (2/(d+1), 1, 10026499), (2*d, 1, 20775091)]
    assert histogram == Counter({F(0): j+1, **{t: number for t, number, _ in cases}})
    upper = F(0)
    for t, number, cap in cases:
        hi = F(cap, 10**7)
        assert t**17 < hi**16
        upper += number*hi
    assert upper == F(640034401066, 10**7) < F(6400345, 100) < n
    print(f"Power witness: {n} windows, {len(histogram)} distinct ratios.")
    print(f"The sum at p=17/16 is strictly below {upper} < {n}.")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="Rebuild coefficients.csv.")
    args = ap.parse_args()
    scalar()
    data = table()
    target = Path(__file__).with_name("coefficients.csv")
    if args.write:
        target.write_bytes(data.encode("ascii"))
    assert target.read_text(encoding="ascii") == data
    witness()
    print("PASS: 1080 coefficient slots and the complete finite cycle.")


if __name__ == "__main__":
    main()
