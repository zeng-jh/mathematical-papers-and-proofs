"""Replay the D06 finite arithmetic in Python 3.9+ using only the standard library."""
from itertools import product
import json
from pathlib import Path
import struct

CHARTS = Path(__file__).resolve().parent / "charts"
# First two charts cover the parameter line. The extra one reproduces a local test.
PAIRS = {3: [(2, 2), (0, 1)], 7: [(0, 1), (2, 1), (1, 1)],
         19: [(1, 1), (2, 1)], 73: [(0, 1), (1, 1)]}
# (prime, weight, gap) -> (parameter, value of E)
LOCAL = {(3, 0, 1): (-2, 2), (7, 0, 1): (0, 6), (7, 1, 1): (-2, 3),
         (19, 2, 1): (-2, 13), (73, 0, 1): (0, 42), (73, 1, 1): (-2, 70)}
N = 113
MOD = 1 << (32 * N)


def check(test, why):
    if not test:
        raise ValueError(why)


def pack(row):
    """Evaluate the coefficient row at 2^32, constant term first."""
    return int.from_bytes(struct.pack(f"<{len(row)}I", *row), "little")


def unpack(value, p, length):
    data = value.to_bytes(4 * length, "little")
    return [x % p for x, in struct.iter_unpack("<I", data)]


def series(value, p):
    return unpack(value & (MOD - 1), p, N)


def cycles(p):
    # A strict minimum among all rotations occurs precisely once per primitive orbit.
    for s in product((-1, 1), repeat=9):
        if not all(s < s[i:] + s[:i] for i in range(1, 9)):
            continue
        check(any(s[i] != s[(i+3) % 9] for i in range(9)), "period divides three")
        y = [[a % p] for a in s]
        for n in range(1, N):
            for i, row in enumerate(y):
                cross = sum(row[h] * row[n-h] for h in range(1, n))
                row.append((y[(i+1) % 9][n-1] - cross) * pow(2*s[i], -1, p) % p)
        z = list(map(pack, y))
        for i, v in enumerate(z):
            check(series(v*v, p) == [1] + y[(i+1) % 9][:-1], "cycle equation")
        yield z


def check_product(p, k, gap, ys, q):
    # Bounds for t*sum(y) + k*sum(y_i*y_{i+gap}) and a linear-factor update.
    check(9*(p-1) + 9*k*N*(p-1)**2 < 2**32, "root carry")
    check((p-1) + N*(p-1)**2 < 2**32, "product carry")
    prefixes = []
    coeffs = [1]
    for y in ys:
        r = series((sum(y) << 32) + k*sum(y[i]*y[(i+gap) % 9] for i in range(9)), p)
        prefixes.append(tuple(r[:11]))
        b = pack([(-a) % p for a in r])
        # Multiply by T-r in (F_p[t]/t^113)[T], reducing each step.
        coeffs = [pack(series(u + v*b, p)) for u, v in zip([0]+coeffs, coeffs+[0])]
    check(len(set(prefixes)) == 56, "root collision modulo t^11")
    check(len(q) == 57 and q[-1] == [1], "monicity or degree in T")
    for i, row in enumerate(q):
        check(len(row) <= 57-i, "degree in c")
        target = [0]*N
        for j, a in enumerate(row):
            target[2*(56-i-j)] = (-1)**j * a % p
        check(series(coeffs[i], p) == target, f"scaled product at T^{i}")
    return next(h-1 for h in range(1, 12) if len({r[:h] for r in prefixes}) == 56)


def derivative(row, p):
    return [i*row[i] % p for i in range(1, len(row))]


def check_bezout(p, q, a, b, c, e):
    dt = [[i*v % p for v in q[i]] for i in range(1, len(q))]
    dc = [derivative(row, p) for row in q]
    # At any fixed bidegree, each term of Q or either derivative
    # pairs with at most one term of its multiplier.
    check(3 * sum(map(len, q)) * (p-1)**2 < 2**32, "Jacobian carry")
    result = [0] * (len(q) + max(len(a), len(b), len(c)))
    for left, right in ((a, q), (b, dt), (c, dc)):
        factors = list(map(pack, right))
        for i, row in enumerate(left):
            u = pack(row)
            for j, v in enumerate(factors):
                result[i+j] += u*v
    for i, value in enumerate(result):
        actual = unpack(value, p, (value.bit_length()+31)//32)
        check(trim(actual) == (e if i == 0 else []), f"Jacobian identity at T^{i}")


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def gcd(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while b:
        inv = pow(b[-1], -1, p)
        while len(a) >= len(b):
            d = len(a) - len(b)
            scale = a[-1] * inv % p
            for i, v in enumerate(b):
                a[i+d] = (a[i+d] - scale*v) % p
            trim(a)
        a, b = b, a
    return [v * pow(a[-1], -1, p) % p for v in a]


def check_local(p, k, gap, q, e, jet):
    a, expected = LOCAL[p, k, gap]

    def at(row):
        return sum(v*pow(a, i, p) for i, v in enumerate(row)) % p

    check(at(e) == expected != 0, "local Jacobian value")
    g = [at(row) for row in q]
    h = [at(derivative(row, p)) for row in q]
    check(jet == dict(a=a, g=g, h=h), "first-order coefficients")
    check(gcd(gcd(g, derivative(g, p), p), h, p) == [1], "local Jacobian gcd")
    return f", E({a})={expected}, jet and gcd OK"


def chart(p, k, gap, ys):
    file = CHARTS / f"p{p}_k{k}_g{gap}.json"
    data = json.loads(file.read_bytes())
    check((data["p"], data["k"], data["gap"]) == (p, k, gap), "chart label")
    q, a, b, c, e = (data[key] for key in ("Q", "A", "B", "C", "E"))
    for row in q + a + b + c + [e]:
        check(all(type(z) is int and 0 <= z < p for z in row), "invalid coefficient")
        check(not row or row[-1], "trailing zero")
    check(e and e[-1] == 1, "E must be monic")
    order = check_product(p, k, gap, ys, q)
    check_bezout(p, q, a, b, c, e)
    info = check_local(p, k, gap, q, e, data["jet"]) if (p, k, gap) in LOCAL else ""
    print(f"{file.stem}: max order {order}, deg E {len(e)-1}{info}", flush=True)
    return e


def main():
    for p, charts in PAIRS.items():
        check(N*(p-1)**2 < 2**32, "cycle carry")
        ys = list(cycles(p))
        check(len(ys) == 56, "wrong cycle count")
        es = [chart(p, k, gap, ys) for k, gap in charts]
        check(gcd(es[0], es[1], p) == [1], f"coverage at {p}")
        print(f"p={p}: gcd(E0, E1)=1")
    print("Verified 9 charts, 4 covers and 6 local tests.")


if __name__ == "__main__":
    main()
