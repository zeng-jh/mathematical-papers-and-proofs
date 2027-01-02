"""Reproduce the finite examples in Sections 2 and 8 with Python 3.9+.

No network calls, external packages or file writes. These computations do
not check the density assertion or the inputs from the cited Lean library.
"""
from fractions import Fraction
from itertools import product


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def remainder(a, b, p):
    a = trim([c % p for c in a])
    while len(a) >= len(b):
        mult = a[-1] * pow(b[-1], -1, p) % p
        for i, c in enumerate(b):
            a[len(a) - len(b) + i] = (a[len(a) - len(b) + i] - mult*c) % p
        trim(a)
    return a


def monic_gcd(a, b, p):
    while b:
        a, b = b, remainder(a, b, p)
    return [(v * pow(a[-1], -1, p)) % p for v in a]


def discriminant():
    # The Sylvester matrix for x^7-x-1 and its derivative, descending order.
    f = [1, 0, 0, 0, 0, 0, -1, -1]
    d = [7, 0, 0, 0, 0, 0, -1]
    rows = [[0]*i + pol + [0]*(13-i-len(pol))
            for pol in (f, d) for i in range(14-len(pol))]
    sign, last = 1, 1
    for k in range(12):
        j = next(i for i in range(k, 13) if rows[i][k])
        if j != k:
            rows[j], rows[k] = rows[k], rows[j]
            sign *= -1
        pivot = rows[k][k]
        for i in range(k+1, 13):
            for j in range(k+1, 13):
                new = pivot*rows[i][j] - rows[i][k]*rows[k][j]
                require(new % last == 0, "nonintegral elimination")
                rows[i][j] = new // last
        last = pivot
    return (-1)**21 * sign * rows[-1][-1]


def point_count(p, n):
    # For 2 and 3, absence of a root certifies irreducibility.
    if n == 1:
        f = [0, 1]
    else:
        f = next([b, a]+[0]*(n-2)+[1]
                 for b in range(1, p) for a in range(p)
                 if all((t**n + a*t + b) % p for t in range(p)))

    def mul(x, y):
        z = [0]*(2*n-1)
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                z[i+j] += a*b
        r = remainder(z, f, p)
        return tuple(r+[0]*(n-len(r)))

    elements = list(product(range(p), repeat=n))
    zero = (0,)*n
    squares = {mul(x, x) for x in elements}
    require(len(squares) == (p**n+1)//2, "wrong size of square set")
    count = 1  # unique point at infinity
    for x in elements:
        x2 = mul(x, x)
        x7 = mul(mul(x2, x2), mul(x2, x))
        rhs = tuple((x7[i]-x[i]-int(i == 0)) % p for i in range(n))
        count += 1 if rhs == zero else 2 if rhs in squares else 0
    return count


def main():
    disc = discriminant()
    require(disc == -776887, "wrong discriminant")
    print("Discriminant", disc)
    poly = [-1, -1, 0, 0, 0, 0, 0, 1]
    for p in (2, 3):
        gcds = [monic_gcd(poly[:], [0, -1]+[0]*(p**j-2)+[1], p)
                for j in (1, 2, 3)]
        expect = [[1], [1] if p == 2 else [2, 1, 1], [1]]
        require(gcds == expect, "unexpected factor degrees")
        print("Monic gcds modulo", p, "(ascending coefficients)", gcds)
    require(not remainder(poly, [2, 1, 1], 3), "quadratic factor")
    require(not remainder(poly, [1, 2, 0, 2, 2, 1], 3), "quintic factor")

    p = 23
    counts = [point_count(p, n) for n in (1, 2, 3)]
    require(counts == [24, 546, 12306], "unexpected point counts")
    s, t, u = [p**n+1-c for n, c in enumerate(counts, 1)]
    a = s
    b = Fraction(s*s-t, 2)
    c = (u-a*t+b*s)/3
    require((a, b, c) == (0, 8, -46), "Newton identities")
    poly = [1, -a, int(b), -int(c), p*int(b), -p*p*a, p**3]
    require(poly == [1, 0, 8, 46, 184, 0, 12167], "Weil polynomial")
    k2 = -sum((-1)**i * poly[i]*poly[6-i] for i in range(7))
    require(c/p == -2 and Fraction(k2, p*p) == Fraction(-1094, 23),
            "twisted traces")
    print("Counts at 23, 23^2, 23^3", counts)
    print("Coefficients of det(1-tF)", poly)
    print("Twisted traces at powers 1 and 2", c/p, Fraction(k2, p*p))


if __name__ == "__main__":
    main()
