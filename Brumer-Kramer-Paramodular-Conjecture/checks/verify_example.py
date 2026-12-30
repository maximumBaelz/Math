"""Exact identities used in the odd-level example.  Python 3, standard library.
Run without -O.  This is an arithmetic check, not a theorem prover.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

# Basis 1, a, b, ab of the biquadratic field. Bits encode exponents.
def elt(i=0, x=1):
    return tuple(Q(x if i == j else 0) for j in range(4))


def add(*args):
    return tuple(map(sum, zip(*args)))


def mul(u, v):
    w = [Q(0)] * 4
    for i, j in product(range(4), repeat=2):
        w[i ^ j] += u[i] * v[j] * (5 if i & j & 1 else 1) * (41 if i & j & 2 else 1)
    return tuple(w)


def sq(u):
    return mul(u, u)


def flip(u, mask):
    return tuple((-x if (i & mask) in (1, 2) else x) for i, x in enumerate(u))


def scale(x, u):
    return tuple(Q(x) * y for y in u)


one, a, b, ab = (elt(i) for i in range(4))
assert sq(a) == elt(x=5) and sq(b) == elt(x=41) and ab == mul(a, b)
g = add(elt(x=5), scale(2, a))
h = add(elt(x=41), scale(6, b))
delta = mul(g, h)
r = add(a, elt(x=-2))
s = scale(Q(1, 5), mul(a, add(b, elt(x=-6))))
assert mul(g, flip(g, 1)) == elt(x=5)
assert mul(h, flip(h, 2)) == elt(x=205)
assert mul(delta, sq(r)) == flip(delta, 1)
assert mul(delta, sq(s)) == flip(delta, 2)
assert mul(r, flip(r, 1)) == mul(s, flip(s, 2)) == elt(x=-1)
assert flip(s, 1) == scale(-1, s) and flip(r, 2) == r
# Compare the published alternative generator.
u = tuple(Q(i, 10) for i in (-35, 11, 5, -1))
assert mul(delta, sq(u)) == mul(add(elt(x=5), a), add(elt(x=41), ab))
# Convert to basis 1, (1+a)/2, (1+b)/2, (1+a)(1+b)/4.
c, x, y, z = delta
coords = (c-x-y+z, 2*x-2*z, 2*y-2*z, 4*z)
assert all(t.denominator == 1 for t in coords)
assert tuple(t % 4 for t in coords) == (1, 0, 0, 0)
print("PASS  quadratic norms, lift ratios, signs, generator change, delta mod 4")

# F-automorphisms as (base automorphism, multiplier on sqrt(delta)).
def compose(f, g):
    i, x = f
    j, y = g
    return i ^ j, mul(x, flip(y, i))


identity, center, S, T = (0, one), (0, scale(-1, one)), (1, r), (2, s)
assert compose(S, S) == compose(T, T) == center
assert compose(T, S) == compose(center, compose(S, T))
group = {identity, center, S, T, compose(S, T)}
group |= {compose(center, f) for f in group}
assert len(group) == 8 and {compose(x, y) for x in group for y in group} == group
assert sum(compose(x, x) == center for x in group) == 6
assert all(mul(delta, sq(w)) == flip(delta, m) for m, w in group)
print("PASS  eight automorphisms, six elements of order four, Q8 relations")

# Signed permutations given by the images of the four basis vectors.
def apply(mat, i):
    return mat[i-1] if i > 0 else -mat[-i-1]


def mm(x, y):
    return tuple(apply(x, i) for i in y)


I = (1, 2, 3, 4)
Z = (-1, -2, -3, -4)
L = (2, -1, 4, -3), (3, -4, -1, 2)
R = (2, -1, -4, 3), (3, 4, -1, -2)
for X, Y in (L, R):
    assert mm(X, X) == mm(Y, Y) == Z
    assert mm(X, Y) == mm(Z, mm(Y, X))
    assert {abs(t[0]) for t in [I, X, Y, mm(X, Y)]} == {1, 2, 3, 4}
assert all(mm(X, Y) == mm(Y, X) for X, Y in product(L, R))
print("PASS  integral left and right quaternion actions")

# E = [0,-1,1,0,0]. Standard Weierstrass invariants.
a1, a2, a3, a4, a6 = 0, -1, 1, 0, 0
b2, b4, b6 = a1*a1+4*a2, 2*a4+a1*a3, a3*a3+4*a6
b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
disc = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6
c4 = b2*b2 - 24*b4
assert (disc, c4, Q(c4**3, disc)) == (-11, 16, Q(-4096, 11))
print("PASS  discriminant -11, c4 = 16, j = -4096/11")

# The inertia and reduction arguments in the paper supply these dimensions.
dims = {5: 0, 11: 2, 41: 0}
assert all(p > 2 and all(p % k for k in range(2, p)) for p in dims)
N = prod(p**(4-i) for p, i in dims.items())
assert N == 11**2 * 205**4 == 213698175625
print("PASS  conductor arithmetic from invariant dimensions", dims)
print("N =", N)
print("N^2 =", N*N)
