"""Independent finite-field witnesses. Run with Python 3.8+."""
from math import gcd


def reductions(prime, w):
    """Return points in the good reduction and the doubles of its affine points."""
    assert (w*w-5314) % prime == 0
    alpha = (186+w)*pow(121, -1, prime) % prime
    beta = (-74+w)*pow(9, -1, prime) % prime
    d = (alpha-beta) % prime
    j = (alpha*alpha-2) % prime
    e = d*j % prime
    a = (j+2*alpha*d) % prime
    b = e*(2*alpha+d) % prime
    c = e*e % prime
    discriminant = a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    assert discriminant % prime and e
    points = {(x, y) for x in range(prime) for y in range(prime)
              if (y*y - x**3 - a*x*x - b*x - c) % prime == 0}
    doubles = set()
    for x, y in points:
        if y:
            slope = (3*x*x+2*a*x+b)*pow(2*y, -1, prime) % prime
            xx = (slope*slope-a-2*x) % prime
            doubles.add((xx, (slope*(x-xx)-y) % prime))
    # P=(0,e), T=(-j,0). Compute P+T with the chord formula.
    slope = e*pow(j, -1, prime) % prime
    xx = (slope*slope-a+j) % prime
    witnesses = {(0,e), (xx, (-slope*xx-e) % prime)}
    assert len(witnesses) == 2 and witnesses <= points
    return len(points)+1, witnesses, doubles


n5, pair, double = reductions(5, 2)
n43, _, _ = reductions(43, 5)
assert (n5,n43) == (4,38) and gcd(n5,n43) == 2
assert n5 % 43 and n43 % 5 and pair.isdisjoint(double)
print("Orders 4 and 38; at (5,w=2), neither P nor P+T is a double.")
for prime in (7,23):
    roots = [w for w in range(prime) if (w*w-5314) % prime == 0]
    assert len(roots) == 2
    for w in roots:
        size, _, _ = reductions(prime, w)
        print("Good reduction and unit map determinant at", (prime,w), "order",size)
