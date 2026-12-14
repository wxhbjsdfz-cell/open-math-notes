#!/usr/bin/env python3
"""Exact algebra checks for the saddle expansion, independent of any data.

These verify cancellations and constants, not analytic remainder estimates.
Only integer and rational arithmetic is used.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod


def verify_gaussian():
    # Keys encode (degree in M^{-1/2}, power of i*v, powers of K3,K4,K5).
    # Here v = sqrt(V) u. The power of V^{-1/2} is the power of i*v.
    def multiply(left, right):
        out = defaultdict(Q)
        for a, x in left.items():
            for b, y in right.items():
                key = tuple(i+j for i, j in zip(a, b))
                if key[0] < 4:
                    out[key] += x*y
        return out

    series = {(d, d, 0, 0, 0): Q(1) for d in range(4)}  # (1-iu)^(-1)
    for order in (3, 4, 5):
        factor = {}
        for k in range(4):
            key = ((order-2)*k, order*k) + tuple(k*int(r == order) for r in (3, 4, 5))
            factor[key] = Q(1, factorial(k)*factorial(order)**k)
        series = multiply(series, factor)
    integrated = defaultdict(Q)
    for (degree, v, c3, c4, c5), coeff in series.items():
        if v % 2:
            continue
        weight = (-1)**(v//2) * prod(range(1, v, 2))
        integrated[degree, v//2, c3, c4, c5] += weight*coeff
    expected = {(0, 0, 0, 0, 0): 1, (2, 1, 0, 0, 0): -1,
                (2, 2, 1, 0, 0): Q(1, 2), (2, 2, 0, 1, 0): Q(1, 8),
                (2, 3, 2, 0, 0): -Q(5, 24)}
    if dict(integrated) != expected:
        raise AssertionError(integrated)
    print("PASS Gaussian moments through order M^(-3/2)")


# A 2-jet represents a0 + a1*z + a2*z^2 modulo z^3. All operations below
# take the constant coefficient to be 1, except the logarithm output.
def mul(*jets):
    h, k = Q(0), Q(0)
    for a, b in jets:
        k += b+h*a
        h += a
    return h, k


def inv(jet):
    a, b = jet
    return -a, a*a-b


def logjet(jet):
    a, b = jet
    return a, b-a*a/2


def verify_ratio():
    # Y = L_q, z = 1/Y, L_inf = Y + h + d1*z + d2*z^2 + ...
    # a = log q, delta = j_q - j_inf, h = log(1-1/q)/2.
    # The identities below are polynomials of degree <=2 in each of the
    # five variables, so checking three distinct values per variable suffices.
    for j, k, a, delta, h in product(map(Q, (-1, 0, 2)), repeat=5):
        jq = j+delta
        kq = k+2*j*delta-a*delta

        def mean(u, v, shift):
            return -(u+1), v+2*u+(u+1)*shift

        def entropy(u, v, shift):
            return -(u+Q(1, 2)), v+u+(u+Q(1, 2))*shift

        # Divide the two threshold series. The constant exponential
        # exp(2h) cancels I_inf/I_q. Solve for d1,d2 successively.
        def threshold_log_ratio(d1):
            return logjet(mul(inv((h, d1)), mean(j, k, h), inv(mean(jq, kq, 0))))

        d1 = -threshold_log_ratio(0)[0]/2
        d2 = -threshold_log_ratio(d1)[1]/2
        answer = mul((d1, d2+d1*d1/2), inv((h, d1)),
                     entropy(j, k, h), inv(entropy(jq, kq, 0)))
        d = (delta-h)/2
        e = d*(Q(1, 2)-j) + (h*h+delta*delta)/4 + a*delta/2 + d*d/2
        if answer != (d, e):
            raise AssertionError((j, k, a, delta, h, answer, d, e))
    print("PASS two nonconstant coefficients of the general rank ratio")
    d = Q(3, 4)
    if (Q(1, 4)+1)/4 + Q(1, 2) + d*d/2 != Q(35, 32):
        raise AssertionError("q=2 specialization")
    print("PASS q=2 specialization, including 35/32")


if __name__ == "__main__":
    verify_gaussian()
    verify_ratio()
