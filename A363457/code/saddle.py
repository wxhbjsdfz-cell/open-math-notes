#!/usr/bin/env python3
"""Floating-point illustrations of the two saddle equations in the paper.

The asymptotic expansion is a theorem as n tends to infinity. The numerical
values here are approximations, not rigorous intervals or exact ranks.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from math import exp, expm1, fsum, isfinite, log, log1p, pi, sqrt

from primorial import primes


@dataclass(frozen=True)
class Point:
    t: float
    F: float
    K1: float
    V: float
    K3: float
    K4: float

    @property
    def threshold(self) -> float:
        return self.K1 / self.t

    @property
    def correction(self) -> float:
        v, c, d = self.V, self.K3, self.K4
        return -1/v + c/(2*v**2) + d/(8*v**2) - 5*c*c/(24*v**3)

    def log_count(self, corrected: bool = True) -> float:
        main = self.F + self.K1 - 0.5*log(2*pi*self.V)
        return main + (self.correction if corrected else 0)


class PrimeLogs:
    """Lazily extend a list of logarithms of successive primorials."""

    def __init__(self, cutoff: float = 54.0):
        self.cutoff = cutoff
        self.weights: list[float] = []
        self._ps = primes()

    def point(self, t: float, distinct: bool) -> Point:
        if not isfinite(t) or t <= 0:
            raise ValueError("positive finite t required")
        # Retain the first term beyond the cutoff. The scaled weights
        # increase by at least t*log(2), so the neglected tails decay
        # geometrically up to polynomial factors. See VERIFICATION.md.
        stop = self.cutoff + max(0.0, -2*log(t))
        while not self.weights or self.weights[-1]*t < stop:
            last = self.weights[-1] if self.weights else 0.0
            self.weights.append(last + log(next(self._ps)))
        rows = []
        sign = -1 if distinct else 1
        for w in self.weights:
            x = t*w
            z = exp(-x)
            if distinct:
                f, u = log1p(z), x/(1+z)
            else:
                den = -expm1(-x)
                f = -log(den) if x < 0.5 else -log1p(-z)
                u = x/den
            v = z*u*u
            rows.append((f, z*u, v, v*u*(1 + sign*z),
                         v*u*u*(1 + sign*4*z + z*z)))
            if x >= stop:
                break
        return Point(t, *(fsum(col) for col in zip(*rows)))


def _solve(logs: PrimeLogs, distinct: bool, target: float,
           corrected: bool) -> Point:
    """Bisection on the small-t branch for the large arguments used here."""
    def residual(t: float) -> float:
        p = logs.point(t, distinct)
        return (p.log_count(corrected) if distinct else p.threshold) - target

    hi = 1.0
    if residual(hi) > 0:
        raise ValueError("target is below the numerical bracket")
    lo = hi/2
    while residual(lo) < 0:
        hi, lo = lo, lo/2
    for _ in range(56):
        mid = (hi+lo)/2
        if mid == hi or mid == lo:
            break
        if residual(mid) > 0:
            lo = mid
        else:
            hi = mid
    return logs.point((hi+lo)/2, distinct)


def estimate(n: int, corrected: bool = True,
             cutoff: float = 54) -> tuple[Point, Point]:
    """Solve log R_2(T)=log n then evaluate log R_infinity at the same T."""
    if n < 10:
        raise ValueError("use n >= 10 for these numerical illustrations")
    logs = PrimeLogs(cutoff)
    d = _solve(logs, True, log(n), corrected)
    u = _solve(logs, False, d.threshold, corrected)
    return d, u


def scaled_excess(n: int, rank: int) -> float:
    """Tends to 3 log(2)/4. Convergence on ordinary inputs is slow."""
    return (log(rank)/(sqrt(2)*log(n))-1)*log(log(n))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--uncorrected", action="store_true")
    args = parser.parse_args()
    try:
        corrected = not args.uncorrected
        d, u = estimate(args.n, corrected)
        result = u.log_count(corrected)
        print(f"n = {args.n}\nt_2 = {d.t:.12g}\nt_inf = {u.t:.12g}")
        print(f"T = {d.threshold:.12g}\nestimated log rank = {result:.12g}")
        if result < 700:
            print(f"estimated rank = {exp(result):.12g}")
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
