#!/usr/bin/env python3
"""Numerical search for the discount factor that two to four firms need to share the monopoly output.

These numbers are not proofs. The proved bounds are in Leancollusion/TargetedCartels.lean,
Leancollusion/CredibleThreats.lean and Leancollusion/TwoPeriodsAhead.lean.

By Theorem 27 it is enough to look at punishments that treat all punishers alike. A punishment is a
list of outputs, `l` for the cheater and `h` for each other firm, in units of (a - k) / b. The
search minimizes the discount factor subject to nobody gaining from one departure.

upper: collusion resumes after T periods, so the result is a discount factor that works.
lower: any split of at most the monopoly profit may follow the first T periods, so the result is a
       discount factor that every pure punishment needs.

Usage: uv run --with numpy --with scipy python tools/threshold_search.py [seconds per search]
"""

import sys
import time

import numpy as np
from scipy.optimize import minimize

PERIODS = {2: (2, 4, 6, 8, 10), 3: (2, 4, 6, 8), 4: (2, 4, 6, 8)}
TOLERANCE = 1e-9
SEED = 0


def best_reply(rivals):
    """Profit of the best reply to the rivals' total output."""
    return np.maximum(1 - rivals, 0) ** 2 / 4


def slack(z, n, periods, resume):
    """Constraint slacks. `z` is delta, the two values after the last period, then l and h."""
    d, after_l, after_h = z[:3]
    l, h = z[3:].reshape(periods, 2).T
    share, cheat = 1 / (4 * n), (n + 1) ** 2 / (16 * n * n)
    if resume:
        after_l = after_h = share
    price = 1 - l - (n - 1) * h
    values = []
    for t in range(periods - 1, -1, -1):
        after_l = (1 - d) * l[t] * price[t] + d * after_l
        after_h = (1 - d) * h[t] * price[t] + d * after_h
        values.append((after_l, after_h))
    values = np.array(values[::-1])
    worst = values[0, 0]
    out = [
        values[:, 0] - (1 - d) * best_reply((n - 1) * h) - d * worst,
        values[:, 1] - (1 - d) * best_reply(l + (n - 2) * h) - d * worst,
        [share - (1 - d) * cheat - d * worst, worst],
    ]
    if not resume:
        out.append([1 / 4 - z[1] - (n - 1) * z[2], z[1] - worst, z[2] - worst])
    return np.concatenate(out)


def search(n, periods, resume, seconds, rng):
    """Lowest delta found, and how many random starts reached it."""
    best, hits, stop = 1.0, 0, time.time() + seconds
    while time.time() < stop:
        start = np.concatenate([[rng.uniform(0.1, 0.5)], rng.uniform(0, 0.2, 2),
                                rng.uniform(0, 0.7, 2 * periods)])
        r = minimize(lambda z: z[0], start, method="SLSQP",
                     bounds=[(0.02, 0.9)] + [(0, 0.25)] * 2 + [(0, 3)] * (2 * periods),
                     constraints={"type": "ineq",
                                  "fun": lambda z: 40 * slack(z, n, periods, resume)},
                     options={"maxiter": 600, "ftol": 1e-14})
        if slack(r.x, n, periods, resume).min() < -TOLERANCE:
            continue
        if r.x[0] < best - 1e-7:
            best, hits = r.x[0], 1
        elif r.x[0] < best + 1e-7:
            hits += 1
    return best, hits


def main():
    seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 4
    rng = np.random.default_rng(SEED)
    print("firms  periods  lower limit  works from  (random starts that agree)")
    for n, horizons in PERIODS.items():
        for periods in horizons:
            low, a = search(n, periods, False, seconds, rng)
            high, b = search(n, periods, True, seconds, rng)
            print(f"{n:5}  {periods:7}  {low:11.7f}  {high:10.7f}  ({a}, {b})", flush=True)


if __name__ == "__main__":
    main()
