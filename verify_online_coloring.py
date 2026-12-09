#!/usr/bin/env python3
"""Finite checks for Online List Coloring of Triangle-Free, Clique-Free, and Locally Sparse Graphs.

Run with Python 3.8 or later. Output is deterministic JSON. Pass --output FILE
to write it to a file. Integer and rational checks are independent of a TeX build.
"""

import argparse
import json
import random
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import ceil, comb, factorial, floor, log, log1p, prod
from pathlib import Path


def subsets(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask


def star_table(k, max_degree):
    """Count target assignments on which Lister wins, maximizing over adaptive offers."""
    @lru_cache(None)
    def action_outcomes(offered):
        outcomes = []
        for fires in product(*(range(x + 1) for x in offered)):
            if fires[0] != offered[0]:
                continue  # a queried last token must fire
            delta = [-x for x in offered]
            for j in range(1, k):
                delta[j-1] += offered[j] - fires[j]
            multiplicity = prod(comb(x, y) for x, y in zip(offered, fires))
            outcomes.append((tuple(delta), multiplicity, any(fires)))
        return outcomes

    @lru_cache(None)
    def win(h, counts):
        if h == 0:
            return prod((j + 1)**n for j, n in enumerate(counts))
        if sum(counts) < h:
            return 0
        best = 0
        for offered in product(*(range(n + 1) for n in counts)):
            if not any(offered):
                continue  # a center-only offer immediately saves it
            stall = hit = 0
            for delta, multiplicity, fired in action_outcomes(offered):
                after = tuple(n + change for n, change in zip(counts, delta))
                stall += multiplicity * win(h, after)
                if fired:
                    hit += multiplicity * win(h - 1, after)
            best = max(best, stall, hit)
        return best

    ans = []
    for d in range(1, max_degree + 1):
        count = win(k, (0,)*(k-1) + (d,))
        coupon = sum((-1)**j * comb(k,j) * (k-j)**d for j in range(k+1))
        ans.append((d, count, coupon))
    return ans


def graph_game(n, edges, k):
    """Unrestricted exact Painter/Lister game; all nonempty offers and all independent replies."""
    vertex_bits = [1 << i for i in range(n)]
    edge_masks = [(1 << u) | (1 << v) for u, v in edges]
    independent = [mask for mask in range(1 << n)
                   if all(mask & edge != edge for edge in edge_masks)]
    replies = {mark: [take for take in independent if take & mark == take]
               for mark in range(1 << n)}

    @lru_cache(None)
    def painter(tokens):
        live = sum(bit for bit, left in zip(vertex_bits, tokens) if left > 0)
        urgent = sum(bit for bit, left in zip(vertex_bits, tokens) if left == 1)
        for mark in subsets(live):
            can_answer = False
            for take in replies[mark]:
                if urgent & mark & ~take:
                    continue
                after = list(tokens)
                for i, bit in enumerate(vertex_bits):
                    if take & bit:
                        after[i] = 0
                    elif mark & bit:
                        after[i] -= 1
                if painter(tuple(after)):
                    can_answer = True
                    break
            if not can_answer:
                return False
        return True
    return painter((k,)*n)


def check_rounding():
    """Sequentially round conditional star risks on small, overlapping neighborhoods."""
    rng = random.Random(719)
    checked = 0
    for _ in range(12):
        scopes = [set(rng.sample(range(9), rng.choice([3, 4]))) for _ in range(7)]
        patterns = [{i: rng.randrange(2) for i in scope} for scope in scopes]
        independent = [s for s in range(1 << len(scopes))
                       if all(not (scopes[i] & scopes[j])
                              for i in range(len(scopes)) if s & (1<<i)
                              for j in range(i) if s & (1<<j))]
        # Mixed failure patterns make either outcome able to increase a local risk.
        def poly(mask, q):
            return sum((-1)**bin(s).count('1') * prod(q[i] for i in range(len(q)) if s & (1<<i))
                       for s in independent if s & ~mask == 0)

        def risks(bits):
            return [prod(Fraction(1, 2) if i not in bits else int(bits[i] == wanted)
                         for i, wanted in pattern.items()) for pattern in patterns]

        full = (1 << len(scopes)) - 1
        bits = {}
        for i in rng.sample(range(9),9):
            old = poly(full, risks(bits))
            pairs = []
            for value in (0, 1):
                candidate = bits.copy()
                candidate[i] = value
                pairs.append((poly(full, risks(candidate)), value))
            assert pairs[0][0] + pairs[1][0] == 2*old
            bits[i] = max(pairs)[1]
            q = risks(bits)
            assert all(poly(s,q)>0 for s in range(full+1))
            checked += 1
    return checked


def check_conditional_transfer(n, edges, law):
    """Check conditional drift, positive-part deletion, and Shearer ratios for a finite law."""
    full = (1 << n) - 1
    closed = [1 << v for v in range(n)]
    for u, v in edges:
        closed[u] |= 1 << v
        closed[v] |= 1 << u

    def polynomials(y):
        values = [Fraction(1)] * (full + 1)
        for mask in range(1, full + 1):
            bit = mask & -mask
            v = bit.bit_length() - 1
            values[mask] = values[mask ^ bit] - y[v] * values[mask & ~closed[v]]
        return values

    assert sum(prob for y, prob in law) == 1
    initial = []
    strictly_dependent = False
    for v in range(n):
        masses, moments = defaultdict(Fraction), defaultdict(Fraction)
        for y, prob in law:
            key = tuple(y[i] for i in range(n) if not closed[v] & (1 << i))
            masses[key] += prob
            moments[key] += prob * y[v]
        means = [moments[key] / total for key, total in masses.items()]
        initial.append(max(means))
        strictly_dependent |= max(means) > min(means)

    initial_q = polynomials(initial)
    assert min(initial_q) > 0
    averaged = [Fraction(0)] * (full + 1)
    positive_outside = False
    comparisons = 0
    for y, prob in law:
        raw = polynomials(y)
        clipped = [Fraction(1)] + [Fraction(0)] * full
        for mask in range(1, full + 1):
            deletions = [v for v in range(n) if mask & (1 << v)]
            if raw[mask] > 0 and all(clipped[mask ^ (1 << v)] > 0 for v in deletions):
                clipped[mask] = raw[mask]
            positive_outside |= raw[mask] > 0 and clipped[mask] == 0
            for v in deletions:
                rhs = clipped[mask ^ (1 << v)] - y[v] * clipped[mask & ~closed[v]]
                assert clipped[mask] == max(Fraction(0), rhs)
                comparisons += 1
        for mask, value in enumerate(clipped):
            averaged[mask] += prob * value
    for mask in range(1, full + 1):
        for v in range(n):
            if mask & (1 << v):
                prev = mask ^ (1 << v)
                assert averaged[mask] * initial_q[prev] >= initial_q[mask] * averaged[prev]
    assert averaged[full] >= initial_q[full] > 0
    return comparisons, strictly_dependent, positive_outside


def check_dependent_examples():
    checks = 0
    clipped_positive_raw = False
    for n, edges in [(4, [(0,1),(2,3)]), (5, [(i,i+1) for i in range(4)])]:
        law = []
        for bits in product((0,1), repeat=n):
            k = sum(bits)
            prob = sum(p**k * (1-p)**(n-k) / 2 for p in (Fraction(1,32),Fraction(1,8)))
            y = tuple(Fraction(2,3) if active else Fraction(1,80) for active in bits)
            law.append((y, prob))
        count, dependent, positive_raw = check_conditional_transfer(n, edges, law)
        assert dependent
        clipped_positive_raw |= positive_raw
        checks += count
    assert clipped_positive_raw  # the raw full polynomial alone would misclassify a draw
    for high in (Fraction(1,2), Fraction(5,4)):
        # Exact equality on an edge, or a completely exhausted individual obligation.
        law = []
        for bits in product((0,1), repeat=3):
            k = sum(bits)
            prob = Fraction(1,20)**k * Fraction(19,20)**(3-k)
            y = tuple(high if active else Fraction(1,100) for active in bits)
            law.append((y, prob))
        count, _, _ = check_conditional_transfer(3, [(0,1),(1,2)], law)
        checks += count

    # A Gibbs move on P7, with overlapping risks and a noncomplete square.
    n = 7
    independent = [bits for bits in product((0,1), repeat=n)
                   if all(not (bits[i] and bits[i+1]) for i in range(n-1))]
    normalizer = sum(Fraction(1,2)**sum(bits) for bits in independent)
    law = [(tuple(Fraction(0) if bits[v] else
                  Fraction(3,32)*Fraction(1,2)**sum(bits[u] for u in range(n) if abs(u-v)==1)
                  for v in range(n)), Fraction(1,2)**sum(bits)/normalizer)
           for bits in independent]
    square = [(u,v) for u in range(n) for v in range(u) if u-v <= 2]
    count, dependent, _ = check_conditional_transfer(n, square, law)
    assert dependent
    return checks + count


def independent_thinning(vertices, probabilities):
    for bits in product((0, 1), repeat=len(vertices)):
        included = sum(1 << v for v, bit in zip(vertices, bits) if bit)
        prob = prod(probabilities[v] if bit else 1 - probabilities[v]
                    for v, bit in zip(vertices, bits))
        yield included, prob


def check_layers():
    """Enumerate the full rational sampler law on K_{2,2,2} after each layer."""
    n = 6
    neigh = [sum(1 << j for j in range(n) if i//2 != j//2) for i in range(n)]
    keep, g = Fraction(2, 3), Fraction(1, 4)
    law = dict(independent_thinning([0, 1], [g]*n))
    for layer in ([2, 3], [4, 5]):
        thinned = defaultdict(Fraction)
        for mask, prob in law.items():
            vertices = [v for v in range(n) if mask & (1 << v)]
            for take, mass in independent_thinning(vertices, [keep]*n):
                thinned[take] += prob * mass
        g *= keep
        chance = {v: sum(mass for mask, mass in thinned.items() if not (mask & neigh[v]))
                  for v in layer}
        assert all(clear >= g for clear in chance.values())
        rates = {v: g/chance[v] for v in layer}
        law = defaultdict(Fraction)
        for mask, prob in thinned.items():
            free = [v for v in layer if not (neigh[v] & mask)]
            for take, mass in independent_thinning(free, rates):
                law[mask | take] += prob * mass
        assert sum(law.values()) == 1
        for v in range(layer[-1] + 1):
            assert sum(p for mask,p in law.items() if mask & (1 << v)) == g
        assert all(not any(mask & (1<<v) and mask & neigh[v] for v in range(n)) for mask in law)
    return g


def check_modifier(n, edges, initial_mass, clique, cost=Fraction(1,4)):
    """Enumerate the full joint factor law, including recursive buckets and empty choices."""
    adj = {i: {v for u,v in edges if u == i} | {u for u,v in edges if v == i}
           for i in range(n)}

    @lru_cache(None)
    def law(vertices, masses, t, c):
        size = len(vertices)
        total = sum(masses)
        if t == 2 or not total:
            assert not total or all(not (adj[v] & set(vertices)) for v in vertices)
            return {(1,)*size: Fraction(1)}
        draws = max(1, ceil(4*total/c))
        partitions = defaultdict(Fraction)
        for centers in product(range(size), repeat=draws):
            buckets = tuple(next((i for i,u in enumerate(centers,1)
                                  if vertices[u] in adj[v]), 0) for v in vertices)
            partitions[buckets] += prod(masses[i]/total for i in centers)
        result = defaultdict(Fraction)
        for groups, prob in partitions.items():
            for j in range(draws + 1):
                pi = Fraction(1,2) if j == 0 else Fraction(1,2*draws)
                indices = [i for i,bucket in enumerate(groups) if bucket == j]
                sub = {(1,)*len(indices): Fraction(1)}
                if j and indices:
                    sub = law(tuple(vertices[i] for i in indices),
                              tuple(masses[i]/pi for i in indices), t-1, c/2)
                for factors, weight in sub.items():
                    vector = [0]*size
                    for i, value in zip(indices, factors):
                        vector[i] = value/pi
                    result[tuple(vector)] += prob*pi*weight
        assert sum(result.values()) == 1
        for i,v in enumerate(vertices):
            assert sum(vector[i]*p for vector,p in result.items()) == 1
            joint = sum(p*vector[i]*sum(masses[j]*vector[j] for j,u in enumerate(vertices)
                                        if u in adj[v]) for vector,p in result.items())
            assert joint <= c
        return dict(result)

    dist = law(tuple(range(n)), tuple(initial_mass), clique, cost)
    # Check the weighted pair estimate when a pivot sees the whole neighborhood.
    y = Fraction(1,5)
    for v, mass in enumerate(initial_mass):
        other = sum(initial_mass[u] for u in adj[v])
        new_energy = (1-y)*mass*other
        new_energy += 2*y*sum(p*z[v]*mass*sum(z[u]*initial_mass[u] for u in adj[v])
                              for z,p in dist.items())
        old_energy = mass*(other+y)
        assert new_energy <= old_energy - (1-2*cost)*y*mass
    return len(dist)


def check_offers_and_gibbs():
    """Test the maximizing set on every offer and the conditional Gibbs formula on C5."""
    graphs = [
        (5, [(i, (i+1)%5) for i in range(5)]),
        (6, [(u,v) for u in range(6) for v in range(u) if u//2 != v//2]),
    ]
    offers = conditional_tests = 0
    for n, edges in graphs:
        vertices = range(n)
        neighbors = [sum(1<<v for v in vertices if (u,v) in edges or (v,u) in edges)
                     for u in vertices]
        independent = [mask for mask in range(1<<n)
                       if all(not (mask & (1<<u) and mask & (1<<v)) for u,v in edges)]
        for mark in range(1, 1<<n):
            choices = list(subsets(mark)) + [0]
            for level in (1,2,3):
                def objective(mask):
                    covered_edges = sum(bool(mask & (1<<u) and mask & (1<<v)) for u,v in edges)
                    return level*bin(mask).count('1') - covered_edges
                core = max(choices, key=objective)
                for v in vertices:
                    if not mark & (1<<v):
                        continue
                    degree = bin(neighbors[v] & core).count('1')
                    assert degree <= level if core & (1<<v) else degree >= level
                offers += 1
            if n != 5:
                continue
            for v in vertices:
                if not mark & (1<<v):
                    continue
                ext_mask = mark & ~(neighbors[v] | (1<<v))
                mass = defaultdict(Fraction)
                numerator = defaultdict(Fraction)
                for take in independent:
                    if take & ~mark:
                        continue
                    outside = take & ext_mask
                    prob_weight = Fraction(1,2)**bin(take).count('1')
                    mass[outside] += prob_weight
                    if not take & (1<<v):
                        hits = bin(neighbors[v] & take).count('1')
                        numerator[outside] += prob_weight*Fraction(1,2)**hits
                for outside, total in mass.items():
                    z = sum(bool(neighbors[v] & mark & (1<<u)) and not (neighbors[u] & outside)
                            for u in vertices)
                    formula = Fraction(5,4)**z / (Fraction(1,2) + Fraction(3,2)**z)
                    assert numerator[outside]/total == formula
                    conditional_tests += 1
    return offers, conditional_tests


def check_sparse_moment():
    """Verify the Bernoulli conditional-size bound on every four-vertex graph."""
    vertices = range(4)
    pairs = [(i,j) for i in vertices for j in vertices if i < j]
    tests = 0
    for graph in range(1 << len(pairs)):
        edges = [pair for i, pair in enumerate(pairs) if graph & (1 << i)]
        sizes = [bin(mask).count('1') for mask in range(16)
                 if all(not (mask & (1 << i) and mask & (1 << j)) for i,j in edges)]
        for fugacity in (Fraction(1,16), Fraction(1,8)):
            q = fugacity / (1 + fugacity)
            mass = sum(fugacity**k for k in sizes)
            expected = sum(k * fugacity**k for k in sizes) / mass
            edge_error = len(edges) * q*q
            assert expected >= (1-edge_error)*len(vertices)*q - 2*edge_error
            tests += 1
    return tests


def check_countermodels():
    """Enumerate the two-center attack, global round clocks and Gibbs endpoint dependence."""
    vectors = list(product((1,2), repeat=2))
    assert sum(a != b or a == b == 2 for a,b in vectors) == 3
    assert sum(a != b for a,b in vectors) == 2
    for clock in product((0,1), repeat=4):
        first = all(any(clock[i] == 0 for i in pair) for pair in [(0,1),(2,3)])
        second = all(clock[i] == 1 or clock[j] == 1 for i in (0,1) for j in (2,3))
        assert not (first and second)
    checked = 0
    for n in range(2,10):
        independent = [bits for bits in product((0,1), repeat=n)
                       if all(not (bits[i] and bits[i+1]) for i in range(n-1))]
        for activity in (Fraction(1,3), Fraction(1)):
            weights = [activity**sum(bits) for bits in independent]
            total = sum(weights)
            endpoint = sum(w for w, bits in zip(weights, independent) if bits[0])
            joint = sum(w for w, bits in zip(weights, independent) if bits[0] and bits[-1])
            assert total*joint - endpoint**2 == (-1)**(n-1)*activity**n
            checked += 1
    return len(vectors), 16, checked


def check_regular_attack():
    """Eight disjoint K_{4,4} blocks in a connected 8-regular 64-vertex graph."""
    n = 32
    adj = [{(i+s) % n for s in range(-3,5)} for i in range(n)]
    assert all(len(nbrs) == 8 for nbrs in adj)
    assert all(sum(j in nbrs for nbrs in adj) == 8 for j in range(n))
    for begin in range(0, n, 4):
        block = set(range(begin, begin+4))
        assert all(block <= adj[i] for i in block)
    together = switch = 0
    for targets in product(range(1,5), repeat=4):
        primary = len(set(targets)) == 4
        # Dry-query to residual one if the primary's first mark was clear.
        spare = 1 not in targets and all(t == 4 for t in targets)
        together += int(primary)
        switch += int(primary or spare)
    assert (together, switch) == (24, 25)
    return 1 - (1-Fraction(switch, 256))**8


def check_clique_neighborhoods():
    """Compute the miss moment independently from every labeled graph on at most five neighbors."""
    by_order = {}
    for order in range(6):
        pairs = list(combinations(range(order), 2))
        subsets_by_size = [(mask, bin(mask).count("1")) for mask in range(1 << order)]
        count = 0
        for graph in range(1 << len(pairs)):
            edges = [(1 << i) | (1 << j) for bit, (i, j) in enumerate(pairs) if graph & (1 << bit)]
            nonedges = [(1 << i) | (1 << j) for bit, (i, j) in enumerate(pairs) if not graph & (1 << bit)]
            clique = max(size for mask, size in subsets_by_size if all(mask & e != e for e in nonedges))
            omega = max(2, 1 + clique)
            d = max(2, order)
            activity = max(4 * d**4, 16 * d**3)
            q = Fraction(omega - 1, omega)
            sizes = [size for mask, size in subsets_by_size if all(mask & e != e for e in edges)]
            z = sum(activity**i for i in sizes)
            moment = sum((activity * q)**i for i in sizes) / (activity + z)
            assert moment <= q*q + Fraction(d + 1, activity)
            maximum = max(1, max(sizes))
            interior_maxima = sum(i == maximum for i in sizes)
            zero_temperature = q**maximum * interior_maxima / (int(maximum == 1) + interior_maxima)
            assert zero_temperature <= q*q
            if not nonedges:
                assert moment == (1 + order * activity * q) / (1 + (order + 1)*activity)
            count += 1
        by_order[order] = count
    return by_order


def check_clique_initialization():
    """Certify each ceiling and risk inequality by integer powers and a rational enclosure of exp(4)."""
    terms = 48
    exp_low = sum(Fraction(4**j, factorial(j)) for j in range(terms))
    exp_high = exp_low + Fraction(4**terms, factorial(terms)) / (1 - Fraction(4, terms + 1))
    cases = 0
    for d in range(2, 65):
        for omega in range(2, d + 2):
            ratio = Fraction(omega, omega - 1)
            # A float proposes the integer. The next two tests certify it from both sides.
            k = ceil(d / 2 + (log(d) + 2) / log1p(1 / (omega - 1)))
            assert ratio**(2*(k-1)-d) < d*d*exp_low
            assert ratio**(2*k-d) >= d*d*exp_high
            activity = max(4*d**4, 16*d**3)
            m = 1 / ratio**2 + Fraction(d + 1, activity)
            assert 0 < m < 1
            assert 4*(d*d + 1)*ratio**d*m**k <= 1
            cases += 1
    return {"degrees": [2, 64], "all_feasible_clique_numbers": True, "pairs_checked": cases}


# All endpoints in the logarithm calculation are fractions. Rounding outward
# to a dyadic grid keeps intermediate numerators and denominators small.
GRID = 1 << 408
LOG_TERMS = 132


def enclose(low, high):
    return Fraction(floor(low * GRID), GRID), Fraction(ceil(high * GRID), GRID)


@lru_cache(None)
def unit_log_bounds(x):
    """2*atanh((x-1)/(x+1)), including an upper bound on the positive tail."""
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    z2 = z*z
    term_low, term_high = enclose(z, z)
    low = high = Fraction(0)
    for j in range(LOG_TERMS):
        low += term_low / (2*j + 1)
        high += term_high / (2*j + 1)
        term_low, term_high = enclose(term_low*z2, term_high*z2)
    tail = term_high / ((2*LOG_TERMS + 1) * (1 - z2))
    return enclose(2*low, 2*(high + tail))


@lru_cache(None)
def log_bounds(value):
    x = Fraction(value)
    assert x > 0
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    reduced = x / Fraction(2)**exponent
    if reduced < 1:
        exponent -= 1
        reduced *= 2
    two_low, two_high = unit_log_bounds(Fraction(2))
    low, high = unit_log_bounds(reduced)
    offsets = (exponent*two_low, exponent*two_high)
    return low + min(offsets), high + max(offsets)


def exp_minus_bounds(x):
    """Alternating Taylor partial sums of adjacent orders, for 0 <= x <= 1."""
    assert 0 <= x <= 1
    term = total = Fraction(1)
    for j in range(1, 19):
        term *= -x / j
        total += term
    return enclose(total - term*x/19, total)


def check_triangle_initialization():
    """Certify the continuous maximum of the miss moment and the rounded token count."""
    assert log_bounds(8886110)[1] < 16 < log_bounds(8886111)[0]
    cases = []
    for d in (8886111, 10**7, 2**30, 10**12, 2**64, 10**26):
        u_low, u_high = log_bounds(d)
        log_u_low = log_bounds(u_low)[0]
        log_u_high = log_bounds(u_high)[1]
        den_low = u_low - 3*log_u_high - 3
        den_high = u_high - 3*log_u_low - 3
        k = ceil(d / den_high)
        assert k == ceil(d / den_low)
        theta_low, theta_high = u_low**2/d, u_high**2/d
        lam_low, lam_high = 1/u_high, 1/u_low
        spin_low = exp_minus_bounds(theta_high)[0]
        spin_high = exp_minus_bounds(theta_low)[1]
        a_low = 1 - log_bounds(1 + lam_high*spin_high)[1] / log_bounds(1 + lam_low)[0]
        a_high = 1 - log_bounds(1 + lam_low*spin_low)[0] / log_bounds(1 + lam_high)[1]
        assert 0 < a_low <= a_high < lam_low / (1 + lam_low)
        # -log M = a log(lambda/a) + (1-a) log(1/(1-a)).
        gain_low = a_low * log_bounds(lam_low / a_high)[0]
        gain_low += (1-a_high) * log_bounds(1 / (1-a_low))[0]
        assert gain_low >= theta_high*(u_high - 3*log_u_low - 1)
        log_risk_high = d*theta_high - k*gain_low
        margin = -log_bounds(4*(d*d + 1))[1] - log_risk_high
        assert margin > 0
        cases.append({"degree": d, "tokens": k, "certified_log_slack_at_least": floor(margin)})
    return cases


def check_one_token_covers():
    """Compare the worst cover's legal replies with ordinary painting on every four-vertex offer."""
    n = 4
    edge_masks = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    count = 0
    for graph in range(1 << len(edge_masks)):
        for offer in range(1, 1 << n):
            edges = [e for j, e in enumerate(edge_masks) if graph & (1 << j) and e & offer == e]
            actions = list(subsets(offer)) + [0]
            ordinary = {a for a in actions if all(a & e != e for e in edges)}
            common = set(actions)
            for cover in range(1 << len(edges)):
                conflicts = [e for j, e in enumerate(edges) if cover & (1 << j)]
                legal = {a for a in actions if all(a & e != e for e in conflicts)}
                assert ordinary <= legal
                common &= legal
                count += 1
            assert common == ordinary
    return count


def check_exterior_completions():
    """Compare global laws and local conditional laws for every four-vertex graph and offer."""
    n = 4
    pairs = list(combinations(range(n), 2))
    finite_tests = maximum_tests = 0
    for graph in range(1 << len(pairs)):
        neighbors = [0] * n
        for j, (v, w) in enumerate(pairs):
            if graph & (1 << j):
                neighbors[v] |= 1 << w
                neighbors[w] |= 1 << v
        masks = range(1 << n)
        sizes = [bin(mask).count("1") for mask in masks]
        independent = [mask for mask in masks if all(
            not (mask & (1 << v) and mask & neighbors[v]) for v in range(n))]
        cliques = [mask for mask in masks if all(
            not mask & (1 << v) or not mask & ~(neighbors[v] | (1 << v)) for v in range(n))]
        d = max(2, max(sizes[adj] for adj in neighbors))
        omega = max(2, max(sizes[mask] for mask in cliques))
        q = Fraction(omega - 1, omega)
        activity = max(4*d**4, 16*d**3)
        for offer in range(1, 1 << n):
            legal = [mask for mask in independent if not mask & ~offer]
            maximum_size = max(sizes[mask] for mask in legal)
            for v in range(n):
                center = 1 << v
                if not offer & center:
                    continue
                closed = center | neighbors[v]
                exterior_groups = defaultdict(list)
                for mask in legal:
                    exterior_groups[mask & ~closed].append(mask)
                for exterior, completions in exterior_groups.items():
                    unavailable = 0
                    for w in range(n):
                        if exterior & (1 << w):
                            unavailable |= neighbors[w]
                    available = neighbors[v] & offer & ~unavailable
                    local = [mask for mask in independent if not mask & ~available]
                    weight = sum(activity**sizes[mask] for mask in completions)
                    numerator = sum(activity**sizes[mask] * q**sizes[mask & neighbors[v]]
                                    for mask in completions if not mask & center)
                    predicted = sum((activity*q)**sizes[mask] for mask in local) / (
                        activity + sum(activity**sizes[mask] for mask in local))
                    assert numerator / weight == predicted
                    finite_tests += 1
                    actual_maxima = {mask & closed for mask in completions if sizes[mask] == maximum_size}
                    if actual_maxima:
                        possible = [center] + local
                        largest = max(sizes[mask] for mask in possible)
                        assert actual_maxima == {mask for mask in possible if sizes[mask] == largest}
                        moment = sum((q**sizes[mask] for mask in actual_maxima if not mask & center),
                                     Fraction(0))
                        assert moment / len(actual_maxima) <= q*q
                        maximum_tests += 1
    return {"finite_fugacity_exteriors": finite_tests, "maximum_set_exteriors": maximum_tests}


def check_future_conditioning():
    """Enumerate primary loss conditional on all remote centers surviving."""
    target_pairs = list(product((1, 2), repeat=2))
    results = {}
    for remote_count in range(6):
        remote_survival = primary_loss = 0
        for primary, *remotes in product(target_pairs, repeat=remote_count + 1):
            gate = primary == (2, 2)
            if gate or all(a == b for a, b in remotes):
                remote_survival += 1
                primary_loss += int(gate)
        conditional = Fraction(primary_loss, remote_survival)
        assert conditional == Fraction(2**remote_count, 2**remote_count + 3)
        results[remote_count] = str(conditional)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write JSON to this path (default: standard output)")
    options = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled; run Python without -O")
    stars = {}
    for k, max_degree in [(2, 8), (3, 14), (4, 10), (5, 5)]:
        table = star_table(k, max_degree)
        assert all(a == b for _, a, b in table)
        stars[k] = [{"leaves": d, "loss_assignments": a, "assignments": k**d} for d, a, _ in table]
    c4 = [(i, (i+1) % 4) for i in range(4)]
    c5 = [(i, (i+1) % 5) for i in range(5)]
    cube = [(i, i ^ (1 << j)) for i in range(8) for j in range(3) if i < (i ^ (1 << j))]
    def bipartite(a, b):
        return [(u, v) for u in range(a) for v in range(a, a+b)]
    games = []
    for name, n, edges, k, expected in [
        ("C4", 4, c4, 2, True), ("C5", 5, c5, 2, False),
        ("K2,3", 5, bipartite(2,3), 2, True), ("K2,4", 6, bipartite(2,4), 2, False),
        ("K3,3", 6, bipartite(3,3), 2, False), ("K3,3", 6, bipartite(3,3), 3, True),
        ("cube", 8, cube, 2, False)]:
        outcome = graph_game(n, edges, k)
        assert outcome is expected
        games.append({"graph": name, "tokens": k, "painter_wins": outcome})
    targets, clocks, endpoints = check_countermodels()
    offers, gibbs = check_offers_and_gibbs()
    results = {
        "adaptive_stars": stars,
        "full_information_games": games,
        "affine_coordinate_steps": check_rounding(),
        "clipped_deletions": check_dependent_examples(),
        "conditional_gibbs_identities": gibbs,
        "sparse_moment_checks": check_sparse_moment(),
        "clique_neighborhoods_by_order": check_clique_neighborhoods(),
        "finite_fugacity_initialization": check_clique_initialization(),
        "triangle_free_initialization": check_triangle_initialization(),
        "one_token_round_covers": check_one_token_covers(),
        "conditional_completion_laws": check_exterior_completions(),
        "countermodels": {"two_leaf_targets": targets, "shared_clocks": clocks,
                          "primary_loss_given_remote_survival": check_future_conditioning(),
                          "path_covariances": endpoints, "eight_block_loss": str(check_regular_attack())},
        "auxiliary_sampler_checks": {
            "offer_subgraph_checks": offers,
            "tripartite_marginal": str(check_layers()),
            "path_factor_outcomes": check_modifier(3, [(0,1),(1,2)], [Fraction(1,12)]*3, 3),
            "triangle_factor_outcomes": check_modifier(3, [(0,1),(1,2),(2,0)], [Fraction(1,32)]*3, 4)},
        "status": "passed"}
    output = json.dumps(results, indent=2, sort_keys=True) + "\n"
    if options.output:
        options.output.write_text(output, encoding="utf-8")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
