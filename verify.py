#!/usr/bin/env python3
"""Exact checks for three-server homomorphic secret sharing of bitwise AND.

The finite lower bounds use necessary conditions on reply tables. The
construction is checked separately by counting views and reply triples.
All arithmetic uses integers or exact fractions from the standard library.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, permutations, product
from operator import or_


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def bit_splits(budget):
    # Shorter replies can be padded. Server labels can be permuted.
    return [v for v in product(range(budget + 1), repeat=3)
            if sum(v) == budget and v[0] >= v[1] >= v[2]]


# Shannon LP. Bit 0 indexes Z, bits 1,2,3 index M_1,M_2,M_3.
Z = 1
SERVERS = (2, 4, 8)
ALL = 15


def rank_point(n, caps):
    """A rational feasible point if every pair of capacities sums to at least n."""
    small, mid, big = sorted(zip(caps, SERVERS))
    t = min(Fraction(n, 2), Fraction(small[0]))
    extra = n - 2 * t

    def h(mask):
        count = sum(bool(mask & m) for m in SERVERS)
        first = (2 + min(1, count)) if mask & Z else count
        second = min(2, sum(bool(mask & m) for m in (Z, mid[1], big[1])))
        return first * t + second * extra

    return tuple(map(h, range(16)))


def verify_point(n, caps, h):
    check(h[0] == 0 and h[Z] == n and h[ALL] == h[ALL ^ Z])
    for i, cap in zip(SERVERS, caps):
        check(h[i] <= cap and h[i | Z] == n + h[i])
    for a, b in product(range(16), repeat=2):
        check(h[a] + h[b] >= h[a | b] + h[a & b])
        if a & b == a:
            check(h[a] <= h[b])


def dual_certificate():
    # Coefficient vectors of inequalities, in coordinates h[0],...,h[15].
    def form(*terms):
        return tuple(sum(s for s, t in terms if t == m) for m in range(16))

    def sub(a, b):
        return form((1, a), (1, b), (-1, a | b), (-1, a & b))

    def add(rows):
        return tuple(map(sum, zip(*rows)))

    cuts = []
    for i in SERVERS:
        j, k = (m for m in SERVERS if m != i)
        # First two rows are submodularities. Next is monotonicity.
        # The last three are zero using correctness, privacy and normalization.
        cut = add([sub(j, k), sub(i, j | k),
                   form((1, ALL), (-1, Z | i)),
                   form((1, ALL ^ Z), (-1, ALL)),
                   form((1, Z | i), (-1, Z), (-1, i)),
                   form((2, 0))])
        check(cut == form((1, j), (1, k), (-1, Z)))
        cuts.append(cut)
    check(add(cuts) == form((2, 2), (2, 4), (2, 8), (-3, Z)))


def shannon_lp(n):
    caps = (Fraction(n, 2),) * 3
    point = rank_point(n, caps)
    verify_point(n, caps, point)
    optimum = sum(point[m] for m in SERVERS)
    check(optimum == Fraction(3 * n, 2))
    feasible = []
    for bits in bit_splits(3 * n - 1):
        if bits[1] + bits[2] < n:  # certified by the cut opposite server 1
            continue
        verify_point(n, bits, rank_point(n, bits))
        feasible.append(bits)
    return optimum, feasible


# Arbitrary decoder. A partition of the possible y's by one server's reply
# must have blocks of size <= the other unfixed server's alphabet size.
def partitions(size, cap, max_block):
    counts = [0] * min(size, cap)
    labels = []

    def rec(used):
        if len(labels) == size:
            yield tuple(labels)
            return
        for j in range(min(used + 1, len(counts))):
            if counts[j] < max_block:
                counts[j] += 1
                labels.append(j)
                yield from rec(max(used, j + 1))
                labels.pop()
                counts[j] -= 1

    yield from rec(0)


@lru_cache(None)
def projection_min(n, b, c):
    q = 1 << n
    faces = [[y for y in range(q) if y & z == z] for z in range(q)]
    return min(sum(len({p[y] for y in face}) for face in faces)
               for p in partitions(q, b, c))


def projection_test(n, bits):
    for _, j, k in permutations(bits):
        b, c = 1 << j, 1 << k
        if b * c < projection_min(n, b, c):
            return False
    return True


# Exact CSP for the necessary rectangle of a relabelled-XOR decoder.
# Fix a server-2 x-share and a server-3 y-share. Complete shares for each
# x and y separately. After normalization the short server's entries are
# P(x & y) ^ row[x] ^ col[y]. Both offsets at zero vanish.
def feasible_rectangle(p, palette):
    q = len(p)
    allowed = tuple(v for v in range(q) if (palette >> v) & 1)
    # translates[t] is the set of d such that d XOR t lies in the palette.
    translates = [sum(1 << (t ^ v) for v in allowed) for t in range(q)]
    # Row 0 leaves each column offset in the palette. Column 0 is fixed.
    def rec(x, domains):
        if x == q:
            return True
        for offset in allowed:
            updated = []
            for y, domain in enumerate(domains, 1):
                d = domain & translates[p[x & y] ^ offset]
                if not d:
                    break
                updated.append(d)
            else:
                if rec(x + 1, updated):
                    return True
        return False

    return rec(1, [palette] * (q - 1))


def canonical_permutations(q):
    # Apply a single invertible linear change of basis to all output labels.
    # Normalize the first independent images to 1,2,4,... in their order.
    for tail in permutations(range(1, q)):
        rank = 0
        for v in tail:
            if v >= 1 << rank:
                if v != 1 << rank:
                    break
                rank += 1
        else:
            yield (0,) + tail


def xor_csp(n):
    q = 1 << n
    reps = list(canonical_permutations(q))
    check(len(reps) == (1, 1, 30)[n - 1])
    # In an actual scheme each used symbol is possible even at input (0,0).
    # Thus for every s in S, the translated palette S+s must pass the CSP.
    calls = 0
    for k in range(1, q + 1):
        for p in reps:
            tested = {}
            for tail in combinations(range(1, q), k - 1):
                values = (0,) + tail
                for s in values:
                    palette = sum(1 << (s ^ v) for v in values)
                    if palette not in tested:
                        tested[palette] = feasible_rectangle(p, palette)
                        calls += 1
                    if not tested[palette]:
                        break
                else:
                    return k, calls
    raise AssertionError('full palette must work')


# Full 2,2,1 impossibility. A rectangle is a pair of reply maps a(x), b(y).
# A set of required (a,b,z) labels is a 64-bit mask with one nibble per cell.
V = range(4)


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def pattern(seq):
    first = {}
    return tuple(first.setdefault(x, len(first)) for x in seq)


def label(a, b, x, y):
    return 16*a[x] + 4*b[y] + (x & y)


def rectangle(a, b):
    result = 0
    for x, y in product(V, repeat=2):
        result |= 1 << label(a, b, x, y)
    return result


def orbit(a, b, u):
    # Simultaneous coordinate exchange, plus transposing the table
    # and exchanging input and server roles. Normalize the reply names.
    choices = []
    for perm in ((0, 1, 2, 3), (0, 2, 1, 3)):
        f, g = (pattern(t[i] for i in perm) for t in (a, b))
        choices.extend([(f, g), (g, f)])
    return -bin(u).count('1'), min(choices)


def dual_reject(pairs, doubles, steps):
    """Only a fully checked separating certificate can return True."""
    sparse = []
    for a, b in pairs:
        v = []
        # E[1{p(i)=p(j)} (1 + 1{cell double}) - 1] <= 0.
        for k, (p, q) in enumerate(((a, b), (b, a))):
            for i, j in combinations(V, 2):
                for y in V:
                    if not ((i ^ j) & y):
                        cell = 4*p[i] + q[y] if k == 0 else 4*q[y] + p[i]
                        v.append(int(p[i] == p[j]) * (1 + int(cell in doubles)) - 1)
        boundary = len(v)
        # These last columns have expectation zero, by privacy.
        for t in (a, b):
            v.extend(int(t[x] == s) - int(t[0] == s) for x in (1, 2, 3) for s in V)
        sparse.append([(i, s) for i, s in enumerate(v) if s])

    def dot(row):
        return sum(weights[i] * s for i, s in row)

    weights = [0] * len(v)
    for _ in range(steps):
        success = True
        for row in sparse:
            if dot(row) > 0:
                continue
            success = False
            for i, s in row:
                weights[i] += s
                if i < boundary and weights[i] < 0:
                    weights[i] = 0
        if success:
            check(min(weights[:boundary]) >= 0 and all(dot(r) > 0 for r in sparse))
            return True
    return False  # Failure to find a certificate just continues the search.


def orientation_reject(pairs, u, doubles):
    """Check all decoders consistent with u, in parallel using Python integers."""
    # At a double cell the short reply assigns one bit value to each output.
    # Swap both bit names globally to fix the last such choice.
    d = len(doubles)
    num = 1 << max(0, d - 1)
    full = (1 << num) - 1
    # For j<d-1 this bitset selects orientation numbers with j-th bit zero.
    bits = [full // ((1 << (1 << j)) + 1) for j in range(d-1)] + [full]
    choices = {}
    for i in indices(u):
        cell = i // 4
        if cell not in doubles:
            choices[i] = (full, full)  # allow either bit at a singleton
        else:
            m = bits[doubles.index(cell)]
            if i % 4 != min(indices((u >> (4*cell)) & 15)):
                m ^= full
            choices[i] = (m, full ^ m)

    def line(positions):
        mask = [full]
        for pos in positions:
            mask = [v & r for v in mask for r in choices[pos]]
        return mask

    tables = []
    required = [[] for _ in range(32)]
    for k, (a, b) in enumerate(pairs):
        for j, t in enumerate(a + b):
            required[4*j + t].append(k)
        tables.append([line(label(a, b, x, y) for y in V) for x in V] +
                      [line(label(a, b, x, y) for x in V) for y in V])
    labels = [rectangle(a, b) for a, b in pairs]
    for i in indices(u):
        required.append([k for k, lab in enumerate(labels) if lab >> i & 1])

    live = [full] * len(tables)
    valid = full
    while valid:
        before = live[:]
        # The four rows have equal marginal laws, as do the four columns.
        # Keep words possible at every index in the same direction.
        for start in (0, 4):
            for word in range(16):
                common = valid
                for j in range(start, start + 4):
                    common &= reduce(or_, (t[j][word] & r for r, t in zip(live, tables)), 0)
                    if not common:
                        break
                for t in tables:
                    for j in range(start, start + 4):
                        t[j][word] &= common
        for i, t in enumerate(tables):
            for row in t:
                live[i] &= reduce(or_, row)
        for group in required:
            valid &= reduce(or_, (live[i] for i in group), 0)
        live = [r & valid for r in live]
        if before == live:
            break
    return not valid


def two_bit_search():
    """Exhaust all supports via the union of labels of supported rectangles."""
    maps = [p for p in product(V, repeat=4) if max(map(p.count, V)) <= 2]
    allowed = {i for i in range(16) if bin(i).count('1') <= 2}

    def fits(u):
        return all(((u >> (4*j)) & 15) in allowed for j in range(16))

    candidates = []
    for p, q in product(maps, repeat=2):
        u = rectangle(p, q)
        if fits(u):
            candidates.append((orbit(p, q, u), p, q, u))
    candidates.sort(reverse=True)
    check(len(maps) == 204 and len(candidates) == 27360)

    # Guess the least orbit key occurring with positive probability.
    # The prefix ending at the last occurrence includes all larger keys.
    roots = {}
    for i, (key, a, b, u) in enumerate(candidates):
        _, root = roots.get(key, (0, None))
        roots[key] = (i + 1, u if (a, b) == key[1] else root)
    stats = Counter()
    for key, (bound, root) in sorted(roots.items()):
        check(root is not None)
        selected = [(a, b, u) for _, a, b, u in candidates[:bound] if fits(u | root)]
        masks = [u for a, b, u in selected]
        allbits = (1 << len(selected)) - 1
        # Bit i represents selected[i]. cover enforces all 32 (position,value)
        # events. entry indexes the rectangles containing each (a,b,z) label.
        cover, entry = [0]*32, [0]*64
        for i, (a, b, u) in enumerate(selected):
            for j, t in enumerate(a + b):
                cover[4*j + t] |= 1 << i
            for j in indices(u):
                entry[j] |= 1 << i

        # Build lookup tables for compatibility and containment cell by cell.
        # A candidate cell already has at most two labels. Classify it exactly.
        match, within = [], []
        for j in range(16):
            exact = []
            for mask in range(16):
                group = allbits
                for h in V:
                    present = entry[4*j + h]
                    group &= present if mask >> h & 1 else allbits ^ present
                exact.append(group)
            check(sum(exact) == allbits)
            match.append([sum(g for m, g in enumerate(exact) if (t | m) in allowed)
                          for t in range(16)])
            within.append([sum(g for m, g in enumerate(exact) if (t | m) == t)
                           for t in range(16)])

        def combine(t):
            return [[a & b for b in t[j+1] for a in t[j]] for j in range(0, 16, 2)]

        joins, contained = combine(match), combine(within)

        def select(t, u):
            s = allbits
            for j in range(8):
                s &= t[j][(u >> (8*j)) & 255]
                if not s:
                    break
            return s

        seen = set()

        def finish(u, r):
            # Entries of u are required. r overestimates the possible support.
            if (u, r) in seen:
                return
            seen.add((u, r))
            stats['finish'] += 1
            if any(not (r & t) for t in cover) or any(not (r & entry[i]) for i in indices(u)):
                return
            pairs = [selected[i][:2] for i in indices(r)]
            doubles = [i for i in range(16) if bin((u >> (4*i)) & 15).count('1') == 2]
            if dual_reject(pairs, doubles, 8):
                return
            for j in indices(((1 << 64) - 1) ^ u):
                if entry[j] & r:
                    finish(u, r & ~entry[j])  # label absent
                    v = u | (1 << j)
                    finish(v, r & select(joins, v))  # label present
                    return
            if dual_reject(pairs, doubles, 150):
                return
            stats['orientation'] += 1
            check(orientation_reject(pairs, u, doubles), 'unresolved decoder', hex(u))

        def visit(u):
            if u in seen:
                return
            seen.add(u)
            stats['visit'] += 1
            r = select(joins, u)
            if not r or any(not (r & t) for t in cover):
                return
            sub = select(contained, u)
            options = [r & t for t in cover if not (sub & t)]
            if options:
                # An uncovered event must have some compatible witness.
                for i in indices(min(options, key=lambda z: bin(z).count('1'))):
                    visit(u | masks[i])
            else:
                finish(u, r)

        visit(root)
    check(stats['orientation'] > 0)
    check((len(roots), stats['visit'], stats['finish'], stats['orientation'])
          == (20, 99895, 5181, 67), 'two-bit search count changed')
    print('  Exhausted (2,2,1): %d orbits, %d unions, %d refinement states, %d orientation tests'
          % (len(roots), stats['visit'], stats['finish'], stats['orientation']))


# At ell=3 test all five groups, allowing an arbitrary output bijection.
# The elementary abelian case is also covered by the sharper XOR test.
def group_tables():
    yield 'Z2 x Z2 x Z2', [[i ^ j for j in range(8)] for i in range(8)]
    yield 'Z8', [[(i+j) % 8 for j in range(8)] for i in range(8)]
    for name, sign, extra in [('Z4 x Z2', 1, 0), ('D8', -1, 0), ('Q8', -1, 2)]:
        # i encodes r^(i mod 4) s^(i div 4). s r s^-1 = r^sign, s^2 = r^extra.
        def mul(i, j):
            a = i + (sign if i & 4 else 1)*j + (extra if i & j & 4 else 0)
            return a % 4 + ((i ^ j) & 4)
        yield name, [[mul(i, j) for j in range(8)] for i in range(8)]


def check_group(name, mul):
    """Exclude a factor with <=4 symbols in the group product decoder."""
    g = range(8)
    check(all(sorted(row) == list(g) for row in mul))
    check(all(mul[0][i] == mul[i][0] == i for i in g))
    check(all(mul[mul[i][j]][k] == mul[i][mul[j][k]] for i, j, k in product(g, repeat=3)))
    inv = [row.index(0) for row in mul]
    check(all(mul[inv[i]][i] == 0 for i in g))
    commutes = all(mul[i][j] == mul[j][i] for i, j in product(g, repeat=2))
    autos = []
    for tail in permutations(g[1:]):
        t = (0,) + tail
        if all(mul[t[i]][t[j]] == t[mul[i][j]] for i, j in product(g, repeat=2)):
            autos.append(t)
    reps = []
    for tail in permutations(g[1:]):
        p = (0,) + tail
        if all(p <= tuple(t[i] for i in p) for t in autos):
            reps.append(p)
    check(len(reps) * len(autos) == 5040)
    sizes = {'Z2 x Z2 x Z2': 168, 'Z8': 4, 'Z4 x Z2': 8, 'D8': 8, 'Q8': 24}
    check(len(autos) == sizes[name], 'unexpected automorphism count', name)

    @lru_cache(None)
    def table(palette, middle):
        # Domains for column offsets given a group label z and row offset r.
        def entry(r, c, z):
            return mul[mul[r][z]][c] if middle else mul[mul[z][r]][c]

        return [[sum(1 << c for c in palette if entry(r, c, z) in palette)
                 for r in palette] for z in g]

    def feasible(p, palette, middle):
        domains = table(palette, middle)

        def rec(x, remaining):
            if x == 8:
                return True
            for j in range(len(palette)):
                updated = []
                for y, old in enumerate(remaining, 1):
                    new = domains[p[x & y]][j] & old
                    if not new:
                        break
                    updated.append(new)
                else:
                    if rec(x + 1, updated):
                        return True
            return False

        return rec(1, [255] * 7)

    for middle in ((True,) if commutes else (False, True)):
        for p in reps:
            choices = ({tuple(mul[mul[x][i]][inv[x]] for i in p) for x in g}
                       if middle else {p})
            for k in range(1, 5):
                for tail in combinations(g[1:], k-1):
                    s = (0,) + tail
                    shifts = {tuple(sorted(mul[a][inv[b]] for a in s)) for b in s}
                    if min(shifts) != s:
                        continue
                    check(any(not any(feasible(q, u, middle) for q in choices) for u in shifts),
                          'unresolved group', name, middle, p, s)
    print('  Excluded eight bits over %s (%d automorphisms, %d output representatives)'
          % (name, len(autos), len(reps)))


def finite_tests():
    dual_certificate()
    for n in (1, 2, 3):
        optimum, feasible = shannon_lp(n)
        # Down-sets of singletons and pairs give sharp projection bounds.
        check(projection_min(n, 1 << n, 1) == pow(3, n))
        check(projection_min(n, 1 << (n - 1), 2) == 2 * pow(3, n - 1))
        survivors = [b for b in feasible if projection_test(n, b)]
        k, calls = xor_csp(n)
        check((k, calls) == ((2, 2), (3, 7), (6, 2973))[n - 1])
        check(all((1 << min(b)) < k for b in bit_splits(3 * n - 1)))
        print('ell=%d, budget=%d, Shannon LP optimum=%s' % (n, 3*n-1, optimum))
        print('  LP-feasible splits:', feasible)
        if n == 2:
            check(survivors == [(2, 2, 1)])
            two_bit_search()
            survivors.clear()
        check(survivors == ([(3, 3, 2), (4, 2, 2)] if n == 3 else []))
        print('  Unresolved by general bounds:', survivors)
        print('  Relabelled-XOR min alphabet=%d (%d CSP checks), strict budget impossible'
              % (k, calls))
    for name, mul in group_tables():
        check_group(name, mul)


# Independent encoders. Integers have little-endian bit coordinates.
def correction(a, side):
    return int(a == 3) if side == 0 else 2 * int(a == 2)


def share(value, coin, side, n):
    # The one-bit fallback omits the correction and its masking coin.
    mask = (1 << n) - 1
    a, u = coin & mask, (coin >> n) & mask
    b = value ^ a
    h = ((coin >> (2*n)) << side) if n == 2 else 0
    shift = correction(a, side) if n == 2 else 0
    return a, (b, u, h), (b, u ^ a, h ^ shift)


def reply_1(a, c, n):
    return (a & c) ^ ((correction(a, 0) ^ correction(c, 1)) if n == 2 else 0)


def reply_helper(xs, ys, include_bd):
    b, u, h = xs
    d, v, k = ys
    return (u & d) ^ (v & b) ^ h ^ k ^ ((b & d) if include_bd else 0)


def reply(xs, ys, n):
    return (reply_1(xs[0], ys[0], n),
            reply_helper(xs[1], ys[1], True),
            reply_helper(xs[2], ys[2], False))


def block_test(n):
    q = 1 << n
    if n == 2:
        check([[reply_1(a, c, n) for c in range(q)] for a in range(q)] ==
              [[0, 0, 2, 0], [0, 1, 2, 1], [0, 0, 0, 2], [1, 0, 1, 2]])
    ncoins = 1 << (2*n + int(n == 2))
    cache = [[[share(x, r, s, n) for r in range(ncoins)] for x in range(q)]
             for s in (0, 1)]
    reference = None
    multiplicities = {}
    by_output = {}
    for x, y in product(range(q), repeat=2):
        views = [Counter() for _ in range(3)]
        outputs = Counter()
        for xs, ys in product(cache[0][x], cache[1][y]):
            for i in range(3):
                views[i][xs[i], ys[i]] += 1
            a, b, c = reply(xs, ys, n)
            check(0 <= a < (3 if n == 2 else 2) and 0 <= b < q and 0 <= c < q)
            check(a ^ b ^ c == x & y, n, x, y, xs, ys, a, b, c)
            outputs[a, b, c] += 1
        if reference is None:
            reference = views
        check(views == reference, 'server view depends on input', x, y)
        check(sum(outputs.values()) == ncoins * ncoins)
        # The whole transcript distribution depends only on the AND.
        check(outputs == by_output.setdefault(x & y, outputs))
        if n == 2:
            # Every trit can occur with each of the four second replies.
            check(len(outputs) == 12)
            for (a, b, c), count in outputs.items():
                check(count == (128 if a == 0 else 64))
        multiplicities[x, y] = outputs
    print('ell=%d block: %d executions, private views, correct replies, output-only transcript law'
          % (n, q * q * ncoins * ncoins))
    return multiplicities


def join(chunks, widths):
    result = shift = 0
    for value, width in zip(chunks, widths):
        check(0 <= value < 1 << width)
        result |= value << shift
        shift += width
    return result


def pack(digits, radices):
    result, place = 0, 1
    for d, base in zip(digits, radices):
        check(0 <= d < base)
        result += d * place
        place *= base
    return result


def decode(code, b, c, widths, radices):
    digits = []
    for base in radices:
        code, d = divmod(code, base)
        digits.append(d)
    check(code == 0)
    return join(digits, widths) ^ b ^ c


def packed_test(widths, blocks, expected_bits):
    # Exact pushforward: every block coin pair is counted in exactly one bin.
    # The product of these counts is the number of full random tapes in a bin.
    n = sum(widths)
    radices = tuple(3 if w == 2 else 2 for w in widths)
    domain = list(product(*(range(r) for r in radices)))
    codebook = {digits: pack(digits, radices) for digits in domain}
    check(set(codebook.values()) == set(range(len(domain))))
    if widths == (2, 2, 2):
        # Valid triples (code, 0, 0) already witness non-affinity of decoding.
        check([decode(i, 0, 0, widths, radices) for i in range(4)] == [0, 1, 2, 4])
    bits = (len(domain)-1).bit_length() + 2*n
    check(bits == expected_bits)
    # Independently verify the decoder on its full domain of valid codes.
    # Consequently all pairs of helper replies with the same XOR can be
    # grouped in one bin, even when their frequencies are very different.
    for digits, code in codebook.items():
        a = join(digits, widths)
        for b, c in product(range(1 << n), repeat=2):
            check(decode(code, b, c, widths, radices) == a ^ b ^ c)
    options = []
    for w in widths:
        bins_by_input = Counter()
        for (x, y), table in blocks[w].items():
            for (a, b, c), count in table.items():
                bins_by_input[x, y, a, b ^ c] += count
        options.append([(*key, count) for key, count in bins_by_input.items()])
    total = Counter()
    bins = 0
    for rows in product(*options):
        xs, ys, digits, sums, weights = zip(*rows)
        x, y = join(xs, widths), join(ys, widths)
        result = decode(codebook[digits], join(sums, widths), 0, widths, radices)
        check(result == x & y, 'packing', x, y, rows)
        weight = 1
        for factor in weights:
            weight *= factor
        total[x, y] += weight
        bins += 1
    expected = 1 << sum(2 * (2*w + int(w == 2)) for w in widths)
    check(len(total) == 1 << (2*n))
    check(all(total[x, y] == expected for x, y in product(range(1 << n), repeat=2)))
    if widths == (2, 2, 2):
        check((len(domain), bins, expected) == (27, 110592, 1 << 30))
    print('ell=%d, download=%d, %d input pairs x %d coin pairs, %d exact bins'
          % (n, bits, len(total), expected, bins))


def main():
    finite_tests()
    blocks = {n: block_test(n) for n in (1, 2)}
    for widths, bits in [((1,), 3), ((2,), 6), ((2, 1), 9), ((2, 2, 2), 17)]:
        packed_test(widths, blocks, bits)
    check(16 < 3 * 3 * 3 <= 32 and Fraction(6, 17) - Fraction(1, 3) == Fraction(1, 51))
    print('PASS: fixed-length zero-error rate 6/17 > 1/3')


if __name__ == '__main__':
    main()
