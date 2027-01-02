#!/usr/bin/env python3
"""Exact checks for homomorphic secret sharing of bitwise AND.

The finite lower bounds use necessary conditions on reply tables. The
constructions are checked separately by counting views and reply tuples.
All arithmetic uses integers or exact fractions from the standard library.
"""

import os
import re
import stat
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, prod
from operator import or_
from pathlib import Path


# The release binds the reviewed text, not a TeX expansion of it. The program
# digest covers this file with just its own 64 hex digits replaced by zeros.
PROGRAM_SHA256 = "e662d7e75a74c781cb4853ecb6df58e830db25b5f54db3277a129eccf73135fc"
TEX_SHA256 = "94c30eee7f894b35c37fb84a663c6cf81721ff57ff0a850640c62d2eb86333c9"
PREAMBLE_SHA256 = "2ce3e340310b4f068964f94bf132e7ee95e22780789ebf2e08d15bfc43f7372f"
SOURCE_CHECK_PREFIX = "Source integrity check failed"


class SourceError(ValueError):
    """An explicit rejection, also used by the negative controls."""


def require_source(ok, reason):
    if not ok:
        raise SourceError(reason)


def read_regular(path):
    """Open one ordinary file, without following a final symlink."""
    before = path.lstat()
    require_source(stat.S_ISREG(before.st_mode) and before.st_mode & 0o444,
                   "expected a readable regular file: " + path.name)

    def opener(name, flags):
        return os.open(name, flags | getattr(os, "O_NOFOLLOW", 0)
                       | getattr(os, "O_NONBLOCK", 0))

    with open(path, "rb", opener=opener) as stream:
        current = os.fstat(stream.fileno())
        require_source(stat.S_ISREG(current.st_mode) and os.path.samestat(before, current),
                       "file changed during open: " + path.name)
        return stream.read()


def pin(raw, digest, name):
    require_source(sha256(raw).hexdigest() == digest, name + " SHA-256 mismatch")


def check_program(raw):
    fields = list(re.finditer(rb'^PROGRAM_SHA256 = "([0-9a-f]{64})"$', raw, re.M))
    require_source(len(fields) == 1, "expected one PROGRAM_SHA256 field")
    start, end = fields[0].span(1)
    require_source(raw[start:end] == PROGRAM_SHA256.encode("ascii"), "PROGRAM_SHA256 field")
    pin(raw[:start] + b"0" * 64 + raw[end:], PROGRAM_SHA256, "PROGRAM_SHA256")


# Only literal commands of this manuscript are admitted after the preamble.
# This scanner is deliberately not a general TeX parser or a sandbox.
WORDS = frozenset(b"""
AND Aut Cb Cone Ctwo Dl E F Field Pr Theta V alpha appendix approx backslash
begin beta bibitem big bigcup bigl bigoplus bigr binom bits bmod bottomrule
boxed cap cdot ceil chi cite cup displaystyle downarrow ell emph end eqref frac
ge href in ind infty item kappa kern label lambda langle lceil ldots le lfloor
lim log lor maketitle mapsto mathbin mathcal mathrm mathsf max mid midrule min
ne newblock nopagebreak notin ones oplus paragraph pi pmod prod qquad quad
rangle rceil ref rfloor section setminus sigma small sqrt subsection subseteq
substack sum supseteq texorpdfstring text texttt tfrac times to toprule
triangle varnothing wt
""".split())
SYMBOLS = frozenset(bytes((c,)) for c in b" #(),[\\]_{}")
STATEMENTS = frozenset(b"theorem proposition lemma corollary".split())
ENVIRONMENTS = STATEMENTS | frozenset(b"""
document abstract samepage center tabular equation aligned align* proof array
enumerate thebibliography
""".split())
CONTROL = re.compile(rb"\\([A-Za-z]+|[^A-Za-z\n])")
ENV_NAME = re.compile(rb"\{([A-Za-z]+\*?)\}")
LABEL_NAME = re.compile(rb"\{[a-z]+:[a-z]+\}")


def check_bytes(raw):
    require_source(raw and not re.search(rb"[^\x20-\x7e\n]", raw), "empty or non-ASCII source")
    require_source(b"^^" not in raw and br"\catcode" not in raw, "forbidden raw TeX syntax")
    # No comments are needed. Never discard text after a percent sign.
    require_source(b"%" not in raw, "unexpected percent sign")


def scan_body(body):
    """Read maximal control words, single control symbols and nested blocks."""
    stack, blocks, labels = [], [], []

    def close(kind, end):
        require_source(stack and stack[-1][0] == kind, "mismatched delimiter or environment")
        _, start = stack.pop()
        if kind not in (b"{", b"("):
            blocks.append((start, kind, body[start:end]))

    pos = 0
    while pos < len(body):
        start = pos
        c = body[pos:pos + 1]
        pos += 1
        if c == b"{":
            stack.append((c, start))
        elif c == b"}":
            close(b"{", pos)
        elif c == b"\\":
            token = CONTROL.match(body, start)
            require_source(token, "dangling escape")
            cmd, pos = token[1], token.end()
            require_source(cmd in WORDS or cmd in SYMBOLS, "unreviewed control sequence")
            if cmd in (b"begin", b"end"):
                env = ENV_NAME.match(body, pos)
                require_source(env and env[1] in ENVIRONMENTS, "unreviewed environment")
                kind, pos = env[1], env.end()
                if cmd == b"begin":
                    stack.append((kind, start))
                else:
                    close(kind, pos)
            elif cmd == b"label":
                name = LABEL_NAME.match(body, pos)
                require_source(name, "nonliteral label")
                pos = name.end()
                labels.append(body[start:pos])
            elif cmd in (b"(", b"["):
                stack.append((cmd, start))
            elif cmd in (b")", b"]"):
                close(b"(" if cmd == b")" else b"[", pos)
        elif c in (b"#", b"$"):
            raise SourceError("unexpected parameter or math shift")
    require_source(not stack, "unclosed delimiter or environment")
    return sorted(blocks), labels


def pin_list(parts, count, digest, name):
    # Length prefixes bind all byte boundaries, even for nested displays.
    require_source(len(parts) == count, name + " count")
    framed = b"".join(len(p).to_bytes(8, "big") + p for p in parts)
    pin(framed, digest, name)


def check_manuscript(raw):
    check_bytes(raw)
    begin = br"\begin{document}"
    i = raw.find(begin)
    require_source(i > 0 and raw.count(begin) == 1, "missing or repeated document")
    pin(raw[:i], PREAMBLE_SHA256, "preamble")
    body = raw[i:]
    blocks, labels = scan_body(body)

    def select(kinds):
        return [part for _, kind, part in blocks if kind in kinds]

    require_source(select({b"document"}) == [body[:-1]] and body.endswith(b"\n"),
                   "document boundary")
    # These first three fingerprints were computed from the original locked
    # units in source order. Equations 1, 2, 9 and 14 also occur in statements.
    pin_list(select(STATEMENTS), 12,
             "bf271aabb0c0d43ca97c74a736623c5d7f6e04193ad11cab236870f46e6523c1",
             "statements")
    pin_list(select({b"equation"}), 19,
             "be441212fb31b9956a184d9ccb8e9fdf4de5701824d5a7f5a08ae10097709884",
             "numbered equations")
    pin_list(labels, 48,
             "e8c37e59ff70474107440c44a4d6a3c0ee587bfad9569dc4027ed52cefb1b759",
             "ordered labels")
    pin_list(select({b"proof"}), 12,
             "69e56aa162076fce1baa478b775029b9f4820e5fcc0936f986ba6a23b0d79349",
             "proofs")
    pin_list(select({b"[", b"align*"}), 53,
             "53118a43c0ccf67c9f1de0353e52f7ebf8de4c7be4e1394f8bf7218c26960b8d",
             "unnumbered displays")
    pin_list(select({b"tabular"}), 5,
             "b8dd65e0fe32363e614564e3b15edaa03bab3ef76938bac7314c8c846a3b8a87",
             "tables")

    # Bind the model and the attribution passages independently of the full file.
    def passage(first, after):
        start = body.find(first)
        end = body.find(after, start)
        require_source(0 <= start < end, "missing passage boundary")
        return body[start:end]

    pin(passage(b"Fix integers ", b"\n" + br"\subsection{Main results}"),
        "c5dc826e2d1346118e96c746d54e5de73d039c1bd009ad87465a40cb12a22947", "model")
    pin(passage(b"In the rest of the main text", b"\n" + br"\begin{theorem}[Small downloads]"),
        "6e05d737ffd454b381fc30a87a45ec86d0e9d12fbb9b08278b9df9a9163e42be", "group scope")
    pin(passage(br"\subsection{Relation to earlier work}", br"\section{Why independent clients cost more}"),
        "50b72a0cde95919bccf408635a6fad8567d3a048775bcbce7de39f5426308150", "prior work")
    refs = select({b"thebibliography"})
    require_source(len(refs) == 1, "expected one bibliography")
    pin(refs[0], "cbdc22ac44a29b7684743ba15aa43097288458e62ae8e5729b1c051e1aa888bb",
        "references")
    require_source(body.count(br"]{BGILT}") == 4
                   and body.count(br"\cite[Lemma~3]{FIKW}") == 2
                   and body.count(br"\cite[Section~2.2]{FIKW}") == 4,
                   "sampling, cut or sharing attribution")
    require_source(body.count(b"the decoded outputs") == 2 and b"replies may vary" in body,
                   "decoded outputs and replies")
    scopes = select({b"samepage"})
    require_source(len(scopes) == 2 and all(
        b"two clients" in block and b"independent private" in block
        and br"\nopagebreak[4]" + b"\n" + marker in block
        for block, marker in zip(scopes, (br"\begin{theorem}", br"\begin{proposition}"))),
        "independent-client scope")
    pin(raw, TEX_SHA256, "main.tex")


def source_self_tests():
    def reject(test, data):
        try:
            test(data)
        except SourceError:
            return
        raise SourceError("negative control accepted")

    def syntax(data):
        check_bytes(data)
        scan_body(data)

    good = b"catcode \\(x\\) \\#\n"
    syntax(good)
    syntax(br"\[\begin{aligned}x&=\frac{1}{2}\end{aligned}\]")
    for bad in (
        br"\catcode65=11", br"\catcode 92 = 12", br"\catcode`\@=11",
        br"\global\catcode37=12", br"^^5ccatcode", br"\c^^61tcode", br"\catcodeX",
        br"\let\foo\catcode", br"\let\foo\relax", br"\csname catcode\endcsname",
        br"\makeatletter", br"\ExplSyntaxOn", br"\input{file}", br"\def\x{a}",
        br"\scantokens{}", br"\endlinechar=0", br"%\catcode65=11", br"%^^5c",
        br"\begin{filecontents}", br"\begin{proof}\end{lemma}", br"\(a\]",
        b"{", b"}", b"\x00", b"\x80", b"\r\n", b"\t", b"\\", b"",
    ):
        reject(syntax, bad)
    fixture = "14c54e4ec1685430e2b0ae1b9e0e127d563454a6aa34105bb6b81d17e5d702b9"

    def fingerprint(data):
        pin(data, fixture, "test fixture")

    fingerprint(good)
    syntax(b" " + good)
    reject(fingerprint, b" " + good)


def preflight():
    try:
        here = Path(__file__).absolute()
        check_program(read_regular(here))
        source_self_tests()
        check_manuscript(read_regular(here.with_name("main.tex")))
    except (OSError, SourceError) as exc:
        raise SystemExit(SOURCE_CHECK_PREFIX + ": " + str(exc)) from None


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
def vector_correction(a, side):
    return int(a == 3) if side == 0 else 2 * int(a == 2)


def vector_share(value, coin, side, n):
    # The one-bit fallback omits the correction and its masking coin.
    mask = (1 << n) - 1
    a, u = coin & mask, (coin >> n) & mask
    b = value ^ a
    h = ((coin >> (2*n)) << side) if n == 2 else 0
    shift = vector_correction(a, side) if n == 2 else 0
    return a, (b, u, h), (b, u ^ a, h ^ shift)


def reply_1(a, c, n):
    return (a & c) ^ ((vector_correction(a, 0) ^ vector_correction(c, 1)) if n == 2 else 0)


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
    cache = [[[vector_share(x, r, s, n) for r in range(ncoins)] for x in range(q)]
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


def trit_width(m):
    return (3**m - 1).bit_length()


def pack_digits(digits, high_bit=None):
    """First digit least significant. Append any leftover at a binary boundary."""
    check(all(d in (0, 1, 2) for d in digits))
    code = sum(d * 3**i for i, d in enumerate(digits))
    if high_bit is not None:
        check(high_bit in (0, 1))
        code |= high_bit << trit_width(len(digits))
    return code


def unpack_digits(code, m, odd=False):
    width = trit_width(m)
    check(0 <= code < 1 << (width + int(odd)))
    high = code >> width
    low = code & ((1 << width) - 1)
    digits = []
    for _ in range(m):
        low, d = divmod(low, 3)
        digits.append(d)
    check(low == 0, "unused trit string")
    return tuple(digits) + ((high,) if odd else ())


def decode(code, b, c, widths):
    m, odd = divmod(sum(widths), 2)
    digits = unpack_digits(code, m, odd)
    return join(digits, widths) ^ b ^ c


def packed_test(widths, blocks, expected_bits):
    # Exact pushforward: every block coin pair is counted in exactly one bin.
    # The product of these counts is the number of full random tapes in a bin.
    n = sum(widths)
    radices = tuple(3 if w == 2 else 2 for w in widths)
    domain = list(product(*(range(r) for r in radices)))
    m, odd = divmod(n, 2)
    check(widths == (2,) * m + (1,) * odd)
    codebook = {d: pack_digits(d[:m], d[-1] if odd else None) for d in domain}
    check(set(codebook.values()) == {p + (a << trit_width(m))
                                     for a in range(1 + odd) for p in range(3**m)})
    check(len(set(codebook.values())) == len(domain))
    if widths == (2, 1):
        check(codebook[0, 1] == 4 and 3 not in codebook.values())
    if widths == (2, 2, 2):
        # Valid triples (code, 0, 0) already witness non-affinity of decoding.
        check([decode(i, 0, 0, widths) for i in range(4)] == [0, 1, 2, 4])
    bits = trit_width(m) + odd + 2*n
    check(bits == expected_bits)
    # Independently verify the decoder on its full domain of valid codes.
    # Consequently all pairs of helper replies with the same XOR can be
    # grouped in one bin, even when their frequencies are very different.
    for digits, code in codebook.items():
        a = join(digits, widths)
        for b, c in product(range(1 << n), repeat=2):
            check(decode(code, b, c, widths) == a ^ b ^ c)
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
        result = decode(codebook[digits], join(sums, widths), 0, widths)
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


def vector_tests():
    blocks = {n: block_test(n) for n in (1, 2)}
    for widths, bits in [((1,), 3), ((2,), 6), ((2, 1), 9), ((2, 2, 2), 17)]:
        packed_test(widths, blocks, bits)
    check(16 < 3 * 3 * 3 <= 32 and Fraction(6, 17) - Fraction(1, 3) == Fraction(1, 51))


# The two input bits of a gate are the low and high bits of w. A truth
# table is a four-bit integer indexed by w, so AND is table 1000 (binary).
AND = 8
PAIRS = range(4)


def gate(f, w):
    return (f >> w) & 1


def pair_share(q, lane, w, h, pad):
    """One independent gate encoder. Each view consists of b and three residues."""
    b = w ^ h
    normal = (b,) + pad
    shifted = (b,) + tuple((pad[j - 1] + int(h == j)) % q for j in (1, 2, 3))
    if lane == 0:
        return normal, shifted, normal
    return normal, normal, shifted


def evaluate(q, lane, server, f, view):
    """Only the local view and public parameters are arguments."""
    b = view[0]
    base = gate(f, b)
    v = base if server == lane + 1 else 0
    for j in (1, 2, 3):
        v += (gate(f, b ^ j) - base) * view[j]
    return v % q


def unpack(q, answers):
    a, b, c = answers
    return (b - a) % q, (c - a) % q


def gate_rows(q, lane, w):
    """Enumerate every tape, including all 16 public choices of the gate."""
    rows = []
    counts = [Counter() for _ in range(16)]
    for h in PAIRS:
        for pad in product(range(q), repeat=3):
            views = pair_share(q, lane, w, h, pad)
            for f in range(16):
                reply = tuple(evaluate(q, lane, i, f, views[i]) for i in range(3))
                expected = [0, 0]
                expected[lane] = gate(f, w)
                check(unpack(q, reply) == tuple(expected), q, f, lane, w, h, pad)
                counts[f][reply] += 1
                if f == AND:
                    rows.append((views, reply))
    size = 4 * q**3
    for f, hist in enumerate(counts):
        heads = (0,) if f in (0, 15) else range(q)
        exact = Counter()
        for a in heads:
            t = [a] * 3
            t[lane + 1] = (a + gate(f, w)) % q
            exact[tuple(t)] = size // len(heads)
        check(hist == exact, q, lane, w, f)
    check(len(rows) == size)
    return rows


def layer(q):
    """Literal double tape loop, no sampling, for two ANDs in Z/q."""
    rows = [[gate_rows(q, lane, w) for w in PAIRS] for lane in range(2)]
    size = (4 * q**3)**2
    ref = None
    answer_tables = {}
    for x, y in product(PAIRS, repeat=2):
        w0, w1 = (x & 1) + 2 * (y & 1), (x >> 1) + 2 * (y >> 1)
        expected = (x & y & 1, (x & y) >> 1)
        local = [Counter() for _ in range(3)]
        replies = Counter()
        for (view0, r0), (view1, r1) in product(rows[0][w0], rows[1][w1]):
            triple = ((r0[0] + r1[0]) % q, (r0[1] + r1[1]) % q, (r0[2] + r1[2]) % q)
            check(unpack(q, triple) == expected, q, x, y, triple)
            replies[triple] += 1
            for i in range(3):
                local[i][(view0[i], view1[i], triple[i])] += 1
        if ref is None:
            ref = local
        check(local == ref, "full local view histogram", q, x, y)
        for hist in local:
            check(len(hist) == size and set(hist.values()) == {1})
        exact = Counter({(a, (a + expected[0]) % q, (a + expected[1]) % q): size // q
                         for a in range(q)})
        check(replies == exact, q, x, y, replies)
        answer_tables[x, y] = replies
    print("Z/%d two ANDs: 16 inputs x %d tapes = %d, all views and replies exact" %
          (q, size, 16 * size))
    return answer_tables, ref


def combine(low, high):
    """All 2^34 executions, by products of exact reply multiplicities."""
    lo, vlo = low
    hi, vhi = high
    tapes = 1 << 26
    # The ordered pair of the two local views determines the merged reply.
    # Each factor was checked entry by entry against a common histogram.
    for i in range(3):
        check(len(vlo[i]) * len(vhi[i]) == tapes)
        check(set(vlo[i].values()) == set(vhi[i].values()) == {1})
    total = bins = 0
    support = set()
    for x, y in product(range(16), repeat=2):
        hist = Counter()
        for (l, nl), (h, nh) in product(lo[x & 3, y & 3].items(),
                                      hi[x >> 2, y >> 2].items()):
            reply = tuple((l[i] + 2 * h[i]) % 4 for i in range(3))
            z0, z1 = unpack(4, reply)
            z = (z0 & 1) | ((z1 & 1) << 1) | ((z0 >> 1) << 2) | ((z1 >> 1) << 3)
            check(z == (x & y), "carry", x, y, l, h)
            hist[reply] += nl * nh
            bins += 1
        z = x & y
        u, v = (z & 1) + 2 * ((z >> 2) & 1), ((z >> 1) & 1) + 2 * (z >> 3)
        expected = Counter({(a, (a + u) % 4, (a + v) % 4): tapes // 4 for a in range(4)})
        check(hist == expected, "joint transcript", x, y)
        check(sum(hist.values()) == tapes)
        total += sum(hist.values())
        support.update(hist)
    check(len(support) == 64 and total == 1 << 34 and bins == 2048)
    # The XOR around an affine binary rectangle must vanish.
    corner = [unpack(4, (a, b, 0))[0] for a, b in product((0, 1), repeat=2)]
    check(corner[0] ^ corner[1] ^ corner[2] ^ corner[3] != 0)
    print("Four ANDs: %d bins, %d executions, all 64 replies, nonlinear decoding" %
          (bins, total))


def feasible(table, n, palette):
    """Solve F(i) XOR G(j) XOR table[i][j] in palette, F(0)=G(0)=0."""
    allowed = tuple(indices(palette))
    translates = [sum(1 << (a ^ t) for a in allowed) for t in range(n)]
    # In both tables, the last row takes every value. Its differences
    # from the zero row must belong to the sumset of the palette.
    check(set(table[-1]) == set(range(n)))
    if any(not (palette & s) for s in translates):
        return False
    rows = sorted(table[1:], key=lambda r: -len(set(r)))

    def visit(i, domains):
        if i == len(rows):
            return True
        row = rows[i]
        for f in allowed:
            updated = []
            for j, d in enumerate(domains, 1):
                new = d & translates[row[j] ^ f]
                if not new:
                    break
                updated.append(new)
            else:
                if visit(i + 1, updated):
                    return True
        return False

    return visit(0, [palette] * (len(table[0]) - 1))


def palette_search(k, limit):
    n = 1 << k
    table = [[i & j for j in range(n)] for i in range(n)]
    perms = [tuple(sum(((x >> i) & 1) << p[i] for i in range(k)) for x in range(n))
             for p in permutations(range(k))]
    seen = set()
    cases = 0
    for tail in combinations(range(1, n), limit - 1):
        vals = (0,) + tail
        mask = sum(1 << t for t in vals)
        if mask in seen:
            continue
        seen.update(sum(1 << p[t] for t in vals) for p in perms)
        cases += 1
        check(not feasible(table, n, mask), k, vals)
    check(len(seen) == comb(n - 1, limit - 1))
    print("k=%d: no palette of size <= %d (%d palettes, %d orbits)" %
          (k, limit, len(seen), cases))


def cnf_two():
    # Group the two bits of a piece at a coordinate. Swapping the two
    # bits of the column piece turns the alternating form into a dot product.
    def cross(i, j):
        w = i & j
        return ((w ^ (w >> 1)) & 1) | (((w >> 1) ^ (w >> 2)) & 2)
    table = [[cross(i, j) for j in range(16)] for i in range(16)]
    for lost in (1, 2, 3):
        check(not feasible(table, 4, 15 ^ (1 << lost)), "CNF", lost)
    check(feasible(table, 4, 15))
    print("Two-coordinate replicated additive sharing: no three-symbol XOR factor")


def pop(x):
    return bin(x).count("1")


def rank_bound(k, budget):
    """Maximize the rank sum over small downsets containing all singletons."""
    fixed = {0} | {1 << i for i in range(k)}
    rest = sorted(set(range(1 << k)) - fixed, key=pop)
    # At k <= 6 and the budgets below no four-set can fit.
    rest = [x for x in rest if (1 << pop(x)) + k - pop(x) <= budget]

    def visit(start, weight):
        if len(fixed) == budget:
            return weight
        best = weight
        for i in range(start, len(rest)):
            x = rest[i]
            if all((x ^ (1 << j)) in fixed for j in indices(x)):
                fixed.add(x)
                best = max(best, visit(i + 1, weight + (1 << pop(x))))
                fixed.remove(x)
        return best

    cap = visit(0, 1 + 2 * k)
    check(cap < 1 << k, k, budget, cap)
    print("k=%d: size <= %d gives rank sum <= %d < %d" % (k, budget, cap, 1 << k))


def product_palette(k):
    mask = sum(1 << i for i in range(0, k - 1, 2))
    values = set()
    for a, c in product(range(1 << k), repeat=2):
        f = a & (a >> 1) & mask
        g = (c & ~(c << 1)) & (mask << 1)
        values.add((a & c) ^ f ^ g)
    check(len(values) == 3**(k // 2) * 2**(k % 2))
    return len(values)


# The four scalar clients are ordered x0, y0, x1, y1. Each has its own
# four-bit tape. Server functions below have only their own shares.
def scalar_share(bit, tape):
    p, q, m, u = ((tape >> i) & 1 for i in range(4))
    r = bit ^ p ^ q
    return (p, q), (p, r, m, u), (q, r, m ^ (p & q), u)


def quadratic(v):
    a, b, c, d = v
    return (a & b) | ((c & d) << 1)


def scalar_correction(v):
    a, b, c, d = v
    return (a ^ b ^ c ^ ((a ^ b) & c)) | (((a ^ b) & d) << 1)


def polar(v, w):
    return quadratic(tuple(a ^ b for a, b in zip(v, w))) ^ quadratic(v) ^ quadratic(w)


def eval_a(view):
    p, q = zip(*view)
    s, t = p[0] ^ p[1] ^ q[2], q[0] ^ q[1] ^ p[2]
    low = s | t
    high = (p[3] & s) ^ (q[3] & t)
    return low | (high << 1)


def eval_helper(view, include_r):
    v, r, m, u = zip(*view)
    pad = (u[0] ^ u[1]) | ((u[2] ^ u[3]) << 1)
    mask = m[0] ^ m[1] ^ m[2]
    return (polar(v, r) ^ quadratic(v) ^ scalar_correction(v) ^ mask ^ pad
            ^ (quadratic(r) if include_r else 0))


def scalar_block():
    # Precompute one deterministic reply per possible local view. The
    # tape enumeration below still counts every four-client execution.
    alph = (tuple(product((0, 1), repeat=2)), tuple(product((0, 1), repeat=4)))
    funcs = (eval_a, lambda v: eval_helper(v, True), lambda v: eval_helper(v, False))
    lookup = []
    for i, f in enumerate(funcs):
        choices = alph[int(i != 0)]
        lookup.append({view: f(view) for view in product(choices, repeat=4)})
    parts = [[scalar_share(bit, tape) for tape in range(16)] for bit in (0, 1)]
    ref = None
    by_z = {}
    dist = Counter()
    for bits in product((0, 1), repeat=4):
        z = quadratic(bits)
        hist = [Counter() for _ in range(3)]
        out = Counter()
        for shares in product(*(parts[bit] for bit in bits)):
            va, vb, vc = zip(*shares)
            a, b, c = lookup[0][va], lookup[1][vb], lookup[2][vc]
            check(a in (0, 1, 3) and (a ^ b ^ c) == z, bits, va, vb, vc)
            # The lookup is a deterministic function of the entire view,
            # so comparing these keys also compares (view, reply) counts.
            hist[0][va] += 1
            hist[1][vb] += 1
            hist[2][vc] += 1
            out[a, b, c] += 1
            dist[a] += 1
        if ref is None:
            ref = hist
        check(hist == ref, "scalar view histogram", bits)
        for i, h in enumerate(hist):
            check(len(h) == (256 if i == 0 else 65536))
            check(set(h.values()) == ({256} if i == 0 else {1}))
        check(out == by_z.setdefault(z, out), "output privacy", bits)
        check(sum(out.values()) == 65536 and len(out) == 12)
    check(len(by_z) == 4 and set(dist) == {0, 1, 3})
    check(dist == {0: 262144, 1: 393216, 3: 393216})
    print("Scalar: 16 inputs x 65536 tapes, exact views and transcripts, counts", dict(dist))
    return by_z


def last_gate():
    def h(v):
        return v[0] & v[1]

    def cross(v, w):
        return (v[0] & w[1]) ^ (v[1] & w[0])
    ref = None
    by_z = {}
    for x, y in product(range(2), repeat=2):
        views = [Counter() for _ in range(3)]
        replies = Counter()
        for tx, ty in product(range(16), repeat=2):
            local = tuple(zip(scalar_share(x, tx), scalar_share(y, ty)))
            p, q = zip(*local[0])
            v, r, _, u = zip(*local[1])
            w, r3, _, u3 = zip(*local[2])
            a = cross(p, q)
            b = cross(v, r) ^ h(v) ^ h(r) ^ u[0]
            c = cross(w, r3) ^ h(w) ^ u3[0]
            check(a ^ b ^ c == x & y)
            for i in range(3):
                views[i][local[i]] += 1
            replies[a, b, c] += 1
        if ref is None:
            ref = views
        check(views == ref and replies == by_z.setdefault(x & y, replies))
    print("Scalar leftover: 4 inputs x 256 tapes, all views and transcripts exact")
    return by_z


def odd_packing(blocks, tail):
    """Check a pair followed by one gate, including every reply multiplicity."""
    for x, y in product(range(8), repeat=2):
        z = x & y
        mass = 0
        for ((a, b, c), n), ((d, e, f), k) in product(
                blocks[z & 3].items(), tail[z >> 2].items()):
            code = pack_digits(((0, 1, 3).index(a),), d)
            digit, bit = unpack_digits(code, 1, True)
            word = (0, 1, 3)[digit] | (bit << 2)
            check(word ^ (b | (e << 2)) ^ (c | (f << 2)) == z)
            mass += n * k
        check(mass == 1 << 24)


def ternary_pack(tables):
    symbols = (0, 1, 3)
    used = set()
    counts = Counter()
    for trits in product(range(3), repeat=3):
        code = sum(t * 3**i for i, t in enumerate(trits))
        check(code == pack_digits(trits) and 0 <= code < 32 and code not in used)
        used.add(code)
        recovered = 0
        for j in range(3):
            code, digit = divmod(code, 3)
            recovered |= symbols[digit] << (2*j)
        check(code == 0)
        for b, c in product(range(64), repeat=2):
            decoded = recovered ^ b ^ c
            output, mult = 0, 1
            for j, digit in enumerate(trits):
                triple = (symbols[digit], (b >> (2*j)) & 3, (c >> (2*j)) & 3)
                z = triple[0] ^ triple[1] ^ triple[2]
                output |= z << (2*j)
                mult *= tables[z][triple]
            check(output == decoded and mult > 0)
            counts[output] += mult
    check(used == set(range(27)) and 6 * 3 > 5 + 6 + 6)
    check(len(counts) == 64 and set(counts.values()) == {1 << 48})
    # Each of the 4096 inputs has one of the checked output laws.
    check(sum(counts[x & y] for x, y in product(range(64), repeat=2)) == 1 << 60)
    print("Scalar packing: 27 x 64 x 64 replies, 2^60 executions, lengths 5+6+6")


def assignment_check():
    # Index 2*t is special. Helpers are 0,...,2*t-1.
    for t in range(1, 6):
        helpers = set(range(2*t))
        pieces = [frozenset(i) for i in combinations(range(2*t+1), t)]
        left = {i for i in pieces if i <= helpers and 0 in i}
        right = {i for i in pieces if i <= helpers and 0 not in i}
        check(left and right and {frozenset(helpers-i) for i in left} == right)
        for i, j in product(pieces, repeat=2):
            crossing = (i in left and j in right) or (i in right and j in left)
            if crossing:
                check(2*t not in (i | j))
            else:
                check(helpers - (i | j), t, i, j)
        for i in left | right:
            check(helpers - i)
    print("Threshold assignment: every ordered index pair for t=1,...,5")


def cycle_feasibility(periods):
    # Left vertices p and right vertices q. Each edge excludes
    # the four assignments F(p) XOR G(q) = H(q-p).
    vertices = list(product(*(range(m) for m in periods)))
    number = len(vertices)
    index = dict(zip(vertices, range(number)))
    graph = [[] for _ in range(2 * number)]
    for p in vertices:
        i = index[p]
        for d in product((0, 1), repeat=4):
            q = tuple((x + y) % m for x, y, m in zip(p, d, periods))
            j = number + index[q]
            graph[i].append((j, quadratic(d)))
            graph[j].append((i, quadratic(d)))

    sizes = [pop(d) for d in range(16)]

    def visit(dom, i, bit):
        dom = dom[:]
        dom[i] = bit
        stack = [i]
        while stack:
            i = stack.pop()
            v = dom[i].bit_length() - 1
            for j, w in graph[i]:
                ban = 1 << (v ^ w)
                if dom[j] & ban:
                    dom[j] ^= ban
                    if not dom[j]:
                        return False
                    if sizes[dom[j]] == 1:
                        stack.append(j)
        pos, best = None, -1
        for i, a in enumerate(dom):
            if sizes[a] > 1:
                score = (100 * (4 - sizes[a]) +
                         sum(4 - sizes[dom[j]] for j, _ in graph[i] if sizes[dom[j]] > 1))
                if score > best:
                    best, pos = score, i
        if pos is None:
            return True
        return any(visit(dom, pos, 1 << v) for v in indices(dom[pos]))

    return visit([15] * len(graph), 0, 1)


def cycles():
    cases = [(2, 2, 2, 2), (4, 2, 2, 2), (4, 4, 2, 2), (4, 2, 4, 2),
             (4, 4, 4, 2), (4, 4, 4, 4)]
    results = [cycle_feasibility(periods) for periods in cases]
    check(results == [False, False, False, False, True, True], results)
    print("Cycle periods (2 or 4):", list(zip(cases, results)))


def two_ternaries(cyclic, labels):
    """Orbit test for two compressed factors and any group of order four."""
    def add(a, b):
        return (a + b) % 4 if cyclic else a ^ b

    def minus(a, b):
        return (a - b) % 4 if cyclic else a ^ b

    # Key 0 is the identity and the normalized output label of 00.
    shift = [tuple(labels[x & y] for y in PAIRS) for x in PAIRS]

    def move(h, x):
        return tuple(minus(a, b) for a, b in zip(h, shift[x]))

    def allowed(h):
        return {v for v in PAIRS if all(add(a, v) != 0 for a in h)}

    unseen = {(0,) + t for t in product(PAIRS, repeat=3)}
    valid = []
    while unseen:
        start = min(unseen)
        orbit, pending = {start}, [start]
        while pending:
            h = pending.pop()
            for x in PAIRS:
                g = move(h, x)
                if g not in orbit:
                    orbit.add(g)
                    pending.append(g)
        unseen -= orbit
        dom = {h: allowed(h) for h in orbit}
        if not all(dom.values()):
            continue
        lower = sum(len(dom[h]) == 1 for h in orbit)
        upper = [sum(bool(dom[h] & dom[move(h, x)]) for h in orbit) for x in PAIRS]
        check(upper[3] <= lower)
        valid.append((len(orbit), lower, upper[3]))
        if upper[3] < lower:
            continue
        # Equality at x=0,3 is forced. Use x=1,2 only if their upper
        # bounds also match lower on *all* surviving orbits (cyclic case).
        use = tuple(PAIRS) if cyclic else (0, 3)
        check(all(upper[x] == lower for x in use if x))
        edges = []
        for x in use:
            for h in orbit:
                g = move(h, x)
                equal = (len(dom[h]) == 1) if x == 0 else bool(dom[h] & dom[g])
                edges.append((h, g, equal))
        left = {h: set(d) for h, d in dom.items()}
        right = {h: set(d) for h, d in dom.items()}
        while True:
            changed = False
            for h, g, equal in edges:
                l, r = left[h], right[g]
                good_l = {a for a in l if any((a == b) == equal for b in r)}
                good_r = {b for b in r if any((a == b) == equal for a in l)}
                if good_l != l or good_r != r:
                    left[h], right[g] = good_l, good_r
                    changed = True
            if not changed:
                break
        check(not all(left.values()) or not all(right.values()), cyclic, labels, start)
    return sorted(valid)


def simultaneous_check():
    for cyclic in (False, True):
        profiles = Counter()
        for perm in permutations((1, 2, 3)):
            cases = two_ternaries(cyclic, (0,) + perm)
            profiles[tuple(sorted(Counter(cases).items()))] += 1
        print("Z/4" if cyclic else "XOR", "two ternaries excluded; orbit profiles",
              dict(profiles))


def scalar_and_table_tests(signed):
    blocks = scalar_block()
    ternary_pack(blocks)
    tail = last_gate()
    odd_packing(blocks, tail)
    signed_odd(signed, tail)
    assignment_check()
    cycles()
    combine(layer(4), layer(2))
    for k, budget in ((2, 2), (3, 5), (4, 8)):
        palette_search(k, budget)
    cnf_two()
    simultaneous_check()
    rank_bound(5, 10)
    rank_bound(6, 16)
    upper = [product_palette(k) for k in range(1, 7)]
    check(upper == [2, 3, 6, 9, 18, 27])
    # R>47/125, with two full helpers, is equivalent to s^47 < 2^(31k).
    cutoffs = []
    for k in range(1, 7):
        cutoffs.append(max(s for s in range(1, 1 << k) if s**47 < (1 << (31*k))))
    check(cutoffs == [1, 2, 3, 6, 9, 15])
    print("Product alphabets:", upper, "  strict 0.376 cutoffs:", cutoffs)


# Signed MDS sharing. For r=2 the integer a+3b represents a+bT, T^2 = -1.
def field_tables(q):
    check(q in (3, 9))

    def add(a, b):
        return (a + b) % 3 + 3 * ((a // 3 + b // 3) % 3)

    def mul(a, b):
        x, y = a % 3, a // 3
        u, v = b % 3, b // 3
        return (x*u - y*v) % 3 + 3 * ((x*v + y*u) % 3)

    field = range(q)
    plus = [[add(a, b) for b in field] for a in field]
    times = [[mul(a, b) for b in field] for a in field]
    for a in field:
        check(add(0, a) == a and add(a, mul(2, a)) == 0 and mul(1, a) == a)
        if a:
            check(set(times[a]) == set(field))
    for a, b, c in product(field, repeat=3):
        check(add(a, b) == add(b, a) and mul(a, b) == mul(b, a))
        check(add(a, add(b, c)) == add(add(a, b), c))
        check(mul(a, mul(b, c)) == mul(mul(a, b), c))
        check(mul(a, add(b, c)) == add(mul(a, b), mul(a, c)))
    return plus, times


def signed_mds(s, t):
    """Exhaust the full block by convolution of finite, independent laws.

    A mask is a polynomial evaluation vector. A reply bin is indexed by a
    shift in the last s-t positions AND a mask. Compressed histograms give
    the count per mask, not just the mass of the shift. The loops check
    every mask translation and expand all nonempty bins at the decoder.
    """
    r = 1 if s <= 3 else 2
    q = 3**r
    n = r * (s - t)
    plus, times = field_tables(q)

    def evaluate_at(coeffs, a):
        u = 0
        for c in reversed(coeffs):
            u = plus[times[a][u]][c]
        return u

    def add(u, v):
        return tuple(plus[x][y] for x, y in zip(u, v))

    def scale(sign, u):
        return tuple(times[sign][x] for x in u)

    masks = tuple(tuple(evaluate_at(c, i) for i in range(s))
                  for c in product(range(q), repeat=t))
    size = q**t
    code = set(masks)
    interpolate = {u[:t]: u for u in masks}
    check(len(code) == len(interpolate) == size)
    check(min(sum(x != 0 for x in u) for u in masks if any(u)) == s - t + 1)
    # Summing two uniform masks gives each mask exactly size times.
    # This same convolution applies at every later addition.
    for u in masks:
        check({add(u, v) for v in masks} == code)

    coalitions = [a for j in range(1, t + 1) for a in combinations(range(s), j)]
    for a in coalitions:
        seen = Counter(tuple(v[i] for i in a) for v in masks)
        check(len(seen) == q**len(a) and set(seen.values()) == {q**(t - len(a))})

    def impulse(j, digit):
        slot, h = divmod(j, r)
        return tuple(times[digit][3**h] if i == t + slot else 0 for i in range(s))

    # One encoder per bit. The X encoder also sends one common sign to
    # all servers. At a nonempty coalition a single copy encodes all copies.
    # The Y masks are independent of that sign. Thus the complete coalition
    # view law is the Cartesian product of the histograms checked here.
    shifts = {}
    for j in range(n):
        words = [[add(u, impulse(j, 1 - b)) for u in masks] for b in (0, 1)]
        for a in coalitions:
            marginal = [Counter(tuple(w[i] for i in a) for w in table)
                        for table in words]
            check(marginal[0] == marginal[1] and len(marginal[0]) == q**len(a))
            for signs in ((None,), (1, 2)):
                views = [Counter({(v, sign): mult for v, mult in law.items()
                                  for sign in signs}) for law in marginal]
                check(views[0] == views[1])
                check(set(views[0].values()) == {q**(t - len(a))})
                check(sum(views[0].values()) == size * len(signs))
        # Evaluate locally on every scalar share for both signs. Split
        # the result by interpolation into its mask and its data shift.
        for b, sign in product((0, 1), (1, 2)):
            residuals = Counter()
            noise = Counter()
            for w in words[b]:
                term = scale(sign, w)
                mask = interpolate[term[:t]]
                delta = add(term, scale(2, mask))
                residuals[delta] += 1
                noise[mask] += 1
            check(noise == Counter(masks))
            check(residuals == {impulse(j, sign * (1 - b)): size})
            shifts[j, b, sign] = next(iter(residuals))

    # Local evaluation is sign*(X+Y). Its distributive expansion was
    # checked for all field elements, including every possible share pair.
    gate_shift = {}
    for j, x, y, sign in product(range(n), (0, 1), (0, 1), (1, 2)):
        d = add(shifts[j, x, sign], shifts[j, y, sign])
        check(d == impulse(j, sign * (2 - x - y) % 3))
        gate_shift[j, x, y, sign] = d

    # Keep every input and every sign tuple. The 2n independent mask
    # permutations, followed by the checked convolution, have this common
    # multiplicity for EACH aggregate mask, conditional on the signs.
    per_mask = size**(2*n - 1)
    tapes = 2**n * size**(2*n)
    by_output = {}
    for x, y in product(range(1 << n), repeat=2):
        hist = Counter()
        for signs in product((1, 2), repeat=n):
            shift = (0,) * s
            for j, sign in enumerate(signs):
                shift = add(shift, gate_shift[j, (x >> j) & 1, (y >> j) & 1, sign])
            hist[shift] += per_mask
        z = x & y
        check(size * sum(hist.values()) == tapes)
        check(hist == by_output.setdefault(z, hist), "transcript law", s, t, x, y)

    # Compare with an independent output-only simulator and decode every
    # distinct reply. Distinct shift/mask pairs must never collide.
    decoded = {}
    laws = {}
    for z, hist in by_output.items():
        target = Counter()
        digits = [(0,) if z >> j & 1 else (1, 2) for j in range(n)]
        for vals in product(*digits):
            data = tuple(pack_digits(vals[i:i+r]) for i in range(0, n, r))
            target[(0,) * t + data] = per_mask * 2**pop(z)
        check(hist == target, "simulator", s, t, z)
        replies = Counter()
        for shift, weight in hist.items():
            for u in masks:
                msg = add(u, shift)
                check(msg not in decoded)
                delta = add(msg, scale(2, interpolate[msg[:t]]))
                ds = [a for symbol in delta[t:] for a in unpack_digits(symbol, r)]
                recovered = sum((a == 0) << j for j, a in enumerate(ds))
                check(recovered == z and delta == shift, "decoding", s, t, msg)
                decoded[msg] = z
                replies[msg] = weight
        check(sum(replies.values()) == tapes)
        laws[z] = replies
    check(len(laws) == 2**n and len(decoded) == q**s)
    print("Signed MDS (%d,%d) GF(%d), %d ANDs: %d inputs x %d tapes, "
          "%d coalitions, %d replies; correct, private, output-only" %
          (s, t, q, n, 4**n, tapes, len(coalitions), len(decoded)))
    return laws


def signed_block():
    """A separate literal enumeration of the three-server, two-gate block."""
    def encode(b, j, mask, sign):
        return tuple(((mask + (i == j + 1) * (1 - b)) % 3, sign) for i in range(3))

    def local(view):
        (x0, u), (y0, _), (x1, v), (y1, _) = view
        return ((x0 + y0) * u + (x1 + y1) * v) % 3

    laws = {}
    reference = None
    for x, y in product(range(4), repeat=2):
        bits = (x & 1, y & 1, x >> 1, y >> 1)
        views = [Counter() for _ in range(3)]
        replies = Counter()
        for masks in product(range(3), repeat=4):
            for u, v in product((1, 2), repeat=2):
                signs = (u, None, v, None)
                shares = [encode(b, i // 2, masks[i], signs[i]) for i, b in enumerate(bits)]
                observed = list(zip(*shares))
                for i, view in enumerate(observed):
                    views[i][view] += 1
                a, b, c = map(local, observed)
                check(int(a == b) + 2 * int(a == c) == (x & y))
                replies[a, b, c] += 1
        if reference is None:
            reference = views
        check(views == reference and all(len(h) == 324 for h in views))
        check(replies == laws.setdefault(x & y, replies))
        check(len(replies) == 3 * 2**(2 - pop(x & y)))
        check(set(replies.values()) == {27 * 2**pop(x & y)})
    print("Signed block: 16 inputs x 324 tapes, every complete view and transcript checked")
    return laws


def signed_odd(laws, tail):
    """On three gates, append each final bit at bit 2 of its server's code."""
    valid = {(t + 4*b) for t in range(3) for b in (0, 1)}
    check({pack_digits((t,), b) for t in range(3) for b in (0, 1)} == valid)
    decoded = {}
    for msg in product(valid, repeat=3):
        (a, u), (b, v), (c, w) = (unpack_digits(code, 1, True) for code in msg)
        decoded[msg] = int(a == b) | (int(a == c) << 1) | ((u ^ v ^ w) << 2)
    by_output = {}
    for x, y in product(range(8), repeat=2):
        pair_z = (x & 3) & (y & 3)
        last_z = (x >> 2) & (y >> 2)
        hist = Counter()
        for (trits, n), (bits, k) in product(laws[pair_z].items(), tail[last_z].items()):
            msg = tuple(pack_digits((a,), b) for a, b in zip(trits, bits))
            check(decoded[msg] == (x & y))
            hist[msg] += n*k
        check(hist == by_output.setdefault(x & y, hist) and sum(hist.values()) == 324*256)
    check(len(decoded) == 216 and len(by_output) == 8)
    print("Signed odd packing: 216 legal triples, 64 inputs, high bits and exact laws")


def signed_six(laws):
    """Check the binary packing and each full input/reply multiplicity."""
    def decode_six(a, b, c):
        z = 0
        for i in range(3):
            z |= int(a % 3 == b % 3) << (2*i)
            z |= int(a % 3 == c % 3) << (2*i + 1)
            a, b, c = a // 3, b // 3, c // 3
        check(a == b == c == 0)
        return z

    check({pack_digits(w) for w in product(range(3), repeat=3)} == set(range(27)))
    check(3 * trit_width(3) == 15 and Fraction(6, 15) == Fraction(2, 5))
    decoded = {t: decode_six(*t) for t in product(range(27), repeat=3)}
    packed = {}
    for z in range(64):
        tables = [laws[(z >> (2*i)) & 3] for i in range(3)]
        hist = Counter()
        for terms in product(*(table.items() for table in tables)):
            replies, weights = zip(*terms)
            codes = tuple(map(pack_digits, zip(*replies)))
            check(max(codes) < 32 and decoded[codes] == z)
            hist[codes] += prod(weights)
        check(sum(hist.values()) == 324**3)
        packed[z] = hist
    check(sum(map(len, packed.values())) == 27**3)
    bins = 0
    for x, y in product(range(64), repeat=2):
        parts = [((x >> i) & 3) & ((y >> i) & 3) for i in (0, 2, 4)]
        z = join(parts, (2, 2, 2))
        check(z == (x & y) and all(decoded[t] == (x & y) for t in packed[z]))
        bins += len(packed[z])
    check(bins == 3176523)
    print("Signed 6/15: 4096 inputs, %d bins, %d legal (5,5,5) triples" %
          (bins, len(decoded)))


def check_scope_examples(signed):
    """Check the small examples that distinguish the privacy hypotheses."""
    for x, y in product(range(2), repeat=2):
        z = x & y
        # Two senders with private common randomness. Equality detects AND.
        replies = Counter(((u + a * (1 - x)) % 3, (u + a * (y - 1)) % 3)
                          for u, a in product(range(3), (1, 2)))
        expected = {(i, j): 1 + z for i, j in product(range(3), repeat=2)
                    if (i == j) == bool(z)}
        check(replies == expected)
        # A joint holder at (2,1) can use affine reconstruction.
        pair = [(u, u ^ z) for u in range(2)]
        check(all((a ^ b) == z for a, b in pair))
        check(all(sorted(side) == [0, 1] for side in zip(*pair)))

    # At x=00 the two-gate block can change replies while keeping output 00.
    for y, triple in ((0, (0, 2, 2)), (1, (0, 1, 2))):
        check(triple == (0, 2 - (y & 1), 2 - (y >> 1)))  # zero masks, positive signs
        check(signed[0][triple] > 0)


def main():
    preflight()
    signed = signed_block()
    check_scope_examples(signed)
    for s, t in ((2, 1), (3, 1), (3, 2), (4, 2), (5, 2), (5, 3)):
        laws = signed_mds(s, t)
        if (s, t) == (3, 1):
            check(laws == signed)
            signed_six(laws)
    vector_tests()
    scalar_and_table_tests(signed)
    finite_tests()
    print("PASS: signed MDS sharing, 6/15, fair-coin 6/17, one-client layers and finite bounds")


if __name__ == "__main__":
    main()
