#!/usr/bin/env python3
"""Finite checks for first-order alternation on infinite words.

shape and leq implement a bounded block game on finite words and lassos.
bounded_cover combines finite game types with Büchi transition effects.
matrix_masks computes two-block tests independently via atomic diagrams.
The Boolean test count is checked against an exhaustive upset search.
The general proof-list enumeration is given in the paper.
"""
from functools import lru_cache
from itertools import product, combinations, permutations
from collections import deque


cache = lru_cache(maxsize=None)


def check(condition):
    """Keep finite checks and their table updates active under python -O."""
    if not condition:
        raise AssertionError("finite verification failed")


def words(n, alphabet='ab'):
    for size in range(n + 1):
        for v in product(alphabet, repeat=size):
            yield ''.join(v)


def lasso(s, p):
    if not p:
        raise ValueError('the loop has to be nonempty')
    return s, p


def tail(s, p, i):
    if i <= len(s):
        return s[i:], p
    check(p)
    d = (i - len(s)) % len(p)
    return '', p[d:] + p[:d]


def sample(s, p, n):
    return (s + p * n)[:n]


# A compact integer for each exact set of marked gap decompositions.
_shapes = [frozenset()]
_codes = {_shapes[0]: 0}


@cache
def shape(s, p, k, m):
    """p empty denotes finite sort. m bounds each block, zero moves allowed."""
    check(m >= 1 and k >= 0)
    if not k:
        return 0
    if k == 1:
        key = frozenset((u, (0,) * (len(u) + 1)) for u in scatter(s, p, m))
        if key not in _codes:
            _codes[key] = len(_shapes)
            _shapes.append(key)
        return _codes[key]
    # Between consecutive marks, omit whole turns after 2^r untouched
    # turns. The intervening word then has the same rank-r FO type by
    # the interval game. Retain a partial turn too. The final gap is
    # always infinite when the original word is.
    r = (k - 1) * m
    bound = len(s) + m * ((1 << r) + 1) * len(p)
    u = sample(s, p, bound)
    result = set()
    for n in range(m + 1):
        for xs in combinations(range(len(u)), n):
            letters = ''.join(u[x] for x in xs)
            prev, gaps = 0, []
            for x in xs:
                gaps.append(shape(u[prev:x], '', k - 1, m))
                prev = x + 1
            gaps.append(shape(*tail(s, p, prev), k - 1, m))
            result.add((letters, tuple(gaps)))
    key = frozenset(result)
    if key not in _codes:
        _codes[key] = len(_shapes)
        _shapes.append(key)
    return _codes[key]


@cache
def leq(x, y):
    if x == y:
        return True
    # Tuple order and equality are preserved by matching distinct
    # markers in sorted order. On role reversal a player may spend the
    # entire remaining block in any one gap. Conversely the gap replies
    # can be played in parallel and their tuples interleaved.
    return all(any(u == v and all(leq(b, a) for a, b in zip(gs, hs))
                   for v, hs in _shapes[y]) for u, gs in _shapes[x])


def cmp(x, y, k, m):
    check(bool(x[1]) == bool(y[1]))
    return leq(shape(*x, k, m), shape(*y, k, m))


def add(S, c, m):
    return S | frozenset(w + c for w in S if len(w) < m)


EMPTY = frozenset([''])


@cache
def scatter(s, p, m):
    S = EMPTY
    for c in s:
        S = add(S, c, m)
    while p:
        old = S
        for c in p:
            S = add(S, c, m)
        if S == old:
            break
    return S


def orbit(s, p, m, n):
    """Finite graph traversal for n ordered distinct existential marks.
    Track all possibilities for universals in the open gaps, without
    the rank truncation or the recursive game used by shape.
    """
    u = s + p
    check(p)
    tasks = [(0, (), '', EMPTY)]
    seen = set()
    while tasks:
        state = tasks.pop()
        if state in seen:
            continue
        seen.add(state)
        i, done, marks, S = state
        nxt = i + 1 if i + 1 < len(u) else len(s)
        if len(marks) == n:
            yield marks, done + (scatter(*tail(s, p, i), m),)
            continue
        tasks.append((nxt, done, marks, add(S, u[i], m)))
        tasks.append((nxt, done + (S,), marks + u[i], EMPTY))


def surjections(n, k):
    return (idx for idx in product(range(k), repeat=n)
            if len(set(idx)) == k)


@cache
def diagrams(marks, gaps, m, assignment):
    """Atomic diagrams represented by ordered letters and indices of variables."""
    result = set()
    for parts in product(*gaps):
        if sum(map(len, parts)) > m:
            continue
        cells, fixed, extra = [], [], set()
        for i, part in enumerate(parts):
            extra.update(range(len(cells), len(cells) + len(part)))
            cells.extend(part)
            if i < len(marks):
                fixed.append(len(cells))
                cells.append(marks[i])
        names = tuple(fixed[i] for i in assignment)
        for ys in product(range(len(cells)), repeat=m):
            if extra.issubset(ys):
                result.add((''.join(cells), names + ys))
    return frozenset(result)


@cache
def matrix_masks(s, p, m):
    # A quantifier-free matrix is an arbitrary subset of all atomic
    # diagrams. Its truth after E^m A^m is the upward closure of masks.
    pool = set()
    for n in range(1, m + 1):
        for chosen, gaps in orbit(s, p, m, n):
            for xs in surjections(m, n):
                pool.add(diagrams(chosen, gaps, m, xs))
    return frozenset(a for a in pool if not any(b < a for b in pool))


def implies(F, G):
    return all(any(g <= f for g in G) for f in F)


# Büchi profiles, including acceptance on arrival. Automata are
# (number of states, initial set, accepting set, {(state,letter): set}).
def identity(n):
    return frozenset((i, i, False) for i in range(n))


def step(aut, c):
    n, _, final, tr = aut
    return frozenset((i, j, j in final)
                     for i in range(n) for j in tr.get((i, c), ()))


def mul(a, b):
    return frozenset((i, j, x or y) for i, h, x in a for l, j, y in b
                     if l == h)


def effect(aut, w):
    E = identity(aut[0])
    for c in w:
        E = mul(E, step(aut, c))
    return E


def live(aut, S, E):
    reach = {(i, i) for i in range(aut[0])} | {(i, j) for i, j, _ in E}
    while True:
        more = reach | {(i, j) for i, h in reach for l, j in reach if l == h}
        if more == reach:
            break
        reach = more
    starts = {v for u, v, _ in S if u in aut[1]}
    return any(bit and (j, i) in reach and any((s, i) in reach for s in starts)
               for i, j, bit in E)


def direct_live(aut, s, p):
    """Independent product of a lasso graph with the Büchi transition graph."""
    u = s + p

    def close(seed):
        todo, seen = list(seed), set()
        while todo:
            a, i = todo.pop()
            if (a, i) in seen:
                continue
            seen.add((a, i))
            j = i + 1 if i + 1 < len(u) else len(s)
            todo.extend((b, j) for b in aut[3].get((a, u[i]), ()))
        return seen

    for a, i in close((a, 0) for a in aut[1]):
        if a in aut[2]:
            j = i + 1 if i + 1 < len(u) else len(s)
            if (a, i) in close((b, j) for b in aut[3].get((a, u[i]), ())):
                return True
    return False


def bounded_cells(automata, k, m, alphabet='ab'):
    # Enumerate nonempty representatives separately even if a period
    # has the same automaton effect as the empty word.
    start = tuple(identity(a[0]) for a in automata)
    todo = deque([('', start)])
    rep = {}
    while todo:
        w, E = todo.popleft()
        key = (bool(w), E, shape(w, '', k, m))
        if key in rep:
            continue
        rep[key] = w
        for c in alphabet:
            todo.append((w + c, tuple(mul(e, step(a, c))
                                      for a, e in zip(automata, E))))
    cells = [{} for _ in automata]
    # Every cell has a lasso by Ramsey. Replacing either component by
    # its representative preserves the bounded game by composition.
    for (_, S, _), s in rep.items():
        for (positive, E, _), p in rep.items():
            if positive:
                mask = [live(a, u, v) for a, u, v in zip(automata, S, E)]
                if any(mask):
                    t = shape(s, p, k, m)
                    for d, ok in zip(cells, mask):
                        if ok:
                            d.setdefault(t, (s, p))
    return cells, len(rep)


def bounded_cover(cells, boolean=False):
    """Return cone bases with an avoided index, or one shared bad tuple."""
    K, *avoid = cells
    answer = []
    for x, stem in K.items():
        bad = [stem]
        for i, targets in enumerate(avoid):
            witness = next((v for y, v in targets.items()
                            if leq(x, y) and (not boolean or leq(y, x))), None)
            if witness is None:
                answer.append((x, i))
                break
            bad.append(witness)
        else:
            return False, bad
    return True, answer


def check_phases():
    """Generate a finite aperiodic ordered monoid, with the actual
    bounded E-A order. Test the algebraic part of the phase argument."""
    todo, raw = deque(['']), {}
    while todo:
        w = todo.popleft()
        sig = shape(w, '', 2, 1)
        if sig not in raw:
            raw[sig] = w
            todo.extend(w + a for a in 'ab')
    profiles = {t: frozenset(v for v in raw if leq(t, v)) for t in raw}
    keys = list(dict.fromkeys(profiles.values()))
    code = {t: keys.index(z) for t, z in profiles.items()}
    rep = {code[t]: w for t, w in raw.items()}
    M = list(range(len(keys)))

    def q(w):
        return code[shape(w, '', 2, 1)]

    def below(i, j):
        return keys[j] <= keys[i]

    mul_table = [[q(rep[x] + rep[y]) for y in M] for x in M]
    one = q('')

    def times(*indices):
        out = one
        for h in indices:
            out = mul_table[out][h]
        return out

    for x, y, z in product(M, repeat=3):
        check(times(times(x, y), z) == times(x, times(y, z)))
        if below(x, y):
            check(below(times(x, z), times(y, z)))
            check(below(times(z, x), times(z, y)))

    def power(x):
        y = x
        for _ in M:
            y = times(y, x)
        check(times(y, x) == times(x, y) == times(y, y) == y)
        return y

    idem = [i for i in M if power(i) == i]
    inv, cases, changed = {}, 0, 0
    for e, a, b in product(idem, M, M):
        if times(a, b) != e:
            continue
        A, B = times(e, a), times(b, e)
        h = times(B, A)
        check(times(A, B) == e and h in idem)
        check(times(A, h) == A and times(h, B) == B)
        check(inv.setdefault((e, h), (A, B)) == (A, B))
        if times(b, e) == b:
            # u=a and r=b. The first prefix need not be left absorbed.
            u, r = a, b
            check(times(r, u) == h)
            check(times(u, h, r) == e)
            check(times(u, B) == times(A, r) == e)
            cases += 1
            changed += (times(e, u) != u)
    check(any(e != h for e, h in inv))
    check(changed)
    # At level d in the sandwich proof, q=f q f and q <= g
    # where g is a factor of f. This implication is tested on this
    # particular finite order only.
    factors = {f: {g for a, g, c in product(M, repeat=3)
                   if times(a, g, c) == f} for f in idem}
    sandwiches = 0
    offdiag_sandwiches = 0
    for f, t in product(idem, idem):
        if times(f, t, f) == t and any(below(t, g) for g in factors[f]):
            check(below(t, f))
            sandwiches += 1
            if t != f:
                offdiag_sandwiches += 1
    check(sandwiches and not offdiag_sandwiches)
    # Slot cuts and concatenated cuts genuinely differ.
    check(q('ab' + 'a') == q('a' + 'ba') and q('ab') != q('a'))
    for e in M:
        h = power(e)
        for z in M:
            if power(z) == h:
                check(times(e, h, e) == h == times(e, h, z, h))
    print('phase quotient:', len(M), 'elements,', len(idem), 'idempotents,',
          cases, 'cuts,', changed, 'unabsorbed prefixes,', sandwiches,
          'sandwiches (', offdiag_sandwiches, 'off-diagonal )')


def slot_check():
    """Erasure may retag a letter. Multiplication remains conditional on
    ordered slots. Check bounded lifting for the erased and slotted orders.
    """
    points = [(w[:i], w[i:]) for w in words(3) for i in range(len(w)+1)]

    def splits(p):
        a, b = p
        return ([( (a[:i], ''), (a[i:], b)) for i in range(len(a) + 1)]
                + [((a, b[:i]), ('', b[i:])) for i in range(1, len(b) + 1)])

    @cache
    def order(a, b, separate):
        if separate:
            return all(cmp((x, ''), (y, ''), 3, 1) for x, y in zip(a, b))
        return cmp((''.join(a), ''), (''.join(b), ''), 2, 1)

    left, right = ('a', ''), ('', 'a')
    check(order(left, right, False) and not order(left, right, True))
    check(order(right, left, False) and not order(right, left, True))
    # Full cut lifting is an all-budget fact. These finite checks use
    # a stronger premise (enough markers for the entire finite source).
    total = 0
    for a, b in product(points, repeat=2):
        for separate in (True, False):
            parts = zip(a, b) if separate else [(''.join(a), ''.join(b))]
            if not all(cmp((x, ''), (y, ''), 2, 3) for x, y in parts):
                continue
            for u, v in splits(a):
                check(any(order(u, r, separate) and order(v, s, separate)
                           for r, s in splits(b)))
                total += 1
    print('slot cuts:', total, '| retagging changes at the high boundary')


def threshold_tests(n, order, demand):
    """Return the initial bit and nested upsets for a finite partial labeling.

    The point numbers must be in a linear extension. None is unconstrained.
    Only strict comparisons occur in order.
    """
    def solution(start):
        # best[v] counts changes up to a constrained last point v.
        best = {}
        levels = []
        for v in range(n):
            earlier = [u for u in best if (u, v) in order]
            if demand[v] is not None:
                best[v] = max([int(start != demand[v])] +
                              [best[u] + (demand[u] != demand[v])
                               for u in earlier])
            levels.append(max([best.get(v, 0)] + [best[u] for u in earlier]))
        return start, [{v for v in range(n) if levels[v] >= a}
                       for a in range(1, max(levels, default=0) + 1)]

    return min(map(solution, (0, 1)), key=lambda item: len(item[1]))


def check_minimum():
    """Independently try arbitrary (not necessarily nested) upset subsets.

    A Boolean function on the selected inputs exists precisely when each
    oppositely prescribed pair has different input vectors.
    """
    count = 0
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for bits in product((0, 1), repeat=len(pairs)):
            order = {e for e, bit in zip(pairs, bits) if bit}
            if any((u, w) not in order for u, v in order
                   for t, w in order if t == v):
                continue
            upsets = [set(i for i, b in enumerate(a) if b)
                      for a in product((0, 1), repeat=n)
                      if all(a[x] <= a[y] for x, y in order)]
            cuts = [{(x, y) for x, y in pairs if (x in U) != (y in U)}
                    for U in upsets]
            for demand in product((None, 0, 1), repeat=n):
                b, tests = threshold_tests(n, order, demand)
                check(all(U in upsets for U in tests))
                check(all(V <= U for U, V in zip(tests, tests[1:])))
                check(all(d is None or d == (b + sum(i in U for U in tests)) % 2
                           for i, d in enumerate(demand)))
                need = {(x, y) for x, y in pairs
                        if {demand[x], demand[y]} == {0, 1}}
                for size in range(len(tests)):
                    check(not any(need <= set().union(*chosen)
                                   for chosen in combinations(cuts, size)))
                count += 1
    print('Boolean test minimum vs arbitrary upsets:', count, 'instances')


def check_branching():
    """Compare shared and separate middle choices on a two-leaf tree."""
    root, p, q = lasso('', 'c'), lasso('', 'ca'), lasso('', 'cb')
    middle = [p, q]

    def possible(leaves):
        return any(cmp(root, y, 1, 1) and
                   all(cmp(y, leaf, 1, 1) for leaf in leaves)
                   for y in middle)

    check(possible([p]) and possible([q]) and not possible([p, q]))
    check(possible([p, p]))
    # On a mixed path, separate choices of truth vectors can even
    # make the same two middle candidates pass incompatible edges.
    low = lambda y: cmp(p, y, 1, 1)
    high = lambda y: cmp(y, q, 2, 1)
    check(any(map(low, middle)) and any(map(high, middle)))
    check(not any(low(y) and high(y) for y in middle))
    print('branching: shared middle and incompatible path choices')


def check_aligned_exits():
    """A bounded two-exit calculation above the trivial phase level.

    Ordinary blocks stand in for the period factors. The checks use only
    the one-position-per-round game, not the full logical comparisons.
    """
    e = 'ababab'
    exits = [(e, e, e), (e, 'abaabab', e)]
    F = ''.join(prefix + loop + suffix for prefix, loop, suffix in exits)
    source = lasso('', F)
    J = ''
    for prefix, loop, suffix in exits:
        # At level two the three factors have identical bounded types.
        check(all(shape(w, '', 2, 1) == shape(e, '', 2, 1)
                   for w in (prefix, loop, suffix, F)))
        rest = F[len(J) + len(prefix) + len(loop) + len(suffix):]
        child, after = lasso('', loop), lasso(suffix + rest, F)
        check(cmp(child, after, 2, 1) and cmp(after, child, 2, 1))
        # Same alphabet, but a different first letter spoils the comparison.
        wrong = lasso('b' + suffix + rest, F)
        check(scatter(*wrong, 1) == scatter(*child, 1))
        check(not cmp(wrong, child, 2, 1))
        check(cmp(lasso(prefix, loop), lasso(F[len(J):], F), 3, 1))
        check(cmp(source, lasso(F + J + prefix, loop), 4, 1))
        J += prefix + loop + suffix
    print('level-four exits: two aligned cuts and mismatched suffix controls')


def graph_game(m):
    """Bounded game via interval types, independently of the rank cutoff.

    A descriptor records the selected letters and all intervening interval
    types one round down. Appending a letter either extends the last gap
    or selects the letter and starts a fresh gap.
    """
    @cache
    def empty(k):
        return frozenset({('', (empty(k-1),))}) if k else 0

    @cache
    def extend(T, a, k):
        if not k:
            return 0
        out = set()
        for w, gaps in T:
            out.add((w, gaps[:-1] + (extend(gaps[-1], a, k-1),)))
            if len(w) < m:
                out.add((w + a, gaps + (empty(k-1),)))
        return frozenset(out)

    @cache
    def infinite(x, start, k):
        if not k:
            return 0
        s, p = x
        out = {('', (infinite(x, start, k-1),))}
        todo = [(start, '', (), empty(k-1))]
        seen = set()
        while todo:
            state = todo.pop()
            if state in seen:
                continue
            seen.add(state)
            j, w, gaps, current = state
            a = (s + p)[j]
            h = j + 1 if j + 1 < len(s + p) else len(s)
            todo.append((h, w, gaps, extend(current, a, k-1)))
            if len(w) < m:
                new = gaps + (current,)
                # Stop after this marker, or prepare to choose another.
                out.add((w + a, new + (infinite(x, h, k-1),)))
                if len(w) + 1 < m:
                    todo.append((h, w + a, new, empty(k-1)))
        return frozenset(out)

    @cache
    def implies_type(T, U):
        if T == U:
            return True
        replies = {}
        for w, g in U:
            replies.setdefault(w, []).append(g)
        return all(any(all(implies_type(b, a) for a, b in zip(g, h))
                       for h in replies.get(w, ())) for w, g in T)

    def compare(x, y, k):
        return implies_type(infinite(x, 0, k), infinite(y, 0, k))

    return compare


def check_mixed_exits():
    """Test both orders of a level-two and a level-three block."""
    one, two = graph_game(1), graph_game(2)
    for blocks in permutations([(2, 'a', 'b', 'a'), (3, 'b', 'ab', 'a')]):
        F = ''.join(u + t + r for _, u, t, r in blocks)
        before = ''
        for i, u, t, r in blocks:
            check(cmp((u, t), (F[len(before):], F), i - 1, 1))
            source, target = ('', F), (F * 2 + before + u, t)
            check(cmp(source, target, i, 1) and one(source, target, i))
            # With two positions the same concrete target can fail.
            check(two(source, target, i) == (i == 2))
            # Dropping a recurrent letter works only at the lower exit.
            check(cmp(('', F), (F * 2 + before + u, 'b'), i, 1) == (i == 2))
            before += u + t + r
    # A single ordinary turn cannot in general replace the powered prefix.
    F = 'babaaba'
    check(not cmp(('', F), (F + 'b', 'ab'), 3, 1))
    check(not one(('', F), (F + 'b', 'ab'), 3))
    print('mixed exits: both orders, two budgets, recurrent-letter and prefix controls')


def check_successor_code():
    """Test the two coding maps on a counter and a nondeterministic automaton."""
    counter = (3, {0}, {0}, {(i, c): {(i + (1 if c == 'a' else -1)) % 3}
                            for i in range(3) for c in 'ab'})
    finite_b = (2, {0}, {1}, {(0, 'a'): {0, 1}, (0, 'b'): {0}, (1, 'a'): {1}})
    automata = counter, finite_b

    @cache
    def label(w):
        return (frozenset(w),) + tuple(effect(a, w) for a in automata)

    def times(x, y):
        return (x[0] | y[0],) + tuple(mul(a, b) for a, b in zip(x[1:], y[1:]))

    def idem(x):
        return times(x, x) == x

    @cache
    def distance(T):
        lengths = [1]
        for c in 'ab':
            v = label(c)
            U = frozenset({v} | {times(u, v) for u in T})
            if not any(map(idem, U)):
                lengths.append(1 + distance(U))
        return max(lengths)

    D = distance(frozenset())

    def hit(w):
        return any(idem(label(w[i:j])) for j in range(1, len(w) + 1)
                   for i in range(j))

    check(all(hit(''.join(w)) for w in product('ab', repeat=D)))
    check(any(not hit(''.join(w)) for w in product('ab', repeat=D - 1)))
    @cache
    def witness(window):
        return next((window[:j] for j in range(1, D + 1)
                     if idem(label(window[:j]))), '')

    # For fixed d, each kind of input window must determine a block of
    # tagged letters. Check this across different positions and lassos.
    ahead, initial = {}, {}
    count = overlaps = 0
    for s, p in product(words(3), words(3)):
        if not p:
            continue
        split, end = len(s), len(s) + len(p)
        # Include positions on both sides of the stem-period boundary.
        limit = end + D + len(p)
        x = sample(s, p, limit + 2*D)
        marks = [witness(x[i:i+D]) for i in range(limit + D)]
        for i in range(limit):
            check(any(marks[i:i+D]))
            overlaps += sum(bool(marks[j])
                            for j in range(i + 1, i + len(marks[i])))
        for d in (1, 2, D + 2, 3*D):
            chunks = [marks[i]*d + x[i] for i in range(limit + D)]
            stem = ''.join(chunks[:split])
            period = ''.join(chunks[split:end])
            expanded = ''.join(chunks)
            check(expanded == sample(stem, period, len(expanded)))
            for n, _, final, tr in automata:
                for start in range(n):
                    aut = n, {start}, final, tr
                    check(direct_live(aut, s, p) == direct_live(aut, stem, period))
            pos = 0
            for i in range(limit):
                stop = pos + len(chunks[i])
                fwd = tuple(expanded[j:j+d+1] for j in range(pos, stop))
                check(all(len(w) == d+1 for w in fwd))
                right = x[i:i+2*D]
                check(ahead.setdefault((d, right), fwd) == fwd)
                pos = stop
            # Recover backward tags by a fixed prefix and a shift.
            prefix = tuple((expanded[j], expanded[:j]) for j in range(d))
            check(initial.setdefault((d, x[:2*D]), prefix) == prefix)
            shifted = prefix + tuple((w[-1], w[:-1]) for i in range(limit)
                                     for w in ahead[d, x[i:i+2*D]])
            check(shifted == tuple((expanded[j], expanded[max(0, j-d):j])
                                    for j in range(pos+d)))
            count += 1
    check(overlaps)
    print('successor windows:', count, 'expansions, least window', D,
          'with overlapping factors and both tag directions')


def tests():
    base = lasso('', 'ab')
    for m in range(1, 11):
        delayed = ('ab' * m, 'a')
        check(scatter(*base, m) == scatter(*delayed, m) == set(words(m)))
        check('b' * (m + 1) not in scatter(*delayed, m + 1))
        check('b' * (m + 1) in scatter(*base, m + 1))
        check(cmp(base, delayed, 2, 1) and not cmp(delayed, base, 2, 1))
    check(len(scatter(*base, 10)) == 2047)
    try:
        lasso('ab', '')
    except ValueError:
        pass
    else:
        raise AssertionError('empty loop admitted')
    print('alternating prefix: 10 budgets, 2047 scattered words, strict reversal')

    L = [(s, p) for s in words(1) for p in words(2) if p]
    counted = 0
    for m in (1, 2):
        for x, y in product(L, repeat=2):
            check(cmp(x, y, 1, m) == (scatter(*x, m) <= scatter(*y, m)))
            check(cmp(x, y, 2, m) == implies(matrix_masks(*x, m), matrix_masks(*y, m)))
            counted += 1
    # Explicit vector over all 1024 matrices for one variable per block.
    universe = [(a, (0, 0)) for a in 'ab'] + [
        (a + b, order) for a, b in product('ab', repeat=2)
        for order in ((0, 1), (1, 0))]
    check(len(universe) == 10)
    vectors = {}
    for x in L:
        masks = [sum(1 << universe.index(d) for d in F) for F in matrix_masks(*x, 1)]
        vectors[x] = {a for a in range(1024) if any(a & f == f for f in masks)}
    for x, y in product(L, repeat=2):
        check(cmp(x, y, 2, 1) == (vectors[x] <= vectors[y]))
    print('game vs atomic matrices:', counted, 'ordered comparisons; 1024 truth columns')

    checks = 0
    for s, p in product(words(1), words(3)):
        if not p:
            continue
        for d in range(len(p) + 1):
            for power in (1, 2):
                a = (s, p)
                b = (s + p[:d], (p[d:] + p[:d]) * power)
                for k, m in ((1, 2), (2, 1), (3, 1), (4, 1)):
                    check(shape(*a, k, m) == shape(*b, k, m))
                    checks += 1
    print('rotations and period changes:', checks)

    def mono(c):
        return 1, {0}, {0}, {(0, c): {0}}

    allw = (1, {0}, {0}, {(0, 'a'): {0}, (0, 'b'): {0}})
    infb = (2, {0}, {1}, {(i, c): {int(c == 'b')} for i in (0, 1) for c in 'ab'})
    finb = (2, {0}, {1}, {(0, 'a'): {0, 1}, (0, 'b'): {0}, (1, 'a'): {1}})
    none = (1, {0}, set(), allw[3])
    autos = [allw, mono('a'), mono('b'), infb, finb, none]
    bchecks = 0
    for aut, s, p in product(autos, words(3), words(3)):
        if p:
            check(live(aut, effect(aut, s), effect(aut, p)) == direct_live(aut, s, p))
            bchecks += 1
    cells, size = bounded_cells(autos, 1, 1)
    # Every pair is bad, yet no single source embeds in both constants.
    for boolean in (False, True):
        check(all(not bounded_cover([cells[0], cells[i]], boolean)[0] for i in (1, 2)))
        check(bounded_cover(cells[:3], boolean)[0])
        check(bounded_cover([cells[5]], boolean)[0])
        check(not bounded_cover([cells[0]], boolean)[0])
        check(bounded_cover([cells[0], cells[5]], boolean)[0])
        check(not bounded_cover(cells[3:5], boolean)[0])
    cells2, size2 = bounded_cells([infb, finb], 2, 1)
    # E A detects finitely many b's in this direction only.
    check(bounded_cover(cells2[::-1])[0])
    check(not bounded_cover(cells2)[0])
    check(bounded_cover(cells2, True)[0])
    for d, a in zip(cells2, [infb, finb]):
        for t, (s, p) in d.items():
            check(direct_live(a, s, p))
            check(t == shape(s, p, 2, 1))
    print('Büchi products:', bchecks, '| finite congruences:', size, size2,
          '| shared-source and polarity checks passed')

    # Reversal and unmarked-block insertion at bounded budgets. A prefix
    # with m full repeats contains all m marks up to whole-turn shifts.
    count = 0
    for p, v in product([w for w in words(2) if w], words(2)):
        for k, m in ((1, 2), (2, 2), (3, 1)):
            if cmp((v, ''), (p, ''), k - 1, m):
                q = p * (2 ** (k*m) + m + 1)
                check(cmp((q + p + q, ''), (q + v + q, ''), k, m))
                count += 1
        for q in ('a', 'b', 'ba'):
            for k, m in ((1, 2), (2, 2), (3, 1)):
                if cmp((v, q), ('', p), k - 1, m):
                    check(cmp(('', p), (p * m + v, q), k, m))
                    count += 1
    print('finite insertion and infinite final-gap tests:', count)

    # A concrete multi-exit instance. At level 2 the common class
    # two levels lower is trivial. Consecutive blocks realize distinct
    # suffix choices after enough complete turns of the common source.
    exits = [('a', 'ab', 'a'), ('b', 'ba', 'b'), ('ab', 'ab', 'ab')]
    for order in permutations(exits):
        F = ''.join(u + t + r for u, t, r in order)
        for m in (1, 2):
            J = ''
            for u, t, r in order:
                check(set(t) == set(F))
                target = (F * m + J + u, t)
                check(cmp(('', F), target, 2, m))
                J += u + t + r
    print('synchronized exits: 6 orders, 2 budgets, 3 branches')
    check_phases()
    slot_check()
    check_branching()
    check_aligned_exits()
    check_mixed_exits()
    check_minimum()
    check_successor_code()
    print('OK')


if __name__ == '__main__':
    tests()
