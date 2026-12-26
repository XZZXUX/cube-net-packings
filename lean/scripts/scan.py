# Python 3.10+. Each pair xy is one cell of a net.
codes = """000102112131 000102121314 000111121321 000111121322
000111121323 000111122131 000111122223 000111212231 000111213132
011011121321 011011121322""".split()
menu = [set() for x in range(6)]
for s in codes:
    cells = [(int(s[i]), int(s[i+1])) for i in range(0, 12, 2)]
    for sign in (1, -1):
        t = [(sign*x, y) for x, y in cells]
        for turn in range(4):
            t = [(-y, x) for x, y in t]
            a, b = min(t, key=lambda p: (p[1], p[0]))
            for x in range(6):
                if all(0 <= x+u-a < 6 for u, v in t):
                    menu[x].add(frozenset(u-a+6*(v-b) for u,v in t))
assert list(map(len, menu)) == [20, 44, 58, 54, 38, 10]
pending = [(0, frozenset(), 0)]
seen = set(pending)
edges = 0
while pending:
    p, F, h = pending.pop()
    moves = list(menu[p % 6])
    if h < 6:
        moves.append(frozenset([0]))
    for A in moves:
        if F & A:
            continue
        G = F | A
        d = 0
        while d in G:
            d += 1
        q = (p+d) % 36
        E = frozenset(x-d for x in G if x >= d)
        assert q != 0 or E
        edges += 1
        z = (q, E, h + (len(A) == 1))
        if z not in seen:
            seen.add(z)
            pending.append(z)
print(len(seen), edges)

