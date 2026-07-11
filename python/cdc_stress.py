import random

def cycle_space_basis(nv, edges):
    parent = list(range(nv))
    def find(x):
        while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
        return x
    tree = []; basis_edges = []
    for i, (u, v) in enumerate(edges):
        ru, rv = find(u), find(v)
        if ru != rv: parent[ru] = rv; tree.append(i)
        else: basis_edges.append(i)
    tadj = {v: [] for v in range(nv)}
    for i in tree:
        u, v = edges[i]; tadj[u].append((v, i)); tadj[v].append((u, i))
    def tree_path(u, v):
        prev = {u: (None, None)}; stack = [u]
        while stack:
            x = stack.pop()
            if x == v: break
            for (y, ei) in tadj[x]:
                if y not in prev: prev[y] = (x, ei); stack.append(y)
        mask = 0; x = v
        while prev[x][0] is not None:
            mask ^= (1 << prev[x][1]); x = prev[x][0]
        return mask
    return [(1 << i) ^ tree_path(*edges[i]) for i in basis_edges]

def nz_flow(nv, edges, rng, tries=100000):
    basis = cycle_space_basis(nv, edges)
    m = len(edges)
    for _ in range(tries):
        f = [0]*m
        for bit in range(3):
            vec = 0
            for b in basis:
                if rng.random() < 0.5: vec ^= b
            for i in range(m):
                if (vec >> i) & 1: f[i] |= (1 << bit)
        if all(x != 0 for x in f): return f
    return None

def solve_F2(rows, rhs, nvars):
    rows = rows[:]; rhs = rhs[:]
    piv = {}; r = 0
    for col in range(nvars):
        p = next((i for i in range(r, len(rows)) if (rows[i] >> col) & 1), None)
        if p is None: continue
        rows[r], rows[p] = rows[p], rows[r]; rhs[r], rhs[p] = rhs[p], rhs[r]
        for i in range(len(rows)):
            if i != r and ((rows[i] >> col) & 1):
                rows[i] ^= rows[r]; rhs[i] ^= rhs[r]
        piv[col] = r; r += 1
    for i in range(len(rows)):
        if rows[i] == 0 and rhs[i] == 1: return None
    x = [0]*nvars
    for col, i in piv.items(): x[col] = rhs[i]
    return x

def cdc_once(nv, edges, rng):
    m = len(edges)
    inc = {v: [] for v in range(nv)}
    for i, (u, v) in enumerate(edges): inc[u].append(i); inc[v].append(i)
    assert all(len(inc[v]) == 3 for v in range(nv))
    f = nz_flow(nv, edges, rng)
    if f is None: return "noflow"
    for v in range(nv):
        s = 0
        for i in inc[v]: s ^= f[i]
        assert s == 0
    g = {}
    for v in range(nv):
        a, b, c = inc[v]
        g[(v, a)] = 0; g[(v, b)] = f[a]; g[(v, c)] = 0
    d = [g[(edges[i][0], i)] ^ g[(edges[i][1], i)] for i in range(m)]
    nvars = 3*nv + m
    rows = []; rhs = []
    for i, (u, v) in enumerate(edges):
        for bit in range(3):
            mask = (1 << (3*u + bit)) | (1 << (3*v + bit))
            if (f[i] >> bit) & 1: mask |= (1 << (3*nv + i))
            rows.append(mask); rhs.append((d[i] >> bit) & 1)
    sol = solve_F2(rows, rhs, nvars)
    if sol is None: return "LEMMA-2.2-FAILS"
    t = [sum(sol[3*v + b] << b for b in range(3)) for v in range(nv)]
    P = []
    for i, (u, v) in enumerate(edges):
        Pu = frozenset({t[u] ^ g[(u, i)], t[u] ^ g[(u, i)] ^ f[i]})
        Pv = frozenset({t[v] ^ g[(v, i)], t[v] ^ g[(v, i)] ^ f[i]})
        if Pu != Pv or len(Pu) != 2: return "P-DISAGREE"
        P.append(Pu)
    for v in range(nv):
        for s in range(8):
            if sum(1 for i in inc[v] if s in P[i]) not in (0, 2): return "COND1-FAIL"
    cover = [0]*m
    for s in range(8):
        Ms = [i for i in range(m) if s in P[i]]
        deg = {}
        for i in Ms:
            deg[edges[i][0]] = deg.get(edges[i][0], 0) + 1
            deg[edges[i][1]] = deg.get(edges[i][1], 0) + 1
        if any(dv not in (0, 2) for dv in deg.values()): return "MS-DEG-FAIL"
        for i in Ms: cover[i] += 1
    if any(c != 2 for c in cover): return "COVER-FAIL"
    return "OK"

def flower(n):
    E = []
    for i in range(n):
        E += [(i, n+i), (i, 2*n+i), (i, 3*n+i)]
    for i in range(n):
        E.append((n+i, n+(i+1) % n))
        E.append((2*n+i, 3*n+(i+1) % n))
        E.append((3*n+i, 2*n+(i+1) % n))
    return (4*n, E)

def blanusa1():
    # Blanusa first snark, 18 vertices (standard adjacency)
    E = [(0,1),(0,5),(0,12),(1,2),(1,17),(2,3),(2,7),(3,4),(3,16),(4,5),(4,10),(5,6),
         (6,7),(6,13),(7,8),(8,9),(8,14),(9,10),(9,15),(10,11),(11,12),(11,15),(12,13),
         (13,14),(14,17),(15,16),(16,17)]
    return (18, E)

def random_cubic_bridgeless(n, rng):
    # random cubic via perfect-matching union of a Hamiltonian cycle (bridgeless by construction)
    perm = list(range(n)); rng.shuffle(perm)
    E = [(perm[i], perm[(i+1) % n]) for i in range(n)]
    rest = list(range(n)); rng.shuffle(rest)
    E += [(rest[2*i], rest[2*i+1]) for i in range(n//2)]
    return (n, E)

rng = random.Random(20260711)
graphs = [("theta", (2, [(0,1)]*3)), ("K4", (4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])),
          ("Petersen", (10, [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(7,9),(9,6),(6,8),(8,5),(0,5),(1,6),(2,7),(3,8),(4,9)])),
          ("J5", flower(5)), ("J7", flower(7)), ("Blanusa-1", blanusa1())]
total = 0; fails = 0
for name, (nv, edges) in graphs:
    results = {}
    for trial in range(40):  # 40 independent random flows each
        r = cdc_once(nv, edges, rng)
        results[r] = results.get(r, 0) + 1
        total += 1
        if r != "OK": fails += 1
    print(f"  {name:10s}: {results}")
for k in range(30):  # 30 random cubic bridgeless graphs, one flow each
    nv, edges = random_cubic_bridgeless(rng.choice([12, 16, 20, 24]), rng)
    r = cdc_once(nv, edges, rng)
    total += 1
    if r != "OK": fails += 1; print("  random cubic FAIL:", r, nv, edges)
print(f"random cubic (30 graphs): all OK" if fails == 0 else "FAILURES PRESENT")
print(f"TOTAL: {total} runs, {fails} failures")
