"""Independent standard-library check of thin-example.json. Run with Python 3.9+."""
import itertools
import json
from collections import Counter
from pathlib import Path

def require(ok, why):
    if not ok:
        raise ValueError(why)

def check():
    data = json.loads(Path(__file__).with_name("thin-example.json").read_text(encoding="utf-8"))
    require(data["orders"] == [3, 5, 2], "Wrong box")
    A, B, C = data["orders"]
    vertices = set(itertools.product(range(A), range(B), range(C)))
    adj = {v: {u for u in vertices if sum(abs(i-j) for i, j in zip(v,u)) == 1}
           for v in vertices}
    darts = {(v,u) for v in vertices for u in adj[v]}
    faces = [list(map(tuple, f)) for f in data["faces"]]
    nxt = {v: {} for v in vertices}
    for w in faces:
        require(len(w) >= 4 and len(w)%2 == 0, "Invalid length")
        for i, v in enumerate(w):
            require(len(v) == 3 and all(type(a) is int for a in v) and v in vertices, "Wrong vertex")
            p, q = w[i-1], w[(i+1)%len(w)]
            require(p in adj[v] and q in adj[v] and p != q, "Invalid corner")
            require(p not in nxt[v], "Repeated dart")
            nxt[v][p] = q
    for v, perm in nxt.items():
        require(set(perm) == set(perm.values()) == adj[v], "Not a local permutation")
        u = first = min(adj[v])
        visited = set()
        while u not in visited:
            visited.add(u)
            u = perm[u]
        require(u == first and visited == adj[v], "Rotation has multiple cycles")
    def canon(w):
        return min(tuple(w[i:] + w[:i]) for i in range(len(w)))
    unused = set(darts)
    recovered = []
    while unused:
        p, v = start = min(unused)
        w = []
        while (p,v) in unused:
            unused.remove((p,v))
            w.append(v)
            p, v = v, nxt[v][p]
        require((p,v) == start, "Orbit does not close")
        recovered.append(w)
    require(Counter(map(canon, recovered)) == Counter(map(canon, faces)), "Faces differ")
    V, E, F = len(vertices), len(darts)//2, len(recovered)
    sizes = Counter(map(len, recovered))
    require((V,E,F) == (30,59,27) and sizes == {4:24,6:1,8:2}, "Bad census")
    g, rem = divmod(2-V+E-F, 2)
    require(rem == 0 and g == data["genus"] == 2, "Wrong genus")
    # For these odd, odd, even orders the claimed minimum is (A-1)(B-1)(C-1)/4.
    require(4*g == (A-1)*(B-1)*(C-1), "Genus does not match the sharp formula")
    H = A*B*C - A*B - A*C - B*C
    D = sum(len(w)-4 for w in recovered)
    require(D == data["excess"] == 8*g-8-2*H == 10, "Wrong excess")
    print(f"PASS  {V} vertices, {E} edges, {2*E} darts, {F} faces, genus {g}")
    print("Lengths and counts", dict(sorted(sizes.items())))
    # Cap z. Count visits separately. The JSON lists the column, then the three rows on each cap.
    counts = []
    for z in range(C):
        for axis, label, length in [(0,"col",A),(1,"row",B)]:
            for t in range(1,length-1):
                hits = [sum(w[i-1][2] == v[2] == w[(i+1)%len(w)][2] == z
                            and v[axis] == t for i,v in enumerate(w)) for w in faces]
                odd = [j for j,h in enumerate(hits) if h%2]
                require(sum(hits) == (3*A-2 if axis == 1 else 3*B-2), "Wrong total")
                print(f"z={z} {label} {t}  visits={sum(hits)}  odd faces (0-based)={odd}")
                counts.append(len(odd))
    M = 2*(B-2)+2*(A-2)+2*max(0,C-4)
    require(M == data["required_count"] == len(counts) == 8, "Wrong line count")
    require(counts == data["odd_faces_per_required_line"] and sum(counts) == data["sum_odd"] == 12,
            "Wrong incidences")
    lhs = sum(k-1 for k in counts)
    require(lhs == 4 and D-M == 2 and lhs > D-M, "No counterexample")
    print(f"PASS  sum(k-1)={lhs} > D*-M={D-M}. Extension of the first inequality to C=2 fails.")
    print("This example does not refute the separate numerical bound 6 or the genus formula.")

if __name__ == "__main__":
    check()
