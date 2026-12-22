"""Independent exact checks of the paired block table and the incidence count.
No decision or hardness conclusion depends on these small examples."""
from itertools import combinations


def require(test, message):
    if not test:
        raise ValueError(message)


def paired(missing):
    # A directed graph is a list of sets of missing neighbors.
    rows = {}

    def edge(x, y):
        require(x != y, "loop")
        rows.setdefault(x, set()).add(y)
        rows.setdefault(y, set()).add(x)

    for i, neighbors in enumerate(missing):
        require(i not in neighbors and set(neighbors) <= set(range(len(missing))),
                "illegal directed input")
        for j in neighbors:
            edge((i, "U"), (j, "B"))
        for x, ys in [("U", ["C", "O1", "O2"]), ("V", ["B", "C", "X1", "X2"]),
                      ("B", ["C"]), ("C", ["Y1", "Y2"]), ("Y1", ["Y2"])]:
            for y in ys:
                edge((i, x), (i, y))
        for tag in "12":
            for x, y in ("XO", "OZ", "ZX", "ZY"):
                edge((i, x + tag), (i, y + tag))
    return rows


def split(graph):
    out = {}
    pos = {}
    for u, row in graph.items():
        for j, v in enumerate(sorted(row)):
            pos[u, v] = j
        for j in range(len(row) + 1):
            for label in "MLPQ":
                out[u, j, label] = set()

    def edge(x, y):
        out[x].add(y)
        out[y].add(x)

    for u, row in graph.items():
        for j in range(len(row) + 1):
            a, b = (u, j, "P"), (u, j, "Q")
            edge(a, b)
            for v in ((u, j, "M"), (u, (j+1) % (len(row)+1), "M"), (u, j, "L")):
                edge(a, v)
                edge(b, v)
        for v in row:
            edge((u, pos[u, v], "L"), (v, pos[v, u], "L"))
    return out


def check_graph():
    for missing in ([], [set()], [{1}, set()], [{1, 2}, {0}, {0, 1}]):
        g = paired(missing)
        n, d = len(missing), sum(map(len, missing))
        require(len(g) == 12*n and sum(map(len, g.values())) == 38*n + 2*d, "paired size")
        r = split(g)
        require(len(r) == 200*n + 8*d, "split size")
        for u, row in r.items():
            require(len(row) <= 4 and u not in row, "degree or loop")
            require(all(u in r[v] for v in row), "asymmetry")
            require(any(v in r[w] for v, w in combinations(row, 2)), "uncovered vertex")
        if n == 2:
            require(max(map(len, r.values())) == 4, "missing degree-four vertex")
            print(f"Two vertices, one missing direction: {len(g)} paired and {len(r)} split vertices")
    # Also exercise the degenerate one-position cycle, before pairing.
    require(len(split({0: set()})) == 4, "single position")


def field(order):
    if order == 5:
        return (lambda a, b: (a+b) % 5), (lambda a, b: (a*b) % 5)
    require(order == 8, "unsupported example field")

    def times(a, b):
        # Polynomial basis modulo x^3 + x + 1.
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 0b1011
        return out

    return (lambda a, b: a ^ b), times


def check_matrix(order, t, eigen):
    add, mul = field(order)
    neg = lambda x: next(y for y in range(order) if add(x, y) == 0)
    inv = lambda x: next(y for y in range(order) if mul(x, y) == 1)
    scale = lambda x, A: tuple(mul(x, a) for a in A)
    minus = lambda A: scale(neg(1), A)
    plus = lambda A, B: tuple(add(a, b) for a, b in zip(A, B))
    prod = lambda A, B: tuple(add(mul(A[i], B[j]), mul(A[i+1], B[j+2]))
                              for i in (0, 2) for j in (0, 1))
    det = lambda A: add(mul(A[0], A[3]), neg(mul(A[1], A[2])))
    zero = (0, 0, 0, 0)
    one = (1, 0, 0, 1)
    K = (eigen, 1, 0, eigen)
    col, row = {}, {}

    def put(x, c, r):
        col[x], row[x] = c, r

    put("B", (one, zero, one), (one, zero, K))
    put("C", (zero, one, zero), (zero, one, zero))
    put("U", (zero, zero, one), (zero, zero, one))
    put("V", (K, zero, minus(one)), (one, zero, minus(one)))
    # A principal interfering in this request, in the first coordinate block.
    put("J", (one, zero, zero), (one, zero, zero))
    for tag, R in (("1", scale(t, one)), ("2", minus(scale(inv(t), K)))):
        diff = plus(R, minus(one))
        put("X"+tag, (one, one, one), (one, diff, K))
        put("O"+tag, (diff, minus(one), zero), (diff, minus(diff), zero))
        put("Y"+tag, (R, zero, one), (R, zero, K))
        put("Z"+tag, (K, K, minus(R)), (one, diff, minus(R)))

    def dot(x, y):
        v = zero
        for a, b in zip(row[x], col[y]):
            v = plus(v, prod(a, b))
        return v

    for x in row:
        require(det(dot(x, x)) != 0, "singular diagonal " + x)
    g = paired([{1}, set()])
    arcs = [(x, y if j == 0 else "J") for (i, x), nbr in g.items() if i == 0 for j, y in nbr]
    arcs.append(("J", "U"))
    require(len(arcs) == 40, "incorrect list size")
    for x, y in arcs:
        require(dot(x, y) == zero, "edge " + x + " to " + y)
    print(f"GF({order}): 13 nonsingular diagonal products and 40 directed zeros")


def main():
    check_graph()
    check_matrix(5, 2, 2)
    check_matrix(8, 2, 3)
    try:
        check_matrix(5, 1, 2)
    except ValueError as error:
        require(str(error) == "singular diagonal O1", "unexpected failure")
        print("Rejected t=1 at the first O block")
    else:
        raise ValueError("accepted singular arm")


if __name__ == "__main__":
    main()
