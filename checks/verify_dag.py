"""Finite checks for the two DAG depth-reduction proofs. Python 3; stdlib only."""
from itertools import combinations, product
from fractions import Fraction


def all_preds(n):
    return product(*(tuple(p for k in range(3) for p in combinations(range(v), k))
                     for v in range(n)))


def check_graph(p, endpoint_check=False):
    n = len(p)
    q = tuple(tuple(v for v in range(n) if u in p[v]) for u in range(n))
    arcs = tuple((u, v) for v in range(n) for u in p[v])
    T = sum(abs(len(k) - 2) for k in q)
    D = 2 * n - len(arcs)
    short = first_two = final = restored_zero = 0
    for c in product((0, 1), repeat=n):
        A = {v for v in range(n) if c[v] and any(not c[u] for u in p[v])}
        blue_count = [tuple(u for u in p[v] if not c[u]) for v in range(n)]
        private = [tuple(v for v in q[u] if c[v] and blue_count[v] == (u,))
                   for u in range(n)]
        C11 = (A - {v for a in private if len(a) >= 2 for v in a}) | {
            u for u in range(n) if len(private[u]) >= 2}
        red = [tuple(v for v in q[u] if c[v]) for u in range(n)]
        B = {u for u in range(n) if not c[u] and len(red[u]) >= 2}
        R = {v for v in A if any(u not in B for u in blue_count[v])}
        restore = {u for u in B if len(q[u]) == 2 and all(v in R for v in q[u])}
        C175 = (B - restore) | R
        restored_zero += 0 in restore
        J = sum(bool(c[v] and len(blue_count[v]) == 2 and
                     all(len(red[u]) == 1 for u in blue_count[v])) for v in range(n))
        assert len(B | R) == sum(not c[u] and bool(red[u]) for u in range(n)) - J, (p,c)
        for C in (C11, C175):
            assert all(c[u] >= c[v] or u in C or v in C for u,v in arcs), (p,c)
            if endpoint_check:
                def depth(s):
                    dp = [-1] * n
                    for v in range(n):
                        if v not in s:
                            dp[v] = max([0] + [1 + dp[u] for u in p[v] if u not in s])
                    return dp
                for h in range(1, n+1):
                    S = C | {v for v, d in enumerate(depth(C)) if d >= h}
                    assert max(depth(S), default=-1) < h, (p,c,h)
        short += len(C11)
        first_two += len(B | R)
        final += len(C175)
    count = 1 << n
    assert 32*short <= count*(11*n), p
    assert 128*first_two <= count*(44*n-T-11*D), p
    assert 128*final <= count*(44*n-T-11*D-max(0,n-4*T-D)), p
    assert 512*final <= count*(175*n), p
    return Fraction(restored_zero,count)


def main():
    total = colorings = 0
    for n in range(7):
        count = 0
        for p in all_preds(n):
            check_graph(p, endpoint_check=n<=4)
            count += 1
        total += count
        colorings += count*(1<<n)
        print(f"n={n}: {count} graphs")
    distinct = ((), (), (), (0,1), (0,2), (1,), (2,))
    shared = ((), (), (0,1), (0,1))
    cross = ((), (), (0,1), (0,2), (1,2))
    hub = ((), (0,), (0,), (0,), (0,), (0,), (0,))
    assert check_graph(distinct, True) == Fraction(1,128)
    check_graph(shared, True)
    check_graph(cross, True)
    check_graph(hub, True)
    print(f"PASS {total} graphs (including empty), {colorings} graph/coloring pairs; "
          "targeted distinct-seven, shared parent, cross identity, outdegree six.")


if __name__ == '__main__':
    main()
