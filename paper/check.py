"""Independent finite checks for the definitions and the deterministic argument.

Standard library only. These tests check modelling and exact arithmetic
at small scales. The asymptotic statements are in the Lean project.
"""
from itertools import product
from math import comb
from pathlib import Path
from sys import argv

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def T(x):
    return (3*x+1)//2 if x & 1 else x//2


def trajectory(x, k):
    odds = 0
    for _ in range(k):
        odds += x & 1
        x = T(x)
    return x, odds


def inverse(t, k):
    leaves = {t}
    for _ in range(k):
        nxt = set()
        count = 0
        for y in leaves:
            nxt.add(2*y)
            count += 1
            if (2*y-1) % 3 == 0:
                nxt.add((2*y-1)//3)
                count += 1
        assert len(nxt) == count
        leaves = nxt
    return leaves


def integers(out):
    out.append("k roots n_min n_max full_max sum_pruned")
    full, kept = [1]*3, [0, 1, 1]
    cases = 0
    for k in range(12):
        modulus = 3**(k+1)
        sizes = [kept[y] for y in range(modulus) if y % 3]
        assert min(sizes) > 0 and sum(sizes) == 2 * 4**k
        assert sum(full) == 3 * 4**k
        assert all(full[y] == 1 and kept[y] == 0 for y in range(0,modulus,3))
        assert all(kept[y] <= full[y] for y in range(modulus))
        out.append(f"{k} {len(sizes)} {min(sizes)} {max(sizes)} {max(full)} {sum(sizes)}")
        for t in list(range(-18, 19)) + [2**61-1, -(2**61-1)]:
            leaves = inverse(t, k)
            assert len(leaves) == full[t % modulus]
            assert sum(1 for x in leaves if x % 3) == kept[t % modulus]
            if -18 <= t <= 18 and k <= 8:
                B = (2**k)*abs(t)
                direct = {x for x in range(-B, B+1) if trajectory(x,k)[0] == t}
                assert leaves == direct
            for h in (-2, 1):
                shifted = {x + 2**k * 3**(k+1-trajectory(x,k)[1]) * h for x in leaves}
                assert shifted == inverse(t + h*modulus, k)
            cases += 1
        if k == 11:
            break
        def advance(prev):
            return [prev[(2*y) % modulus] +
                    (prev[((2*y-1)//3) % modulus] if y % 3 == 2 else 0)
                    for y in range(3*modulus)]
        full, kept = advance(full), advance(kept)
    out.append(f"direct and periodic inverse tree checks {cases}")


def powers(out):
    cases = 0
    for M in range(2,5):
        marginals = [p for p in product(range(4),repeat=M) if sum(p)]
        for R in range(1,5):
            p = 2*R*R
            for rows, cols in product(marginals,repeat=2):
                # Clear the sole denominator R in the one-step bound.
                lhs = M * (sum(rows)*sum(cols))**p * R
                rhs = 2 * M**(2*p) * sum((R if i == j else 1) * (x*y)**p
                                          for i,x in enumerate(rows) for j,y in enumerate(cols))
                assert lhs <= rhs
                cases += 1
    out.append(f"integer partition inequalities {cases}")


def clear(v):
    C, size = 0, 1
    for e in v:
        C = (C << e) + size
        size *= 3
    return C


def back(t, v):
    for e in v:
        t, rem = divmod((t << e)-1, 3)
        assert rem == 0 and t & 1
    return t


def packets(out):
    # Below threshold to exercise many different corrections in a small space.
    a = 2
    d = 2*a+2
    M = 3**d
    E = 2*M
    choices = [(i, 4*a-i) for i in range(1,4*a)]
    inputs = list(product(choices, repeat=2))
    repairs = {(pow(2,8*a+6,M)*((pow(4,-u,3*M)-1)//3))%M:u for u in range(M)}
    assert len(repairs) == M and repairs[0] == 0
    out.append("target recovered_inputs diagonal_packets corrected_packets")
    for t in (1, 4, -2, -17):
        assert t % 3 == 1
        recovered = set()
        labels = {}
        hist = [0,0]
        for x,y in product(inputs,repeat=2):
            z = t
            word = ()
            schedule = ()
            for j in range(2):
                assert z % 3 == 1
                ordinary = (2, 6) + x[j] + y[j]
                deficit = (pow(2, 4*d)*z-clear(ordinary)-M)
                digit,rem = divmod(deficit,3)
                assert rem == 0
                digit %= M
                # The four-point identity is checked on each realised rectangle.
                key = (j, schedule)
                labels.setdefault(key, {})[x,y] = digit
                u = repairs[digit]
                v = (2+2*u, 6+(E if u else 0)-2*u) + x[j] + y[j]
                assert min(v) >= 1 and sum(v) == 4*d + E*(u!=0)
                z = back(z,v)
                assert z % 3 == 1
                hist[int(u != 0)] += 1
                word += v
                schedule += (u,)
            k = 2 * (4*d+E)
            source = z << (k-sum(word))
            assert source not in recovered
            assert trajectory(source,k) == (t,2*d)
            assert source % 3
            recovered.add(source)
        for scores in labels.values():
            X,Y = next(iter(scores))
            for (x,y), z in scores.items():
                if (x,Y) in scores and (X,y) in scores:
                    assert (z+scores[X,Y]-scores[x,Y]-scores[X,y]) % M == 0
        assert len(recovered) == len(inputs)**2
        out.append(f"{t} {len(recovered)} {hist[0]} {hist[1]}")
    first = next(a for a in range(1,1000) if comb(4*a-1,a-1) > 3**(2*a+2))
    out.append(f"first a with N > 3^(2a+2) is {first}")


if __name__ == "__main__":
    lines = []
    integers(lines)
    powers(lines)
    packets(lines)
    report = "\n".join(lines)+"\n"
    expected = Path(__file__).with_name("checks.txt")
    if "--record" in argv:
        expected.write_text(report, encoding="utf-8", newline="\n")
    else:
        assert expected.read_text(encoding="utf-8") == report
    print(report, end="")
