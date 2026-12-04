# Quantitative margin for Theorem M: re-run the B&B of BOTH src verifiers (imported unchanged) with the
# acceptance threshold T (default 1492/1000) instead of 3/2. A pass certifies 12 E h(X) <= R < T in the
# middle regime. Usage: margin_M.py {main|indep} i N [T_num T_den]
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
which, i, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
T = Fr(int(sys.argv[4]), int(sys.argv[5])) if len(sys.argv) > 5 else Fr(1492, 1000)

if which == "main":
    import verify_M as V
    def verify_vector(n, maxdepth=40):          # copy of V.verify_vector with 3/2 -> T in the ACCEPT test only
        mlo = [n[j]*V.LO2[j] for j in range(V.NC)]
        mhi = [min(n[j]*V.HI2[j], Fr(4)) for j in range(V.NC)]
        if n[3] >= 4: mhi[3] = min(mhi[3], V.TOP4)
        stack = [(mlo, mhi, 0)]; nb = 0; worst = None
        while stack:
            lo_, hi_, d = stack.pop()
            if not V.feasible(n, lo_, hi_): continue          # regime constraint beta >= 3/2 (unchanged)
            nb += 1
            v = V.R_upper(n, lo_, hi_)
            if v < T:
                worst = v if worst is None else max(worst, v); continue
            if d >= maxdepth: return False, (lo_, hi_, float(v)), nb
            j = max(range(V.NC), key=lambda q: hi_[q] - lo_[q])
            mid = V.dn((lo_[j] + hi_[j])/2)
            l1 = list(lo_); h1 = list(hi_); h1[j] = mid
            l2 = list(lo_); l2[j] = mid
            stack.append((l1, h1, d+1)); stack.append((l2, list(hi_), d+1))
        return True, worst, nb
    vecs = V.count_vectors()
else:
    import check_M_indep as V
    def verify_vector(n, maxdepth=60):          # copy of V.check_vec with 3/2 -> T in the ACCEPT test only
        lo2 = [e*e for e in V.EDGES[:4]]; hi2 = [e*e for e in V.EDGES[1:]]
        box = [(n[j]*lo2[j], min(n[j]*hi2[j], Fr(4))) for j in range(4)]
        if n[3] == 4: box[3] = (box[3][0], min(box[3][1], Fr(23, 6)))
        occ = [j for j in range(4) if n[j]]
        stack = [(box, 0)]; nb = 0; worst = Fr(0)
        while stack:
            b, d = stack.pop()
            if sum(b[j][0] for j in range(4)) > 4: continue
            if sum(b[j][1] for j in (1, 2, 3)) < Fr(3, 2): continue   # regime constraint (unchanged)
            nb += 1
            v = V.Rup(n, [(V.ivq(x).a, V.ivq(y).b) for x, y in b])
            if v is not None:
                vf = V.to_fr(v)
                if vf < T:
                    worst = max(worst, vf); continue
            if d >= maxdepth: return False, b, nb
            j = max(occ, key=lambda q: b[q][1] - b[q][0])
            mid = (b[j][0] + b[j][1])/2
            b1 = list(b); b1[j] = (b[j][0], mid); b2 = list(b); b2[j] = (mid, b[j][1])
            stack += [(b1, d+1), (b2, d+1)]
        return True, worst, nb
    vecs = V.vectors()

assert len(vecs) == 1295
ok = True; tot = 0; gw = Fr(0)
for idx, n in enumerate(vecs):
    if idx % N != i: continue
    r, w, nb = verify_vector(n); tot += nb
    if not r: ok = False; print("FAIL", n, w, flush=True)
    elif w is not None: gw = max(gw, w)
print(which, "T =", T, "chunk", i, "of", N, "ok" if ok else "FAILED", "boxes", tot, "max box bound", float(gw), flush=True)
sys.exit(0 if ok else 1)
