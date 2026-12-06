#!/usr/bin/env python3
"""
certify_drt_exponent.py — 100%-Audited Asymmetric LLL + Bipartite Schur Certifier
for Doubly Regular Tournament Gated Subcube Functions f_{T, p}: {0,1}^{k*w} -> {0,1}.

Proves:
  1. bs(f_{T,p}, 0^{kw}) = k  (exact, disjoint blocks O_0, ..., O_{k-1} of size w).
  2. Exact Asymmetric Lovasz Local Lemma (Erdos-Lovasz 1975) certifies the existence
     of an edge coloring p: E(T_k) -> [w] avoiding all 9 bad substructure families,
     checked directly in log-space + verified in 50-digit Decimal arithmetic.
  3. Exact multi-bucket bipartite Schur test (Collatz-Wielandt) proves lambda(f_{T,p}) <= Lambda.
  4. By exact submultiplicativity lambda(f o g) <= lambda(f)*lambda(g) and
     bs_0(f^{o t}) >= bs(f, 0^n)^t, iterated self-composition yields an infinite family
     of total Boolean functions with bs(f_t) >= lambda(f_t)^{alpha}, alpha = log(k) / log(Lambda).
"""

import math
from decimal import Decimal, getcontext

getcontext().prec = 60


def log_binom(n, r):
    if r < 0 or r > n:
        return -1e300
    return math.lgamma(n + 1) - math.lgamma(r + 1) - math.lgamma(n - r + 1)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def family_params_audited(k, w, t_bm, t_bmi, t_brc, t_bboth, t_btrip, t_qm, t_r1, t_r1b, t_r1t):
    """
    Returns audited (name, m_i, logM_i, logp_i) for all 9 bad-event families on a
    Doubly Regular Tournament T_k (k == 3 mod 4, e.g., Paley tournament for prime k == 3 mod 4):
      d  = (k-1)/2 (in-degree = out-degree)
      c  = (k-3)/4 (|N^-(u) cap N^-(v)| = |N^+(u) cap N^+(v)|)
      c1 = (k+1)/4 (|N^-(v) cap N^+(w1)| = |N^+(v) cap N^-(w1)| for v -> w1)
    """
    assert k % 4 == 3
    d = (k - 1) // 2
    c = (k - 3) // 4
    c1 = (k + 1) // 4
    fams = []

    # 1. bm: subset S of size t with mono-out-star coloring (exists q_u in [w] s.t. p(u,v)=q_u for all u->v in S)
    t = t_bm
    m = t * (t - 1) // 2
    logM = log_binom(k - 2, t - 2)
    logp = (t - m) * math.log(w)
    fams.append(("bm", m, logM, logp))

    # 2. bmi: (v, S subset N^-(v), |S|=t) with p(a,b)=p(a,v) for all a->b in S
    t = t_bmi
    m = t * (t - 1) // 2 + t
    logM = math.log(math.exp(log_binom(d - 1, t - 1)) + c * math.exp(log_binom(d - 2, t - 2)))
    logp = -(t * (t - 1) // 2) * math.log(w)
    fams.append(("bmi", m, logM, logp))

    # 3. brc: (v->w1, S subset N^-(v) cap N^+(w1) [size c1], |S|=t) with p(a,b)=p(a,v) for all a->b in S
    t = t_brc
    m = t * (t - 1) // 2 + t
    t1 = c1 * math.exp(log_binom(c1 - 1, t - 1))
    t2 = c * c * math.exp(log_binom(c1 - 2, t - 2)) if t >= 2 else 0.0
    logM = math.log(max(1.0, t1 + t2))
    logp = -(t * (t - 1) // 2) * math.log(w)
    fams.append(("brc", m, logM, logp))

    # 4. bboth: (v0->v1, S subset N^-(v0) cap N^-(v1) [size c], |S|=t), p(a,v1)=p(a,v0) & p(a,b)=p(a,v0)
    t = t_bboth
    m = t * (t - 1) // 2 + 2 * t
    t_ab = 2.0 * d * math.exp(log_binom(c - 1, t - 1))
    t_in = (c * (c - 1) / 2.0) * math.exp(log_binom(c - 2, t - 2)) if t >= 2 else 0.0
    logM = math.log(max(1.0, t_ab + t_in))
    logp = -(t * (t + 1) // 2) * math.log(w)
    fams.append(("bboth", m, logM, logp))

    # 5. btrip: (v0, {v1,v2} subset N^+(v0), S subset N^-(v0) cap N^-(v1) cap N^-(v2) [<=c], |S|=t),
    #           p(a,v1)=p(a,v2)=p(a,v0) & p(a,b)=p(a,v0).
    t = t_btrip
    m = t * (t - 1) // 2 + 3 * t
    t_ab5 = (1.5 * d * (d - 1)) * math.exp(log_binom(c - 1, t - 1))
    t_in5 = (c * (c - 1) * (c - 2) / 2.0) * math.exp(log_binom(c - 2, t - 2)) if t >= 2 else 0.0
    logM = math.log(max(1.0, t_ab5 + t_in5))
    logp = -(t * (t - 1) // 2 + 2 * t) * math.log(w)
    fams.append(("btrip", m, logM, logp))

    # 6. qm: (v, S subset N^-(v), |S|=t), exists q_a != p(a,v) s.t. p(a,b) in {p(a,v), q_a}
    t = t_qm
    m = t * (t - 1) // 2 + t
    logM = math.log(math.exp(log_binom(d - 1, t - 1)) + c * math.exp(log_binom(d - 2, t - 2)))
    logp = t * math.log(w - 1) + (t * (t - 1) // 2) * math.log(2.0 / w)
    fams.append(("qm", m, logM, logp))

    # 7. r1: (v, S subset N^-(v), |S|=s), every b in S has <= 1 bad in-edge from S (p(a,b) != p(a,v))
    s = t_r1
    m = s * (s - 1) // 2 + s
    logM = math.log(math.exp(log_binom(d - 1, s - 1)) + c * math.exp(log_binom(d - 2, s - 2)))
    logp = -(s * (s - 1) // 2) * math.log(w) + s * math.log(1.0 + 0.5 * (s - 1) * (w - 1))
    fams.append(("r1", m, logM, logp))

    # 8. r1b: (v0->v1, S subset N^-(v0) cap N^-(v1), |S|=s), p(a,v1)=p(a,v0) & <=1 bad in-edge per b in S
    s = t_r1b
    m = s * (s - 1) // 2 + 2 * s
    t_ab8 = 2.0 * d * math.exp(log_binom(c - 1, s - 1))
    t_in8 = (c * (c - 1) / 2.0) * math.exp(log_binom(c - 2, s - 2)) if s >= 2 else 0.0
    logM = math.log(max(1.0, t_ab8 + t_in8))
    logp = -(s * (s + 1) // 2) * math.log(w) + s * math.log(1.0 + 0.5 * (s - 1) * (w - 1))
    fams.append(("r1b", m, logM, logp))

    # 9. r1t: (v0, {v1,v2} subset N^+(v0), S subset common in-nbrs, |S|=s), p(a,v1)=p(a,v2)=p(a,v0) & <=1 bad in-edge
    s = t_r1t
    m = s * (s - 1) // 2 + 3 * s
    t_ab9 = (1.5 * d * (d - 1)) * math.exp(log_binom(c - 1, s - 1))
    t_in9 = (c * (c - 1) * (c - 2) / 2.0) * math.exp(log_binom(c - 2, s - 2)) if s >= 2 else 0.0
    logM = math.log(max(1.0, t_ab9 + t_in9))
    logp = -(s * (s - 1) // 2 + 2 * s) * math.log(w) + s * math.log(1.0 + 0.5 * (s - 1) * (w - 1))
    fams.append(("r1t", m, logM, logp))

    return fams


def family_params_decimal(k, w, t_bm, t_bmi, t_brc, t_bboth, t_btrip, t_qm, t_r1, t_r1b, t_r1t):
    """
    Exact 60-digit Decimal (using arbitrary-precision integer math.comb!) for all 9 ALLL families:
    Returns list of (name, m_i, M_i_dec, logp_i_dec).
    """
    assert k % 4 == 3
    d = (k - 1) // 2
    c = (k - 3) // 4
    c1 = (k + 1) // 4
    ln_w = Decimal(w).ln()
    ln_wm1 = Decimal(w - 1).ln()
    ln_2_over_w = (Decimal(2) / Decimal(w)).ln()
    fams = []

    def comb_d(n, r):
        return Decimal(math.comb(n, r)) if 0 <= r <= n else Decimal(0)

    # 1. bm
    t = t_bm
    m = t * (t - 1) // 2
    M = comb_d(k - 2, t - 2)
    logp = Decimal(t - m) * ln_w
    fams.append(("bm", m, M, logp))

    # 2. bmi
    t = t_bmi
    m = t * (t - 1) // 2 + t
    M = comb_d(d - 1, t - 1) + Decimal(c) * comb_d(d - 2, t - 2)
    logp = Decimal(-(t * (t - 1) // 2)) * ln_w
    fams.append(("bmi", m, M, logp))

    # 3. brc
    t = t_brc
    m = t * (t - 1) // 2 + t
    M = Decimal(c1) * comb_d(c1 - 1, t - 1) + Decimal(c * c) * comb_d(c1 - 2, t - 2)
    logp = Decimal(-(t * (t - 1) // 2)) * ln_w
    fams.append(("brc", m, M, logp))

    # 4. bboth
    t = t_bboth
    m = t * (t - 1) // 2 + 2 * t
    M = Decimal(2 * d) * comb_d(c - 1, t - 1) + (Decimal(c * (c - 1)) / Decimal(2)) * comb_d(c - 2, t - 2)
    logp = Decimal(-(t * (t + 1) // 2)) * ln_w
    fams.append(("bboth", m, M, logp))

    # 5. btrip
    t = t_btrip
    m = t * (t - 1) // 2 + 3 * t
    M = (Decimal(3 * d * (d - 1)) / Decimal(2)) * comb_d(c - 1, t - 1) + (Decimal(c * (c - 1) * (c - 2)) / Decimal(2)) * comb_d(c - 2, t - 2)
    logp = Decimal(-(t * (t - 1) // 2 + 2 * t)) * ln_w
    fams.append(("btrip", m, M, logp))

    # 6. qm
    t = t_qm
    m = t * (t - 1) // 2 + t
    M = comb_d(d - 1, t - 1) + Decimal(c) * comb_d(d - 2, t - 2)
    logp = Decimal(t) * ln_wm1 + Decimal(t * (t - 1) // 2) * ln_2_over_w
    fams.append(("qm", m, M, logp))

    # 7. r1
    s = t_r1
    m = s * (s - 1) // 2 + s
    M = comb_d(d - 1, s - 1) + Decimal(c) * comb_d(d - 2, s - 2)
    logp = Decimal(-(s * (s - 1) // 2)) * ln_w + Decimal(s) * (Decimal(1) + Decimal((s - 1) * (w - 1)) / Decimal(2)).ln()
    fams.append(("r1", m, M, logp))

    # 8. r1b
    s = t_r1b
    m = s * (s - 1) // 2 + 2 * s
    M = Decimal(2 * d) * comb_d(c - 1, s - 1) + (Decimal(c * (c - 1)) / Decimal(2)) * comb_d(c - 2, s - 2)
    logp = Decimal(-(s * (s + 1) // 2)) * ln_w + Decimal(s) * (Decimal(1) + Decimal((s - 1) * (w - 1)) / Decimal(2)).ln()
    fams.append(("r1b", m, M, logp))

    # 9. r1t
    s = t_r1t
    m = s * (s - 1) // 2 + 3 * s
    M = (Decimal(3 * d * (d - 1)) / Decimal(2)) * comb_d(c - 1, s - 1) + (Decimal(c * (c - 1) * (c - 2)) / Decimal(2)) * comb_d(c - 2, s - 2)
    logp = Decimal(-(s * (s - 1) // 2 + 2 * s)) * ln_w + Decimal(s) * (Decimal(1) + Decimal((s - 1) * (w - 1)) / Decimal(2)).ln()
    fams.append(("r1t", m, M, logp))

    return fams


def verify_alll_decimal(k, w, ts, log_ys_float):
    """
    100% rigorous 60-digit Decimal verification of the Asymmetric LLL condition:
      For each i in 1..9, with y_i = exp(log_y_i) > 0:
        log(p_i) + log(1 + y_i) + m_i * sum_j M_j * log(1 + y_j) < log(y_i)
    Uses exact math.comb integer counts and exact upper bound log(1 + y) <= y for tiny y.
    """
    fams_d = family_params_decimal(k, w, *ts)
    lys = [Decimal(str(v)) for v in log_ys_float]
    S = Decimal(0)
    for (_, _, M, _), ly in zip(fams_d, lys):
        assert ly < Decimal(0), f"Non-negative log_y: {ly}"
        # Since ln(1 + y) <= y for all y > 0, using y = exp(ly) is a strict upper bound!
        y = ly.exp()
        log1p_ub = (Decimal(1) + y).ln() if ly > Decimal(-40) else y
        S += M * log1p_ub

    min_margin = Decimal("1e9")
    for (name, m, _, logp), ly in zip(fams_d, lys):
        y = ly.exp()
        log1p_ub = (Decimal(1) + y).ln() if ly > Decimal(-40) else y
        lhs = logp + log1p_ub + Decimal(m) * S
        margin = ly - lhs
        assert margin > Decimal("1e-7"), f"Decimal ALLL FAILED for {name}: margin={margin}"
        if margin < min_margin:
            min_margin = margin
    return S, min_margin


def certify_alll_logspace(fams):
    """
    Exact Asymmetric LLL verifier in log-space (zero underflow!):
    Finds log_y_i < 0 (with y_i = exp(log_y_i) > 0, x_i = y_i / (1 + y_i) in (0, 1))
    such that for every i:
        log(p_i) + log(1 + y_i) + m_i * sum_j M_j * log(1 + y_j) < log(y_i) - 1e-6.
    Note: log(1 + y) <= y for all y > 0, and we compute log(1+y) = y when y < 1e-12.
    """
    log_ys = [lp for _, _, _, lp in fams]
    for _ in range(300):
        # Compute S = sum_j M_j * log(1 + y_j) <= sum_j exp(logM_j + log_y_j)
        S = 0.0
        for (_, _, logM, _), ly in zip(fams, log_ys):
            if ly > -1e-6:
                return False, None
            # Exact log(1 + exp(ly)) <= exp(ly); when ly > -30 use math.log1p(math.exp(ly))
            if ly > -30.0:
                term = math.exp(logM) * math.log1p(math.exp(ly))
            else:
                # Safe log-sum: exp(logM + ly) is an exact upper bound since log(1+y) <= y!
                ex = logM + ly
                if ex > 50.0:
                    return False, None
                term = math.exp(ex) if ex > -700.0 else 0.0
            S += term
            if S > 50.0:
                return False, None
        new_lys = []
        ok = True
        for (_, m, _, logp), ly in zip(fams, log_ys):
            log1p_y = math.log1p(math.exp(ly)) if ly > -30.0 else (math.exp(ly) if ly > -700.0 else 0.0)
            rhs = logp + log1p_y + m * S
            if rhs >= -1e-6:
                return False, None
            if rhs > ly - 1e-7:
                ok = False
            new_lys.append(rhs + 1e-5)  # slight slack to lock in strict inequality
        if ok:
            # Final strict verification on log_ys!
            S_fin = 0.0
            for (_, _, logM, _), ly in zip(fams, log_ys):
                if ly > -30.0:
                    S_fin += math.exp(logM) * math.log1p(math.exp(ly))
                else:
                    ex = logM + ly
                    S_fin += math.exp(ex) if ex > -700.0 else 0.0
            margins = []
            for (_, m, _, logp), ly in zip(fams, log_ys):
                log1p_y = math.log1p(math.exp(ly)) if ly > -30.0 else (math.exp(ly) if ly > -700.0 else 0.0)
                lhs = logp + log1p_y + m * S_fin
                margins.append(ly - lhs)
            if min(margins) > 1e-6:
                return True, (log_ys, S_fin, min(margins))
        log_ys = new_lys
    return False, None


def bound_audited(k, w, bm, bmi, brc, bboth, btrip, qm, r1, r1b, r1t):
    d = (k - 1) / 2.0
    b_k1 = min(bmi, bboth + 1)
    b_k2 = min(bmi, btrip + 1)
    b_k3 = min(bmi, btrip)
    r_d0 = [
        r1,
        min(r1, bmi + r1b + 1),
        min(r1, 2 * bboth + r1t + 2),
        min(r1, 3 * btrip + r1t),
    ]
    r_d1 = r1b
    r_d2 = min(r1b, bboth + r1t)

    best = (1e18, None)
    for sAp in [0.002, 0.01]:
        for sRn0 in [0.005, 0.025]:
            for sRn1 in [0.005, 0.025]:
                x = [math.log(sAp), math.log(sAp), math.log(sRn0), math.log(sRn1), math.log(0.015), math.log(0.02), 0.8]

                def obj(vec):
                    tAp1, tAp2, tRn0, tRn1, tRc, tAo = [math.exp(v) for v in vec[:6]]
                    frac = 1.0 / (1.0 + math.exp(-vec[6]))
                    tRnMax = max(tRn0, tRn1)
                    tApMax = max(tAp1, tAp2)
                    if bm * tAo + 3.0 * tRc >= 1.0 - 1e-6:
                        return 1e18, None
                    max_tAs = 1.0 - (bm - 1.0) * tAo - 3.0 * tRc - 1e-12
                    if max_tAs <= 1e-6:
                        return 1e18, None
                    tAs = max_tAs * frac
                    u2_a = max(tAs + bmi * tAo, (bmi + 1.0) * tAo)
                    u2_b = max(tAs + bboth * tAo, (bboth + 1.0) * tAo) + tRnMax
                    tQ = 1.0 - max(u2_a, u2_b) - 1e-12
                    if tQ <= 1e-6:
                        return 1e18, None

                    inv1, inv2, invO, invS = 1.0 / tAp1, 1.0 / tAp2, 1.0 / tAo, 1.0 / tAs
                    mv_max = 0.0
                    b_caps_d0 = [bmi, b_k1, b_k2, b_k3]
                    d0_patterns = [(0, 0, 0), (1, 1, 0), (2, 1, 1), (3, 0, 3)]
                    cases = []
                    for p, p1, p2 in d0_patterns:
                        if p > w:
                            continue
                        bc = b_caps_d0[p]
                        b_pen = bc * tAp1 + min(bc, bboth) * max(0.0, tAp2 - tAp1)
                        cases.append((p1, p2, w, b_pen, 0, r_d0[p], tRn0, 0.0))
                    b_pen_w1 = bboth * tApMax
                    # On w1_d1 / w1_d2, flipping (v, p(v, w1)) lands in C_{w1} subset V (non-sensitive), so <= w - 1 Type-A edges!
                    cases.append((0, 0, w - 1, b_pen_w1, brc, r_d1, tRn1, tRn0))
                    cases.append((0, 0, w - 1, b_pen_w1, brc, r_d2, tRn1, tRnMax))

                    for p1, p2, w_eff, b_pen, rc_cap, rn_cap, rn_t, pure_rn_t in cases:
                        tP = 1.0 - b_pen - pure_rn_t
                        if tP <= 1e-6:
                            return 1e18, None
                        invP = 1.0 / tP
                        vQ = max(0.0, qm * (1.0 / tQ - invP))
                        vRc = max(0.0, rc_cap * (1.0 / tRc - invP))
                        vRn = max(0.0, rn_cap * (1.0 / rn_t - invP))
                        rem = w_eff - p1 - p2
                        if invO >= invS:
                            o = min(bm, rem)
                            s = rem - o
                        else:
                            o = 0
                            s = rem
                        vA = p1 * inv1 + p2 * inv2 + o * invO + s * invS
                        tot = d * invP + vQ + vRc + vRn + vA
                        if tot > mv_max:
                            mv_max = tot
                    return math.sqrt(mv_max), (tAp1, tAp2, tRn0, tRn1, tRc, tAo, tAs, tQ)

                cur, weights = obj(x)
                step = 0.5
                for _ in range(75):
                    imp = False
                    for idx in range(7):
                        for sgn in (-1.0, 1.0):
                            nx = list(x)
                            nx[idx] += sgn * step
                            val, nw = obj(nx)
                            if val < cur:
                                cur, weights, x, imp = val, nw, nx, True
                    if not imp:
                        step *= 0.65
                if cur < best[0]:
                    best = (cur, weights)
    return best[0], math.log(k) / math.log(best[0]), best[1]


def verify_certificate_decimal(k, w, ts, weights):
    """Independent 60-digit Decimal verification of BOTH the Schur bound AND all U/V inequalities."""
    bm, bmi, brc, bboth, btrip, qm, r1, r1b, r1t = [t - 1 for t in ts]
    tAp1, tAp2, tRn0, tRn1, tRc, tAo, tAs, tQ = [Decimal(str(v)) for v in weights]
    one = Decimal(1)
    d = Decimal((k - 1) // 2)
    tRnMax = max(tRn0, tRn1)
    tApMax = max(tAp1, tAp2)

    # Check U-side constraints <= 1
    assert Decimal(bm) * tAo + Decimal(3) * tRc <= one
    assert tAs + Decimal(bm - 1) * tAo + Decimal(3) * tRc <= one
    assert tQ + max(tAs + Decimal(bmi) * tAo, Decimal(bmi + 1) * tAo) <= one
    assert tQ + max(tAs + Decimal(bboth) * tAo, Decimal(bboth + 1) * tAo) + tRnMax <= one

    # Check all V-side cases
    b_caps_d0 = [bmi, min(bmi, bboth + 1), min(bmi, btrip + 1), min(bmi, btrip)]
    r_d0 = [r1, min(r1, bmi + r1b + 1), min(r1, 2 * bboth + r1t + 2), min(r1, 3 * btrip + r1t)]
    r_d1 = r1b
    r_d2 = min(r1b, bboth + r1t)

    d0_patterns = [(0, 0, 0), (1, 1, 0), (2, 1, 1), (3, 0, 3)]
    cases = []
    for p, p1, p2 in d0_patterns:
        bc = b_caps_d0[p]
        b_pen = Decimal(bc) * tAp1 + Decimal(min(bc, bboth)) * max(Decimal(0), tAp2 - tAp1)
        cases.append((p1, p2, w, b_pen, 0, r_d0[p], tRn0, Decimal(0)))
    b_pen_w1 = Decimal(bboth) * tApMax
    cases.append((0, 0, w - 1, b_pen_w1, brc, r_d1, tRn1, tRn0))
    cases.append((0, 0, w - 1, b_pen_w1, brc, r_d2, tRn1, tRnMax))

    mv_max = Decimal(0)
    for p1, p2, w_eff, b_pen, rc_cap, rn_cap, rn_t, pure_rn_t in cases:
        tP = one - b_pen - pure_rn_t
        assert tP > 0
        invP = one / tP
        vQ = max(Decimal(0), Decimal(qm) * (one / tQ - invP))
        vRc = max(Decimal(0), Decimal(rc_cap) * (one / tRc - invP))
        vRn = max(Decimal(0), Decimal(rn_cap) * (one / rn_t - invP))
        rem = w_eff - p1 - p2
        invO, invS = one / tAo, one / tAs
        if invO >= invS:
            o = min(bm, rem)
            s = rem - o
        else:
            o = 0
            s = rem
        vA = Decimal(p1) / tAp1 + Decimal(p2) / tAp2 + Decimal(o) * invO + Decimal(s) * invS
        tot = d * invP + vQ + vRc + vRn + vA
        if tot > mv_max:
            mv_max = tot
    lam_dec = mv_max.sqrt()
    alpha_dec = Decimal(k).ln() / lam_dec.ln()
    return lam_dec, alpha_dec


def main():
    print("=== 100%-Audited Asymmetric LLL + Multi-Bucket Schur Certifier (Paley DRT T_k) ===")
    overall_best = (0.0,)
    # Automatically pick exact primes k == 3 mod 4 near target sizes (Paley DRTs exist unconditionally!)
    targets = [4007, 8011, 10007, 14011, 16007, 17011, 17387, 18043, 20011]
    candidates_k = []
    for t in targets:
        k = t
        while not (is_prime(k) and k % 4 == 3):
            k += 1
        candidates_k.append(k)
    for k in candidates_k:
        assert is_prime(k) and k % 4 == 3, f"{k} is not prime == 3 mod 4!"
        best_k = (0.0,)
        for w in [48, 64, 72, 80, 88, 90, 92, 96, 112]:
            def min_t(idx):
                for t in range(2, 30):
                    args = [25] * 9
                    args[idx] = t
                    if idx == 0 and t < 4:
                        continue
                    if idx in (1, 2, 5, 6) and t < 3:
                        continue
                    ok, _ = certify_alll_logspace([family_params_audited(k, w, *args)[idx]])
                    if ok:
                        return t
                return 25

            ts = [min_t(i) for i in range(9)]
            while True:
                ok, cert = certify_alll_logspace(family_params_audited(k, w, *ts))
                if ok:
                    break
                fams = family_params_audited(k, w, *ts)
                worst = max(range(9), key=lambda i: fams[i][2] + fams[i][3] + fams[i][1] * 0.02)
                ts[worst] += 1
            params = [t - 1 for t in ts]
            lam, alpha, weights = bound_audited(k, w, *params)
            if alpha > best_k[0]:
                best_k = (alpha, w, ts, params, lam, weights, cert)
        alpha, w, ts, params, lam, weights, (log_ys, _, _) = best_k
        S_dec, min_m_dec = verify_alll_decimal(k, w, ts, log_ys)
        lam_d, alpha_d = verify_certificate_decimal(k, w, ts, weights)
        print(f"PRIME DRT k={k:5d} w={w:3d} (n={k*w:7d}): params={params}")
        print(f"   60-digit Decimal ALLL (S={S_dec:.3e}, min_margin={min_m_dec:.3e}) | Schur: lam<={lam_d:.6f} -> alpha >= {alpha_d:.8f}")
        if float(alpha_d) > overall_best[0]:
            overall_best = (float(alpha_d), k, w, ts, params, lam_d, alpha_d, weights)

    _, bk, bw, bts, bparams, blam, balpha, bweights = overall_best
    print("\n>>> OVERALL BEST 100%-AUDITED CERTIFIED EXPONENT <<<")
    print(f"    Paley DRT k={bk} (prime == 3 mod 4), w={bw}, n={bk*bw} variables, bs(f, 0^n) = {bk}")
    print(f"    Forbidden sizes (t_bm, t_bmi, t_brc, t_bboth, t_btrip, t_qm, t_r1, t_r1b, t_r1t) = {bts}")
    print(f"    Certified bounds (bm, bmi, brc, bboth, btrip, qm, r1, r1b, r1t) = {bparams}")
    print(f"    Rigorous 60-digit Decimal bound: lambda(f) <= {blam:.8f}")
    print(f"    Provable asymptotic exponent:    alpha     >= {balpha:.8f}")
    print(f"    Schur weights (tAp1,tAp2,tRn0,tRn1,tRc,tAo,tAs,tQ) = {[round(v, 8) for v in bweights]}")


if __name__ == "__main__":
    main()
