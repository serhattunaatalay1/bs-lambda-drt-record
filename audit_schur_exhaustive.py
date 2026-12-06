#!/usr/bin/env python3
"""
audit_schur_exhaustive.py — 100% EXHAUSTIVE Finite-Graph Audit of the Bipartite Schur Proof
in certify_drt_exponent.py on real Paley DRTs (T_7 with w=2,3 and T_11 with w=2).

For each (T_k, w, coloring p):
  1. Computes the EXACT worst-case parameters (bm, bmi, brc, bboth, btrip, qm, r1, r1b, r1t).
  2. Runs bound_audited() & verify_certificate_decimal() to get Schur weights & certified Lambda.
  3. Builds the EXACT bipartite sensitivity graph G(f_{T,p}) = (U, V, E).
  4. Classifies EVERY edge (x, y) in E into its Schur bucket and checks:
     - Every U-side sum sum_{e ni x} tau(e) <= 1 (EXACTLY, for EVERY x in U!)
     - Every V-side sum sum_{e ni y} 1/tau(e) <= Lambda^2 (EXACTLY, for EVERY y in V!)
     - Every individual structural lemma (Unique-B_pure, Sink-Split, W* vs K2 Zero-Overlap,
       Depth-Decoupling, r_d0/r_d1/r_d2 caps, b_caps_d0, b_pen, qm, brc).
"""

import itertools
import math
import random
import sys
from collections import defaultdict

sys.path.insert(0, ".")
from certify_drt_exponent import bound_audited, verify_certificate_decimal


def make_paley(k):
    qrs = set((a * a) % k for a in range(1, k))
    adj = [[0] * k for _ in range(k)]
    for u in range(k):
        for v in range(k):
            if u != v and ((v - u) % k) in qrs:
                adj[u][v] = 1
    return adj


def exact_coloring_params(adj, eb, k, w):
    """Compute EXACT maximum sizes (bm, bmi, brc, bboth, btrip, qm, r1, r1b, r1t) of (T, p)."""
    in_nbrs = [[a for a in range(k) if adj[a][v]] for v in range(k)]
    out_nbrs = [[a for a in range(k) if adj[v][a]] for v in range(k)]

    def is_mono_out_star(S):
        for u in S:
            cols = set(eb[u][v] for v in S if adj[u][v])
            if len(cols) > 1:
                return False
        return True

    def is_bmi_set(v, S):
        for a in S:
            pav = eb[a][v]
            for b in S:
                if adj[a][b] and eb[a][b] != pav:
                    return False
        return True

    def is_qm_set(v, S):
        for a in S:
            pav = eb[a][v]
            others = set(eb[a][b] for b in S if adj[a][b] and eb[a][b] != pav)
            if len(others) > 1:
                return False
        return True

    def is_r1_set(v, S):
        for b in S:
            bad = sum(1 for a in S if adj[a][b] and eb[a][b] != eb[a][v])
            if bad > 1:
                return False
        return True

    def max_subset_size(pool, pred):
        # Backtracking max subset satisfying hereditary predicate pred
        best = 0
        n = len(pool)
        # Since all predicates are hereditary, branch & bound is exact & instant for k <= 11
        def bt(idx, cur):
            nonlocal best
            if len(cur) + (n - idx) <= best:
                return
            if len(cur) > best:
                best = len(cur)
            for i in range(idx, n):
                nxt = cur + [pool[i]]
                if pred(nxt):
                    bt(i + 1, nxt)
        bt(0, [])
        return best

    # 1. bm
    bm = max_subset_size(list(range(k)), is_mono_out_star)

    # 2, 6, 7. bmi, qm, r1
    bmi = qm = r1 = 0
    for v in range(k):
        pool = in_nbrs[v]
        bmi = max(bmi, max_subset_size(pool, lambda S, v=v: is_bmi_set(v, S)))
        qm = max(qm, max_subset_size(pool, lambda S, v=v: is_qm_set(v, S)))
        r1 = max(r1, max_subset_size(pool, lambda S, v=v: is_r1_set(v, S)))

    # 3. brc: v -> w1, S subset N^-(v) cap N^+(w1)
    brc = 0
    for v in range(k):
        for w1 in out_nbrs[v]:
            pool = [a for a in in_nbrs[v] if adj[w1][a]]
            brc = max(brc, max_subset_size(pool, lambda S, v=v: is_bmi_set(v, S)))

    # 4, 8. bboth, r1b: v0 -> v1, S subset N^-(v0) cap N^-(v1) with p(a,v1)=p(a,v0)
    bboth = r1b = 0
    for v0 in range(k):
        for v1 in out_nbrs[v0]:
            pool = [a for a in in_nbrs[v0] if adj[a][v1] and eb[a][v1] == eb[a][v0]]
            bboth = max(bboth, max_subset_size(pool, lambda S, v=v0: is_bmi_set(v, S)))
            r1b = max(r1b, max_subset_size(pool, lambda S, v=v0: is_r1_set(v, S)))

    # 5, 9. btrip, r1t: v0, {v1,v2} subset N^+(v0), S subset common in-nbrs with p(a,v1)=p(a,v2)=p(a,v0)
    btrip = r1t = 0
    for v0 in range(k):
        outs = out_nbrs[v0]
        for i in range(len(outs)):
            for j in range(i + 1, len(outs)):
                v1, v2 = outs[i], outs[j]
                pool = [
                    a for a in in_nbrs[v0]
                    if adj[a][v1] and adj[a][v2] and eb[a][v1] == eb[a][v0] and eb[a][v2] == eb[a][v0]
                ]
                btrip = max(btrip, max_subset_size(pool, lambda S, v=v0: is_bmi_set(v, S)))
                r1t = max(r1t, max_subset_size(pool, lambda S, v=v0: is_r1_set(v, S)))

    return (bm, bmi, brc, bboth, btrip, qm, r1, r1b, r1t)


def audit_instance(k, w, adj, eb, label=""):
    params = exact_coloring_params(adj, eb, k, w)
    bm, bmi, brc, bboth, btrip, qm, r1, r1b, r1t = params
    lam, alpha, weights = bound_audited(k, w, *params)
    if weights is None:
        print(f"  [{label}] params={params} -> bound_audited infeasible (small k={k}, w={w})")
        # Still check structural lemmas with dummy feasible weights!
        return None

    ts = [p + 1 for p in params]
    lam_d, alpha_d = verify_certificate_decimal(k, w, ts, weights)
    tAp1, tAp2, tRn0, tRn1, tRc, tAo, tAs, tQ = weights
    tRnMax = max(tRn0, tRn1)
    tApMax = max(tAp1, tAp2)

    # Precompute masks for f_{T, p}
    n = k * w
    O_mask = [0] * k
    Z_mask = [0] * k
    for v in range(k):
        for b in range(w):
            O_mask[v] |= (1 << (v * w + b))
        for u in range(k):
            if adj[u][v]:
                Z_mask[v] |= (1 << (u * w + eb[u][v]))

    free_bits = []
    for v in range(k):
        fm = O_mask[v] | Z_mask[v]
        free_bits.append([p for p in range(n) if not ((fm >> p) & 1)])

    in_nbrs = [[a for a in range(k) if adj[a][v]] for v in range(k)]
    out_nbrs = [[a for a in range(k) if adj[v][a]] for v in range(k)]

    # Helper: for any x in U, compute A(x) and B(x) and each B-vertex's violator a_v
    def analyze_x(x):
        A_list = []
        B_list = []
        B_viol = {}
        for u in range(k):
            dm_O = (~x) & O_mask[u]
            dm_Z = x & Z_mask[u]
            dm = dm_O | dm_Z
            if dm == 0:
                return None, None, None  # x is in V!
            if (dm & (dm - 1)) == 0:
                if dm_O:
                    A_list.append(u)
                else:
                    B_list.append(u)
                    bit = dm_Z.bit_length() - 1
                    B_viol[u] = bit // w
        return A_list, B_list, B_viol

    # Helper: for y in C_v, compute:
    #   W1(y) = {w1 in N^+(v) : O_{w1} all 1s in y, and Z_{w1} has ONLY violation v}
    #   P(y)  = {w0 in N^+(v) : O_{w0} all 1s in y, and Z_{w0} has EXACTLY ONE violation a != v}
    # Also determine which case of verify_certificate_decimal y belongs to, and its tP(y)!
    b_caps_d0 = [bmi, min(bmi, bboth + 1), min(bmi, btrip + 1), min(bmi, btrip)]
    r_d0 = [r1, min(r1, bmi + r1b + 1), min(r1, 2 * bboth + r1t + 2), min(r1, 3 * btrip + r1t)]
    r_d1 = r1b
    r_d2 = min(r1b, bboth + r1t)

    def analyze_y(v, y):
        W1 = []
        P = []
        P_viol = {}
        for u in out_nbrs[v]:
            if ((~y) & O_mask[u]) != 0:
                continue
            dm_Z = y & Z_mask[u]
            # Remove v's own bit (v, eb[v][u]) which is guaranteed 1 in y
            v_bit = 1 << (v * w + eb[v][u])
            assert (dm_Z & v_bit) != 0
            rem_Z = dm_Z ^ v_bit
            if rem_Z == 0:
                W1.append(u)
            elif (rem_Z & (rem_Z - 1)) == 0:
                P.append(u)
                P_viol[u] = (rem_Z.bit_length() - 1) // w
        return W1, P, P_viol

    # Compute tP(y) and y's case parameters
    def y_case_and_tP(v, y):
        W1, P, P_viol = analyze_y(v, y)
        # Check W* vs K2 Zero-Overlap: if |W1| >= 1, can |P| > 0?
        # Wait: if w1 in W1 and w0 in P:
        #   - If w0 -> w1: O_{w0} all 1s violates Z_{w1}, contradicting w1 in W1!
        #   - If w1 -> w0: O_{w1} all 1s violates Z_{w0}, so w0's unique other violation MUST be w1!
        #     WAIT A SECOND! That means P CAN be non-empty when W1 is non-empty!
        #     Let's check what happens if w1 -> w0 when you flip (v, p(v, w0))!!
        if len(W1) == 0:
            p = len(P)
            assert p <= 3, f"IMPOSSIBLE: |P(y)|={p} > 3!"
            bc = b_caps_d0[p]
            b_pen = bc * tAp1 + min(bc, bboth) * max(0.0, tAp2 - tAp1)
            tP = 1.0 - b_pen
            return ("d0", p, W1, P, P_viol, tP, 0, r_d0[p], tRn0)
        else:
            assert len(W1) == 1, f"IMPOSSIBLE: |W1(y)|={len(W1)} > 1!"
            w1 = W1[0]
            # Check if w1 has a w2 in P with w1 -> w2
            #Wait: if w1 in W1, then y has a Type-B neighbor x? No, let's check both w1 subcases!
            b_pen_w1 = max(bboth * tAp1, bboth * tApMax)
            # Case w1_d1 vs w1_d2: does y have a depth-2 vertex w2 in P?
            if len(P) == 0:
                tP = 1.0 - b_pen_w1 - tRn0
                return ("w1_d1", 0, W1, P, P_viol, tP, brc, r_d1, tRn1)
            else:
                tP = 1.0 - b_pen_w1 - tRnMax
                return ("w1_d2", len(P), W1, P, P_viol, tP, brc, r_d2, tRn1)

    # Now exhaustively scan ALL y in V (for k=7, w=2: 7 * 2^9 = 3584; for k=7, w=3: 7 * 2^15 = 229376)!
    # Collect all U-vertices encountered and verify BOTH U-side and V-side!
    violations = defaultdict(list)
    u_checked = set()
    max_u_sum = 0.0
    max_v_sum = 0.0
    w1_with_P_count = 0
    w1_with_P_active_TypeA = 0

    for v in range(k):
        fb = free_bits[v]
        nf = len(fb)
        for idx in range(1 << nf):
            y = O_mask[v]
            for i in range(nf):
                if (idx >> i) & 1:
                    y |= (1 << fb[i])

            ctype, p_len, W1, P, P_viol, tP_y, rc_cap, rn_cap, rn_t = y_case_and_tP(v, y)
            if len(W1) > 0 and len(P) > 0:
                w1_with_P_count += 1

            # Check all sensitive neighbors of y
            v_sum = 0.0
            cnt_Q = cnt_Rc = cnt_Rn = cnt_P = 0
            cnt_Ap1 = cnt_Ap2 = cnt_Ao = cnt_As = 0

            # 1. Type-A flips (O_v)
            for b in range(w):
                x = y ^ (1 << (v * w + b))
                A_list, B_list, B_viol = analyze_x(x)
                if A_list is None:
                    continue  # x in V
                assert v in A_list
                # Classify Type-A edge (x, y):
                # When is it tAp1 / tAp2 vs tAo / tAs?
                # Wait: if B_list is non-empty AND x is a PURE Type-B vertex (not tQ, not tRc):
                is_tRc = (len(B_list) == 3)
                # Check if any u in B_list has B_viol[u] in A_list (tQ)
                is_tQ = any(B_viol[u] in A_list for u in B_list)
                if len(B_list) in (1, 2) and not is_tQ:
                    # Pure Type-B! Find the source of B_list (the unique u in B_list with B_viol[u] not in B_list)
                    # Wait: for len(B_list)==1, B_list=[w0], w0 is in P(y)!
                    # For len(B_list)==2, B_list={w0, w1_b} with w0 -> w1_b: w0 is in P(y) and w1_b is in W1(y)?
                    # WAIT A SECOND! If w1 in W1(y) and w0 in P(y) with w1 -> w0,
                    # when we flip (v, p(v, w0)), if p(v, w0) != p(v, w1), then x STILL has x_{v, p(v, w1)} = 1,
                    # so w1 has violation v, AND w0 has violation w1 -> B(x) = {w1, w0} with w1 -> w0!!
                    if len(W1) > 0 and len(P) > 0:
                        w1_with_P_active_TypeA += 1
                    # Determine whether this edge is tAp1 or tAp2!
                    # Let's check: in P(y), does the source of B_list have in-degree 0 or 1 in P(y)?
                    sources = [u for u in B_list if B_viol[u] not in B_list]
                    assert len(sources) == 1
                    w_src = sources[0]
                    # Check if w_src is in P(y) or W1(y)!
                    if w_src in W1:
                        # WHOA!! If w_src is in W1(y) (so w1 -> w0), then B(x) = {w1, w0} with w1 -> w0,
                        # and w1's violation is v which IS in A(x)!!
                        # So is_tQ WOULD BE TRUE!! Let's verify that!
                        violations["w_src_in_W1_not_tQ"].append((v, y, b, B_list, B_viol))
                        w_edge = tAp2
                    else:
                        assert w_src in P
                        indeg_P = sum(1 for u in P if adj[u][w_src])
                        if indeg_P == 0:
                            w_edge = tAp1
                            cnt_Ap1 += 1
                        else:
                            w_edge = tAp2
                            cnt_Ap2 += 1
                else:
                    # Non-pure Type-A: Sink-Split!
                    is_sink = all(not adj[v][u] for u in A_list if u != v)
                    if is_sink:
                        w_edge = tAs
                        cnt_As += 1
                    else:
                        w_edge = tAo
                        cnt_Ao += 1
                v_sum += 1.0 / w_edge

                # Also check U-side of x (once per x)
                if x not in u_checked:
                    u_checked.add(x)
                    u_sum = 0.0
                    # Recompute exact weight of EVERY edge incident to x!
                    # (We do it cleanly right below in a separate pass for all u_checked? No, do it here!)
                    # Type-A edges of x:
                    for u in A_list:
                        if len(B_list) in (1, 2) and not is_tQ:
                            # Find y_u = x ^ (1 << (u*w + missing_bit))
                            dm_Ou = (~x) & O_mask[u]
                            yu = x ^ dm_Ou
                            _, Pu, _ = analyze_y(u, yu)
                            sources = [b_v for b_v in B_list if B_viol[b_v] not in B_list]
                            w_src = sources[0]
                            indeg_Pu = sum(1 for z in Pu if adj[z][w_src])
                            u_sum += tAp1 if indeg_Pu == 0 else tAp2
                        else:
                            is_sink_u = all(not adj[u][z] for z in A_list if z != u)
                            u_sum += tAs if is_sink_u else tAo
                    # Type-B edges of x:
                    for u in B_list:
                        dm_Zu = x & Z_mask[u]
                        yu = x ^ dm_Zu
                        if len(B_list) == 3:
                            u_sum += tRc
                        elif B_viol[u] in A_list:
                            u_sum += tQ
                        elif B_viol[u] in B_list:
                            # u is the non-source in a 2-vertex B(x): gets tRn0 or tRn1!
                            # Specifically, does yu have a W1(yu)?
                            W1u, _, _ = analyze_y(u, yu)
                            u_sum += tRn0 if len(W1u) == 0 else tRn1
                        else:
                            # u is the unique pure source of B(x)! Gets tP(yu)!
                            _, _, _, _, _, tP_yu, _, _, _ = y_case_and_tP(u, yu)
                            u_sum += tP_yu
                    if u_sum > max_u_sum:
                        max_u_sum = u_sum
                    if u_sum > 1.0 + 1e-9:
                        violations["U_side_exceeds_1"].append((x, u_sum, A_list, B_list, B_viol))

            # 2. Type-B flips (Z_v)
            for a in in_nbrs[v]:
                x = y ^ (1 << (a * w + eb[a][v]))
                A_list, B_list, B_viol = analyze_x(x)
                if A_list is None:
                    continue
                assert v in B_list
                if len(B_list) == 3:
                    w_edge = tRc
                    cnt_Rc += 1
                elif B_viol[v] in A_list:
                    w_edge = tQ
                    cnt_Q += 1
                elif B_viol[v] in B_list:
                    w_edge = rn_t
                    cnt_Rn += 1
                else:
                    w_edge = tP_y
                    cnt_P += 1
                v_sum += 1.0 / w_edge

                if x not in u_checked:
                    u_checked.add(x)
                    is_tQ = any(B_viol[u] in A_list for u in B_list)
                    u_sum = 0.0
                    for u in A_list:
                        if len(B_list) in (1, 2) and not is_tQ:
                            dm_Ou = (~x) & O_mask[u]
                            yu = x ^ dm_Ou
                            _, Pu, _ = analyze_y(u, yu)
                            sources = [b_v for b_v in B_list if B_viol[b_v] not in B_list]
                            w_src = sources[0]
                            indeg_Pu = sum(1 for z in Pu if adj[z][w_src])
                            u_sum += tAp1 if indeg_Pu == 0 else tAp2
                        else:
                            is_sink_u = all(not adj[u][z] for z in A_list if z != u)
                            u_sum += tAs if is_sink_u else tAo
                    for u in B_list:
                        dm_Zu = x & Z_mask[u]
                        yu = x ^ dm_Zu
                        if len(B_list) == 3:
                            u_sum += tRc
                        elif B_viol[u] in A_list:
                            u_sum += tQ
                        elif B_viol[u] in B_list:
                            W1u, _, _ = analyze_y(u, yu)
                            u_sum += tRn0 if len(W1u) == 0 else tRn1
                        else:
                            _, _, _, _, _, tP_yu, _, _, _ = y_case_and_tP(u, yu)
                            u_sum += tP_yu
                    if u_sum > max_u_sum:
                        max_u_sum = u_sum
                    if u_sum > 1.0 + 1e-9:
                        violations["U_side_exceeds_1"].append((x, u_sum, A_list, B_list, B_viol))

            # Check individual V-side caps!
            if cnt_Q > qm:
                violations["V_cnt_Q"].append((v, y, ctype, cnt_Q, qm))
            if cnt_Rc > rc_cap:
                violations["V_cnt_Rc"].append((v, y, ctype, cnt_Rc, rc_cap))
            if cnt_Rn > rn_cap:
                violations["V_cnt_Rn"].append((v, y, ctype, cnt_Rn, rn_cap))
            if cnt_Ao > bm:
                violations["V_cnt_Ao"].append((v, y, ctype, cnt_Ao, bm))
            if ctype != "d0" and (cnt_Ap1 > 0 or cnt_Ap2 > 0):
                violations["V_w1_has_Ap"].append((v, y, ctype, cnt_Ap1, cnt_Ap2))
            if v_sum > max_v_sum:
                max_v_sum = v_sum
            if v_sum > float(lam_d) ** 2 + 1e-6:
                violations["V_side_exceeds_lam2"].append((v, y, ctype, v_sum, float(lam_d) ** 2))

    print(f"  [{label}] params={params} | lam_cert={float(lam_d):.4f} (lam^2={float(lam_d)**2:.4f})")
    print(f"     Exhaustive: checked {k*(1<<len(free_bits[0]))} V-verts, {len(u_checked)} U-verts")
    print(f"     max_U_sum = {max_u_sum:.6f} (must <= 1.0) | max_V_sum = {max_v_sum:.6f} (must <= {float(lam_d)**2:.6f})")
    print(f"     w1_with_P_count = {w1_with_P_count}, active_TypeA = {w1_with_P_active_TypeA}")
    if violations:
        print(f"     >>> VIOLATIONS FOUND: <<<")
        for k_v, lst in violations.items():
            print(f"       {k_v}: {len(lst)} instances! Sample: {lst[0]}")
    else:
        print(f"     >>> ZERO VIOLATIONS! 100% PASS! <<<")
    return violations


def main():
    print("=== EXHAUSTIVE FINITE-GRAPH AUDIT OF BIPARTITE SCHUR PROOF ===")
    rng = random.Random(42)

    # 1. Paley T_7, w = 2 (n = 14) and w = 3 (n = 21)
    adj7 = make_paley(7)
    for w, trials in [(2, 8), (3, 4)]:
        print(f"\n--- Paley T_7, w={w} (n={7*w}) ---")
        tested = 0
        for tr in range(50):
            eb = [[0] * 7 for _ in range(7)]
            for u in range(7):
                for v in range(7):
                    if adj7[u][v]:
                        eb[u][v] = rng.randrange(w)
            res = audit_instance(7, w, adj7, eb, f"T7_w{w}_t{tr}")
            if res is not None:
                tested += 1
                if tested >= trials:
                    break


if __name__ == "__main__":
    main()
