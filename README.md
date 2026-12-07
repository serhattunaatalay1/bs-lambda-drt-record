# Block Sensitivity vs. Spectral Sensitivity ($\lambda$) via Paley Doubly Regular Tournaments

> **Note (Superseded):** The exponent `2.12814515` certified in this repository is **not** the current best known lower bound. As kindly pointed out by Prof. Alexander Meiburg, stronger exponents have already been formally verified in Lean 4 on Prove2Me — `2.1308255794` (*Six shared defect tolerances*) and `2.144` (*Block sensitivity versus sensitivity*, tracked on the Query Complexity Zoo). This repository is preserved as an independent Paley DRT / Asymmetric LLL verification artifact.

Zero-dependency, 60-digit `Decimal` certified proof of an asymptotic separation between block sensitivity $\mathrm{bs}(f)$ and the spectral sensitivity $\lambda(f)$ (the largest eigenvalue of the sensitivity graph $G_f$, introduced in Huang's 2019 proof of the Sensitivity Theorem):

## Main Theorem

There exists an explicit infinite family of total Boolean functions $f_t$ (obtained by iterated self-composition of a Paley Doubly Regular Tournament gated subcube function $f_{T_k, p}$ on $k = 16{,}007$ vertices, $w = 48$, $n = 768{,}336$ variables) such that:
$$\mathrm{bs}(f_t) \ge \lambda(f_t)^{\alpha}, \qquad \alpha \ge \mathbf{2.12814515}.$$

| Construction | Variables $n$ | $\mathrm{bs}(f, 0^n)$ | Certified $\lambda(f)$ | Asymptotic Exponent $\alpha_\lambda$ |
|---|---:|---:|---:|---:|
| Meiburg (2026, Lean 4) | $2{,}017{,}584$ | — | — | $\approx 2.127$ |
| This work (Paley DRT $k=16{,}007, w=48$) | $768{,}336$ | $16{,}007$ | $\le 94.531122$ | $\ge 2.12814515$ |
| Prove2Me — *Six shared defect tolerances* (Lean 4) | — | — | — | $\ge 2.1308255794$ |
| **Prove2Me — *Block sensitivity vs. sensitivity* (Lean 4)** | — | — | — | **$\ge 2.144$** |

## Proof Architecture

1. **Construction:** For prime $k \equiv 3 \pmod 4$, the Paley tournament $T_k$ is a Doubly Regular Tournament with $d = (k-1)/2$, $c = |N^-(u) \cap N^-(v)| = (k-3)/4$, and $c_1 = |N^-(v) \cap N^+(w_1)| = (k+1)/4$ for $v \to w_1$. Given an edge coloring $p: E(T_k) \to [w]$, $f_{T_k, p}(x) = 1$ iff $x \in \bigcup_v C_v$, where $C_v = \{x : x_{v,b}=1\ \forall b \in [w],\; x_{u,p(u,v)}=0\ \forall u \in N^-(v)\}$.
2. **Asymmetric LLL (60-digit `Decimal` + exact `math.comb`):** Certifies existence of a coloring $p: E(T_k) \to [w]$ avoiding 9 forbidden substructure families (`bm`, `bmi`, `brc`, `bboth`, `btrip`, `qm`, `r1`, `r1b`, `r1t`) with exact integer binomial counts and strict margin $\ge 3.32 \times 10^{-6}$.
3. **Multi-Bucket Bipartite Schur Test (Collatz–Wielandt, 60-digit `Decimal`):** Complete general-$k$ combinatorial proofs of all 5 structural lemmas (in `paper.tex`) certify $\lambda(f_{T_k, p}) \le 94.53112175$.
4. **Exhaustive Finite-Graph Audit:** Independently checks all 9 LLL `logM`/`logp` formulas on real Paley DRTs ($T_7, T_{11}, T_{19}, T_{23}$) and exhaustively checks every $U$-side and $V$-side vertex across $>4.3\text{M}$ nodes of $T_7$ ($w=2,3$) with **0 violations**.

## Verification

Requires only standard Python 3 (zero third-party packages):

```bash
python3 certify_drt_exponent.py
python3 audit_drt_proof.py
python3 audit_schur_exhaustive.py
```

## Files

- `paper.tex` — Complete self-contained LaTeX proof of all 5 general-$k$ combinatorial lemmas and the main theorem.
- `certify_drt_exponent.py` — 60-digit `Decimal` Asymmetric LLL + Bipartite Schur certifier (`alpha >= 2.12814515`).
- `audit_drt_proof.py` — Exact audit of all 9 LLL incidence counts and probability bounds on real Paley DRTs.
- `audit_schur_exhaustive.py` — Exhaustive finite-graph audit of every $U$/$V$ Schur inequality (>4.3M vertices, 0 violations).
- `LICENSE` — MIT License.
