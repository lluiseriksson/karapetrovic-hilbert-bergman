# Breaking the $\frac{3}{2}\alpha + O(1)$ Barrier, Complete All-$p$ Resolution on $[0, 5]$, All-$\alpha$ Singular-Boundary Law, and Exact Obstructions for Karapetrović's Conjecture

Dual-layer machine-verification companion repository (standalone pure-`Init` **Lean 4.36.0** + **AST-audited zero-float pure-integer outward-rounded interval arithmetic**) for the Hilbert matrix operator $\mathcal{H}$ on weighted Bergman spaces $A^p_\alpha(\mathbb{D})$ ($-1 < \alpha < p - 2$).

## Main Results Verified

1. **Theorem 1 (Rational–Euler Hierarchy & Breaking the $\frac{3}{2}\alpha + O(1)$ Barrier):**
   Elementary partial-fraction bounds from $(1-x)^\alpha \le (1 + \frac{\alpha}{k}x)^{-k}$ prove $\|\mathcal{H}\|_{A^p_\alpha \to A^p_\alpha} = \frac{\pi}{\sin(\pi(\alpha+2)/p)}$ for all $\alpha \ge 11$ and $p \ge \frac{3}{2}\alpha + 4 - \frac{1}{4}\sqrt{\alpha\ln(\alpha+e)}$ (and for all $\alpha \ge 2000$ and $p \ge \frac{3}{2}\alpha + 4 - \frac{1}{\sqrt{6}}\sqrt{\alpha\ln\alpha}$), strictly improving Bao–Tian–Wulan (`arXiv:2601.13672`, Jan 2026) by an unbounded margin $\frac{1}{\sqrt{6}}\sqrt{\alpha\ln\alpha}$. Both the $k=1$ bound and the exact zero-loss pointwise kernel satisfy the two-order sharp asymptotics
   $$p_{\mathrm{ptwise}}(\alpha) = \frac{3}{2}\alpha - \frac{1}{\sqrt{6}}\sqrt{\alpha\ln\alpha} - \frac{1}{2\sqrt{6}}\frac{\sqrt{\alpha}\ln\ln\alpha}{\sqrt{\ln\alpha}} + O\!\left(\sqrt{\frac{\alpha}{\ln\alpha}}\right).$$
2. **Theorem 2 (Hardy-Monotonicity Abel-Tail Criterion & Complete All-$p$ Resolution on $\alpha \in [0, 5]$):**
   Integrating by parts against Hardy's non-decreasing integral mean $r \mapsto M_p^p(r, f)$ reduces Karapetrović's Conjecture to $\Psi_{p,\alpha}(s) \le 0$ for all $s \in [0, 1]$. Combined with Theorem 1 ($p \ge \frac{3}{2}\alpha + 4$) and Theorem 3 ($p \in (\alpha+2, \alpha+2+\delta_0(\alpha)]$), pure-integer outward-rounded interval arithmetic certifies $\Psi_{p,\alpha}(s) \le 0$ for **all** real $(\alpha, p) \in [0, 5] \times (\alpha + 2, \infty)$ and all $s \in [0, 1]$ — a **`235×` continuous expansion** over Dai's (2024) record $\alpha \le 1/47$ (with exact Abel threshold $\alpha_* \approx 5.9725$).
3. **Theorem 3 (All-$\alpha$ Singular-Boundary Theorem):**
   For every $\alpha \ge 0$, $\lim_{p \to (\alpha+2)^+} (p - \alpha - 2)\Psi_{p,\alpha}(0) = -\frac{\alpha+2}{2(\alpha+1)} < 0$, and an explicit closed-form boundary layer $p \in (\alpha+2, \alpha+2+\delta_0(\alpha))$ satisfies Karapetrović's Conjecture for every $\alpha \ge 0$.
4. **Theorem 4 (Exact Three-Part Structural Obstructions):**
   - (a) For every $\lambda \in (1, \frac{3}{2})$ and large $\alpha$, explicit monomials $f(z) = z^N$ violate the radial-majorant inequality (e.g., $f(z) = z$ at $(\alpha, p) = (100, 135)$), proving slope $\frac{3}{2}$ is asymptotically impassable for the radial-majorant paradigm.
   - (b) For $f(z) \equiv 1$ ($s=0$), the exact exponential transition occurs at the unique root $\lambda_c \in (\frac{12938}{10000}, \frac{12939}{10000})$ ($\lambda_c \approx 1.293815$) of $2(\lambda_c - 1)^{\lambda_c - 1} = \lambda_c^{\lambda_c}$; finitely, $\Psi_{19/2, 7}(0) > +0.2802 > 0$.
   - (c) Every non-constant positive normalized weight $h(t)$ in weighted Hölder gives $F_h(1) = \int_0^1 (h(t)^{-(p-1)} - 1)\,d\mu(t) > 0$ strictly by Jensen's inequality.

## Repository Structure

- `lean/KarapetrovicHilbertBergman.lean` & `lean/AuditAxioms.lean`: 31 standalone pure-`Init` Lean 4.36.0 theorems (`0 sorryAx`, `0 ofReduceBool`, `0 trustCompiler`).
- `python/verify_m19_zero_float.py` & `python/test_m19_cert.py`: AST-audited zero-float pure-integer outward-rounded interval-arithmetic certifier & pytest suite.
- `figures/`: Publication-grade 300 DPI STIX figures (`fig1_karapetrovic_phase_diagram.png`, `fig2_tail_and_asymptotics.png`).

## Reproduction

```bash
# 1. Lean 4.36.0 formalization & axiom audit
cd lean && lake build KarapetrovicHilbertBergman AuditAxioms

# 2. AST-audited zero-float exact-Q certification suite
cd python && pytest -v -s test_m19_cert.py
```

## License

MIT License (see `LICENSE`).
