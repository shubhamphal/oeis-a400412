# Parity, Support, and Non-Monotonicity of the Symmetric Representation Triangle OEIS A400412

Lean 4 formalization and companion AMS paper resolving the open conjectures and questions posed by Hartmut F. W. Hoft in [OEIS A400412](https://oeis.org/A400412) (September 25, 2026) on the triangle $T(n, k)$ ($1 \le k \le n$), defined as the least positive integer $v$ with $n$ odd divisors and $k$ parts in Omar E. Pol's symmetric representation $\mathrm{SRS}(v)$ of $\sigma(v)$ (equivalently, $k$ maximal $2$-dense contiguous blocks of sorted positive divisors, [OEIS A237271](https://oeis.org/A237271)), or $0$ if no such integer exists.

## Main results

All declarations live in namespace `OeisA400412` and import only `Mathlib.NumberTheory.Bertrand` and `Mathlib.NumberTheory.Chebyshev`.

- **Equivalence of definitions** (`srsParts_eq_twoDenseBlocks`, `T_eq_srs_sInf`): Self-contained proof that the symmetric-representation part count equals the maximal $2$-dense divisor-block count for every $v \ge 1$, identifying both formulations of $T(n, k)$.
- **Refutation of Conjecture (1) and sharp prime-square threshold** (`col27_prime_square_exact`, `prime_square_odd_below_27`, `col33_prime_square_exact`, `col55_prime_square_exact`, `hoft_conjecture_one_false`): Disproves the conjecture that $T(n, k)$ is odd whenever $3 \le k \le n$ and $T(n, k) > 0$. By quadratic near-resonance $q_2 \approx q_1^2$ on square divisor lattices, $T(p^2, 27) = 2 \cdot 1133^{p-1}$ is even and $T_{\mathrm{odd}}(p^2, 27) = 1651^{p-1}$ for all primes $p \ge 17$ (in particular $T(289, 27) = 2 \cdot 1133^{16}$ is even); $T(p^2, 33) = 2 \cdot 371^{p-1}$ is even and $T_{\mathrm{odd}}(p^2, 33) = 1147^{p-1}$ for all primes $p \ge 19$; and $T(p^2, 55) = 2 \cdot 329^{p-1}$ is even for all primes $p \ge 29$ (with $T_{\mathrm{odd}}(p^2, 55) = 695^{p-1}$ for all primes $p \ge 31$). Moreover, $k = 27$ is sharp on prime-square rows: $T(p^2, k)$ is odd for every prime $p \ge 17$ and every $3 \le k \le 26$ with $T(p^2, k) > 0$.
- **Proof of Conjecture (2) and rows $2p$** (`hoft_conjecture_two`, `twice_prime_support_and_odd`): Proves $T(2p, k) = 0$ for every prime $p$ and every even $4 \le k < p$ (including $T(10, 4) = 0$), determines the exact positive support of row $2p$, and proves that $T(2p, k)$ is odd for all $3 \le k \le 2p$ with $T(2p, k) > 0$ using an elementary degree-$30$ Chebyshev prime bound for $(\tfrac{1}{2} 3^{j+1}, 2 \cdot 3^j)$.
- **Prime rows and columns $1, 2, 3$** (`vanishing_and_prime_rows`, `col1_and_col2_classification`, `row8_col3_eq`, `col3_classification_and_odd`): Establishes domain and parity vanishing, exact prime rows, columns $1$ and $2$ (with $T(n, 1) = 2 \mu_{\mathrm{odd}}(n)$ for $n \ge 2$, matching [OEIS A398694](https://oeis.org/A398694)), and column $3$ ($T(n, 3) > 0$ iff $n = 3$ or composite $n \ge 4$; $T(n, 3)$ always odd; $T(8, 3) = 135$; and $T(n, 3) = \mu_{\mathrm{odd}}(n)$ ([OEIS A038547](https://oeis.org/A038547)) for all other admissible $n$).
- **Column non-monotonicity** (`column_infinitely_nonmonotone`): Every column $k \ge 1$ contains infinitely many strict inversions and infinitely many strict ascents among its positive entries.

## Repository layout

- `OeisA400412.lean`: Complete Lean 4 formalization (8,679 lines; 12 public definitions and 14 exported theorems; standard axioms `propext`, `Classical.choice`, `Quot.sound` only).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: Challenge/solution verification interface for [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/oeis_a400412.tex`, `paper/oeis_a400412.pdf`: Companion 16-page AMS paper.
- `formalization.yaml`: Formalization metadata (`v0.4`).
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Released under the [Apache License 2.0](LICENSE) by Shubham Milind Phal and Gemini (Google DeepMind).
