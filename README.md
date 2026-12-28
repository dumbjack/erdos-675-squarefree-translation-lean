# Erdős Problem 675: Translation Property of Squarefree Numbers

## Overview & Original Problem
A subset $A \subseteq \mathbb{N}$ has the *translation property* (Erdős [Er79], Problem #675) if for every $n \in \mathbb{N}$ there exists an integer $t \ge 1$ such that for all $1 \le a \le n$,
$$a \in A \iff a + t \in A.$$
This repository formalizes the classical result that the set of squarefree positive integers $\{m \in \mathbb{N} \mid \mathrm{Squarefree}(m)\}$ has the translation property (`Erdos675.erdos_675.variants.squarefree`).

## Formalized Statement(s)
Target declaration(s) adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/eaef1164e46409d504791834b49da8428f8b0db0/FormalConjectures/ErdosProblems/675.lean) (commit `eaef1164e46409d504791834b49da8428f8b0db0`):
- `Erdos675.erdos_675.variants.squarefree`

- **Scope**: Complete proof of the `research solved` variant `Erdos675.erdos_675.variants.squarefree` (0 `sorry` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification).
- **Conditionality**: Unconditional. Uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Sources & Existing Formalizations
- **Original Problem & Source**: Paul Erdős, *Some unconventional problems in number theory*, Mathematics Magazine **52** (1979), no. 2, 67–70 (see also [erdosproblems.com/675](https://www.erdosproblems.com/675)).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/675.lean` (commit `eaef1164e46409d504791834b49da8428f8b0db0`).
- **Existing Lean Formalizations**: None known for `Erdos675.erdos_675.variants.squarefree` (or the stronger Brun-sieve variant `erdos_675.variants.brun`) across `google-deepmind/formal-conjectures` main/PRs, Palomar Registry, or public repositories at commit `eaef1164e46409d504791834b49da8428f8b0db0`.

## Proof Strategy
Given $n \in \mathbb{N}$, let $P_0 = 2n + 2$ and $M = \prod_{p \le P_0,\, p\text{ prime}} p^2 > 0$. We search for a translation $t = k M$ with $k \in \{1, \dots, K\}$, where $K = 8n^2 M + 8n^3 + 4$ and $R = \lfloor \sqrt{n + K M} \rfloor$:
1. **Small primes ($p \le P_0$)**: Because $p^2 \mid M \mid k M$ for every prime $p \le P_0$, for any $1 \le a \le n$:
   - If $a$ is not squarefree, some prime $p \le a \le n \le P_0$ satisfies $p^2 \mid a$, hence $p^2 \mid a + k M$, so $a + k M$ is not squarefree.
   - If $a$ is squarefree, then no prime $p \le P_0$ can satisfy $p^2 \mid a + k M$.
2. **Large primes ($p > P_0$)**: Any prime $p > P_0$ with $p^2 \mid a + k M$ for $1 \le a \le n$ and $1 \le k \le K$ satisfies $p \le R$ and $\gcd(p^2, M) = 1$. Hence the map $k \mapsto \lfloor k / p^2 \rfloor$ is injective on $\{k \in [1, K] : p^2 \mid a + k M\}$, yielding at most $\lfloor K / p^2 \rfloor + 1 \le K / p^2 + 1$ bad values of $k$ for each pair $(a, p)$.
3. **Union bound & pigeonhole**: Summing over $1 \le a \le n$ and $P_0 < p \le R$ and using the telescoping bound $\sum_{m = P_0 + 1}^{R} \frac{1}{m^2} \le \sum_{m = P_0 + 1}^{R} \left(\frac{1}{m-1} - \frac{1}{m}\right) \le \frac{1}{P_0}$, the total number of bad $k \in \{1, \dots, K\}$ is bounded by
   $$n \left(\frac{K}{P_0} + R\right) < \frac{K}{2} + \frac{K}{2} = K.$$
   By the pigeonhole principle, there exists $k \in \{1, \dots, K\}$ avoiding all bad pairs, and $t = k M \ge 1$ witnesses `IsTranslation {m | Squarefree m} n t`.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
