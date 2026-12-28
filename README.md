# A Full Closure Attempt for the Erdős–Straus Conjecture

**Deep Bhattacharjee**\* ([ORCID 0000-0003-0466-750X](https://orcid.org/0000-0003-0466-750X)), **Tristan Romanov**\*, Ushashi Bhattacharya ([ORCID 0009-0002-2254-3914](https://orcid.org/0009-0002-2254-3914)), James Montgomery Lockwood, Priyanka Samal ([ORCID 0000-0002-2343-9169](https://orcid.org/0000-0002-2343-9169)), Sanjeevan Singha Roy ([ORCID 0000-0002-6148-1421](https://orcid.org/0000-0002-6148-1421)), Catherine Demetriades, Pallab Nandi ([ORCID 0009-0002-4221-339X](https://orcid.org/0009-0002-4221-339X)), Shounak Bhattacharya

\* Corresponding authors: Deep Bhattacharjee (d.bhattacharjee@erl-forschung.de) and Tristan Romanov (romanov360@gmail.com).

Paper: [alphaXiv](https://www.alphaxiv.org/abs/2612.full-closure-attempt-erdos-straus-conjecture) · DOI [10.83249/zps9-4d36](https://doi.org/10.83249/zps9-4d36)

The Erdős–Straus conjecture says that 4/n = 1/x + 1/y + 1/z has a solution in positive integers for every n ≥ 2. This repository holds the Lean formalisation, the programs and the closure map of the paper. It holds no paper source and no PDF.

## Closure map

![Closure map](closure-map/erdos-straus-closure-map.png)

[Closure map (PNG)](closure-map/erdos-straus-closure-map.png) · [dependency graph (JSON)](closure-map/erdos-straus-closure-map.json)

Every labelled result of the paper is a node, and a branch joins a result to each result its statement or proof refers to. The trunk runs from the closure theorem through the ladder sieve, the admissible residue sets and the ratio criterion down to the divisor criterion. The bottom row holds the cited external results. One closure point, the theorem that bounded rungs do not suffice, assumes Dickson's conjecture and is drawn in cyan; every other closure point assumes no named condition.

## Results

Let E(N) be the set of n ≤ N for which the equation has no solution.

| | Statement |
|---|---|
| Theorem A | \|E(N)\| ≤ N exp(−(c₁ − ε)(log N)^(2/3)) for all large N, with c₁ > 0.6931 (in closed form c₁ ≥ 0.66571) |
| Theorem B | the classes reached by the Bombieri–Vinogradov theorem give exactly c₀ = 9/(2^(8/3) π^(2/3)) = 0.66079 |
| Theorem C | W(J) = κ((log J + γ + T)² + M) + O(J^(−1/2) log J) for the two-parameter Type II sieve sum, κ = 9/(2π²) |
| Theorems D–F | Type I source searches: fixed and logarithmic depth, square-root depth with every saving constant below 0.8049, and an exact two-channel completion |
| Theorem G | a failing first denominator x has its prime factors confined by Kneser's theorem: the stabiliser H of the ratio set omits −1 and the weighted count of prime factors outside H is at most [G : H] − 2 − δ |
| Theorem H (ladder sieve) | the primes n ≤ X, n ≡ 1 (mod 4), that pass none of a finite set L of rungs m number ≪ X (log X)^(−1−\|L\|/2); the exponent ½ per rung is attained wherever a real character ψ with ψ(−1) = −1 has ψ(r) = 1, in particular at the quadratic obstruction |
| Theorem I (computation) | every prime n < 2.01·10¹¹ in the six classes 1, 121, 169, 289, 361, 529 (mod 840) has m(n) ≤ 111, with equality only at n = 119,945,383,009 (251,402,135 primes) |
| Closure theorem | every prime factor of an exception exceeds 10¹⁸ and lies in the six classes; exceptions are sparse (Theorem A); a prime exception passes no rung, so its residue sets are admissible at every rung. The conjecture is equivalent to: every prime n > 10¹⁸ in the six classes passes some rung m ≤ 2n |

Here the rung m ≡ 3 (mod 4) of a prime n ≡ 1 (mod 4) is the first denominator x = (n + m)/4; it is passed when −1 or −n lies in the ratio set R(x) = {u/v mod m : uv | x, gcd(u, v) = 1}, and m(n) is the least passed rung.

## Contents

| Path | Content |
|---|---|
| `lean/` | Lean 4 and Mathlib, 59 theorems for the exceptional set and the Type II sieve sum; `Axioms.lean` prints the axioms of each (propext, Classical.choice, Quot.sound only) |
| `first-denominators/` | Lean 4 formalisation of the first denominators (79 theorems, Kneser's theorem vendored from the Bakšys–Dillies formalisation, Apache 2.0) and the C and Julia checks of the ratio criterion and of the descriptions for m = 7 and m = 11 |
| `checks/` | C, C++, Python and Julia programs for the exceptional set (certified bounds for 𝒥 and 𝒦, Monte Carlo, the corners and the centre), the Type II sieve sum, the Type I source searches (`checks/source-search/` holds their reports), and the ladder (`checks/ladder/`) |
| `checks/ladder/` | `ladder.c`, which computes m(n) for every prime in the six classes in a range and checks every solution it finds (exact integrality, and the identity 4xyz = n(xy + xz + yz) modulo two primes near 2⁶¹), with the summary of the run to 2.01·10¹¹ (`RUN.md`) |
| `closure-map/` | the closure map of the paper and its dependency graph |
| `engine/` | the three Anaxia runs that selected the corners, the strips and the deep strips, with the scripts that reproduce them |
| `figures/` | the scripts that draw the figures |
| `scripts/run_all.sh` | builds the Lean project, checks the axioms, runs the programs and the engine reproduction |

## Reproducing the ladder

~~~sh
gcc -O2 -o ladder checks/ladder/ladder.c -lm
./ladder 2 1000000000          # m(n) <= 107 below 10^9, record at 8803369
./ladder 1000000000 11000000000
~~~

Each run prints the records, the histogram of m(n) and a line `RANGE lo hi primes=... maxm=... at ... verify_fail=0`.

## License

See [LICENSE](LICENSE).
