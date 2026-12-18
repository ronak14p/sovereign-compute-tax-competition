# Sovereign Solvency under Mobile Compute Capital

Ronak Patel, Avon Labs · December 2026 · Preprint

[Manuscript](Manuscript.pdf) · [LaTeX source](manuscript.tex) · [Formal library](ComputeTaxCompetition.lean)

The paper studies three static tax games and a separately taxable physical base. Table 3 maps every numbered result to declarations and explains the paper-only steps. Matching a tax floor today can coexist with profitable exit. Internal stability is **weak and depends on the tie-break**. A member earns at most one and a defector earns at least one. Stability requires both normalized payoffs to equal one and members to stay when indifferent. Any positive cost paid only by members makes exit strictly preferable. It includes the capacity regime where stronger enforcement can lower the haven rate.

## Proof coverage

Lean proves global best responses and cutoff inequalities. Theorem 5’s corollary (`weakStability`) proves the payoff equality criterion, rules out strict stability and proves the positive-cost result. Table 3 identifies the following steps that rely on the paper’s arguments or assumptions.

- **Theorem 2.** Routing from costs and aggregation of identical flows precede the Lean deviation identity. Nonnegative allocations and conservation give the cooperative bound Σ tᵢmᵢ ≤ NMT, attained at MT per country. The zero gap at the cap is in prose. `erosion` covers the uncapped case.
- **Theorem 3.** The paper reduces projected flows to rescaled payoffs, takes the small-entrant limit and proves the converse for the premium. When T ≤ S both countries charge T, so neither gains base and both earn T per initial unit.
- **Theorems 4–5.** The paper derives outsider receipts V = r(1 + q) and member retention Iₖ = 1 − (N − k)Q/k by sharing leakage equally. Lean compares reduced payoffs. The institutional timing and expenditure interpretation are in prose.
- **Theorem 6.** Independent hardware and software taxes are a model assumption giving additive receipts H + Mt*. The paper handles hardware feasibility, the zero-software endpoint and the unilateral guarantee.

## Reproduction

Check the supplied files before regenerating outputs. From this directory run the following in Bash with Lean and Mathlib v4.33.1, Python 3.10 or later, Tectonic, Poppler and GNU coreutils available.

```bash
sha256sum -c SHA256SUMS.txt
source env.sh
nice -n 15 lake build --offline
python3 audit.py
python3 verify_primary.py > primary.log
tail -1 primary.log
python3 verify_independent.py | cmp - independent.log
tectonic manuscript.tex
mv manuscript.pdf Manuscript.pdf
pdfinfo Manuscript.pdf | grep Pages
pdftotext Manuscript.pdf - | grep -Ei 'undefined|\?\?' || true
```

The offline build requires a populated dependency cache. In a fresh unpacked directory, install the pinned toolchain with Elan and run `source env.sh`, `lake exe cache get` with network access first. Keep the supplied manifest. Tectonic also needs its resource bundle cached or accessible. Rebuilding the PDF can change embedded timestamps. The final grep should print nothing.

The library modules cover global optimization (Core), bilateral flows and hardware (Mobile), unequal jurisdictions (Haven), and coverage and post-exit incentives (Treaty). The root file contains numerical witnesses. The audit script regenerates Audit.lean from local theorem declarations, runs the dependency reports and checks the allowed set in lean_check.log. The author's rational replication program is [verify_primary.py](verify_primary.py). The [independent referee check](verify_independent.py) reconstructs payoffs separately from model primitives. Its original [log](independent.log) and [R1 review](REFEREE_REVIEW_R1.md) refer to 42 library results before the corollary was added. The revised Lean audit covers 43 library theorems and eight root witnesses. Both Python programs count exact rational assertions across finite grids.

## Distribution

Exclude `.lake/` from release archives and checksums, including any symlinks under that directory. Exclude SHA256SUMS.txt from its own digest list. To refresh the list after intentional changes, run

```bash
find . -path './.lake' -prune -o -type f ! -name SHA256SUMS.txt -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
```

The manuscript is licensed under CC BY 4.0. Original software is MIT licensed. See LICENSE.
