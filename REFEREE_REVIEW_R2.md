Verdict: APPROVE
Blockers: 0

# Referee Report R2 (Diff-Check & Sign-Off): "Sovereign Solvency under Mobile Compute Capital"

Independent cross-family referee, round 2. Date: 2026-12-17. Toolchain: Lean 4.33.1 (commit 819816b2), Mathlib v4.33.1.

Scope: every R1 finding (P1-1, P2-1, P2-2, minor notes M1–M9) was checked against the updated `manuscript.tex`, `Manuscript.pdf`, `ComputeTaxCompetition/`, `ComputeTaxCompetition.lean`, `Audit.lean`, `audit.py`, `README.md`, `zenodo-metadata.json`, `lean_check.log`, `primary.log` and `SHA256SUMS.txt`. Every release gate was re-run from a clean shell, with all outputs written to `/tmp`. No shipped author file was modified; this report is the only file written in the bundle.

---

## 1. Summary

All twelve R1 items are resolved. No regressions were found. The new Lean corollary `weakStability` is mathematically correct and non-vacuous. Both branches of its equivalence are inhabited by Lean witnesses. It uses only the standard axioms and matches the new "Fragility of membership" corollary in the manuscript. All mathematics and numerics that R1 verified are unchanged. Both Python programs reproduce their shipped logs byte for byte.

---

## 2. R1 Item-by-Item Resolution

| R1 item | R1 request | Evidence in the updated bundle | Status |
|---|---|---|---|
| **P1-1** (1) Abstract/Intro | Say that stability is weak, holding only up to indifference | Abstract: "A member earns at most one and a defector at least one … Internal stability is therefore weak: both must earn exactly one, ties must favor staying, and any positive membership cost breaks the tie in favor of exit." Introduction: "a proper coalition is internally stable only in the weak sense that both payoffs equal one … Any positive cost of membership makes exit strictly preferable." The phrases "self-enforcing" and "prevent exit" no longer appear. | ✅ Resolved |
| **P1-1** (2) Corollary | State `I_k ≥ O(h_{k−1}) ⇔ I_k = O(h_{k−1}) = 1`, and that strict / ε-cost stability fails | Theorem 5 now opens with "weak internal stability holds only at the tie I_k = O(h_{k−1}) = 1 … Any positive membership cost makes exit strictly profitable." A new "Corollary to Theorem 5 (Fragility of membership)" states `I_k ≤ 1 ≤ O(h_{k−1})`, the equivalence, the absence of strict stability, and `I_k − ε < O(h_{k−1})` for every ε > 0. The proof is correct. | ✅ Resolved |
| **P1-1** (3) Lean | Optional one-line Lean corollary, mapped in Table 3 | `weakStability` was added to `Treaty.lean` (audited in §3). It is mapped in Table 3 as "`weakStability` (corollary)" and listed in `Audit.lean` and `lean_check.log`. | ✅ Resolved (exceeds request) |
| **P1-1** (4) Wording | Replace "Stability at or above the cutoff is weak" | The old sentence is gone. §6.2 now defines "Weak internal stability". Theorem 5 and the k_min statement use "weakly stable" throughout. | ✅ Resolved |
| **P2-1** (a) | Theorem 2 cooperative benchmark and capped branch: paper-only | Table 3 footnote: "Theorem 2 uses nonnegative bases to bound joint receipts by NMT, attains MT per country and treats the zero gap at the cap. `erosion` covers the uncapped case." README repeats this. | ✅ Resolved |
| **P2-1** (b) | Theorem 3 "only if" half of the premium: paper-only | Table 3 footnote: "Theorem 3 rules out a premium for T ≤ S because both normalized receipts equal T." README states the converse explicitly. | ✅ Resolved |
| **P2-1** (c) | `V = r(1+q)` and the retention formula `I_k`: paper-only | Table 3 footnote: "Theorems 4–5 derive V = r(1+q) from the outsider's enlarged base and I_k = 1−(N−k)Q/k from equal sharing of losses. Lean starts with reduced payoffs." | ✅ Resolved |
| **P2-1** (d) | Theorem 6 instrument independence and unilateral guarantee | Table 3 footnote: "Theorem 6 assumes independent tax instruments, adds receipts as H+Mt* and argues for the unilateral guarantee in prose." The proof of Theorem 6 says "Independence makes total equilibrium receipts H+Mt*". | ✅ Resolved |
| **P2-2** | Say that the N comparative static depends on the normalization | §4 now says the scaling keeps total export capacity at M and bounds sensitivity at 1/(2γ) ≤ d < 1/γ, so receipts fall by at most half from N = 2 to the limit M·min(T, Mγ). It adds "This bound depends on the normalization. Without the N factor in cost, sensitivity would be (N−1)/γ and limiting receipts would be zero." I re-derived this: t* = min(T, Mγ/p) with p = (N−1)/N ∈ [1/2, 1). It is correct. | ✅ Resolved |
| **M1** | State N and T in the M = 1000 example | "In a separate example with N=5, T=1, M=1000, G=1 and γ=10⁻⁷, receipts are still only 1/8." This matches `largeExample` (`rate 1000 … = 1/8000`, so receipts are 1000 · 1/8000 = 1/8). | ✅ Resolved |
| **M2** | Use one term for Q | Theorem 4 now says "leakage per outsider Q(h) (the volume members lose to each outsider)" in both places. | ✅ Resolved |
| **M3** | Note that k = 3, β = 1/4 is not internally stable | "With three members a clawback of 1/4 restores solvency but leaves exit profitable (64/63 > 13/14)." The values agree with Table 2 and `primary.log`. | ✅ Resolved |
| **M4** | Explain the unused `curvature` | §10: "`curvature` records the quadratic concavity identity in Lemma 1 independently of the best-response proof." | ✅ Resolved |
| **M5** | Assert the exact value 29/80 | `anchorExample` now proves `hardware (1/4) 4 1 (1/2) + 3*rate 3 (1/100) (4/5) 1 = 29/80` as well as `< 1/2`. | ✅ Resolved |
| **M6** | Explain the `p` name clash; drop the unused hypothesis | §10: "Lean's local `p` denotes d in `deviation` and φ in `hardware` and `anchor`." `havenRise` no longer has the unused `_u : 0 < c` (grep finds no `_u`). Its call site in `risingRegion` was updated, and the build is clean. | ✅ Resolved |
| **M7** | Make the `audit.py` regex robust | It now matches `^[ \t]*(?:theorem\|lemma)\s+(\w+)` and fails closed: if the count of `\b(theorem\|lemma)\b` tokens differs from the parsed declarations (for example `private theorem`), it raises. The forbidden-token check also fails on any `@[` attribute. | ✅ Resolved |
| **M8** | README wording for `verify_primary.py` | README: "The author's rational replication program is verify_primary.py". The manuscript uses the same wording. | ✅ Resolved |
| **M9** | Add the R1 files to the checksum list or exclude them | `SHA256SUMS.txt` now has 23 entries, including `verify_independent.py`, `independent.log` and `REFEREE_REVIEW_R1.md`. README and §10 disclose that the R1 log inventories the original 42 library results and that the Lean audit now covers 43 library theorems plus 8 root witnesses. | ✅ Resolved |

**Regressions found: none.**

---

## 3. Audit of the New Lean Theorem `weakStability`

```lean
theorem weakStability (p : 0 < j) (u : 0 < c) (l : j ≤ h) (a : 0 < k) (b : k ≤ n) :
    (outside j c ≤ inside n k h c ↔ outside j c = 1 ∧ inside n k h c = 1) ∧
    inside n k h c ≤ outside j c ∧
    ∀ ε : ℝ, 0 < ε → inside n k h c - ε < outside j c
```

- **Hypotheses.** These are exactly the hypotheses of `stable`, with no additions. With `j = h_{k−1}` and `h = h_k` they hold for every proper coalition with β ≥ 0, since then h_{k−1} ≤ h_k.
- **Proof.** Under the stay inequality, `stable` gives `1 ≤ j`. Then `matchRate` and `noLeak` give `outside = 1`. Because `1 ≤ j ≤ h`, `noLeak` also gives `inside = 1`. The global bound `inside ≤ outside` follows by cases: either it holds outright, or the reverse inequality forces both payoffs to equal 1. The ε-clause is `sub_lt_self` composed with that bound. The argument is short and direct, and it is correct.
- **Statement fidelity.** Conjunct 1 is the displayed equivalence in the Corollary. Conjunct 2 is "I_k ≤ O(h_{k−1})", which is equivalent to "no proper coalition is strictly stable". Conjunct 3 is "for every cost ε > 0 paid only by members, I_k − ε < O(h_{k−1})". All three match the manuscript one to one.
- **Non-vacuity.** I wrote a scratch file, `/tmp/R2Witness.lean`, that imports the library. It instantiates `weakStability` at `(j,h,c,k,n) = (1,1,1/4,3,5)` and proves the stay inequality through the equivalence, so the true branch is inhabited. At `(7/10,7/10,1/4,3,5)` it proves the negation, so the false branch is inhabited. It also applies the ε-clause with ε = 1/1000. The file elaborates with rc 0.
- **Independent exact check.** In `/tmp/r2_weak.py` I reimplemented the Lean definitions (`pay`, `br`, `haven`, `flow`, `outside`, `inside`) with `fractions.Fraction`. I cross-checked `outside` against a brute-force grid maximum. Then I checked all three conjuncts over every j ≤ h on a 72-point rational grid, c ∈ {1/10, 1/4, 1/2, 1}, n = 2..7, k = 1..n and three values of ε. That is **583,804 exact checks, all passing**. 53,568 configurations are weakly stable, and **0** are strictly stable.
- **Axioms.** `[propext, Classical.choice, Quot.sound]` only.

Other edited Lean lines: `havenRise` lost its unused hypothesis, and `anchorExample` gained the equality conjunct 29/80. Both elaborate cleanly. The other library files are unchanged in substance, and all their theorems still report standard axioms only.

---

## 4. Re-Run Release Gates (clean shell, outputs in `/tmp`)

| Gate | Command / method | Result |
|---|---|---|
| Toolchain | `source env.sh && lean --version` | Lean 4.33.1, commit 819816b2 ✅ |
| Build | `source env.sh && nice -n 15 lake build --offline` | `Build completed successfully (1000 jobs).`, exit 0, 0 errors, 0 warnings ✅ |
| Fresh elaboration | `lake env lean` on `Core`, `Mobile`, `Haven`, `Treaty` and `ComputeTaxCompetition.lean` | rc 0 with empty output for all 5 files ✅ |
| Forbidden tokens | grep `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, `opaque`, `set_option`, `@[` (covers `@[extern]`) | No matches ✅ |
| Declaration inventory | Independent grep of all `theorem`/`lemma` declarations | 51 theorems: 43 library plus 8 root. No `lemma`, `private`, `example` or `instance` ✅ |
| Theorem set agreement | Sorted diff: source vs `Audit.lean` vs `lean_check.log` | 51 = 51 = 51, identical ✅ |
| Axiom audit | Own scratch file `/tmp/R2Audit.lean` (all 51 theorems plus defs `pay`, `haven`) | 53/53 report exactly `[propext, Classical.choice, Quot.sound]`. The 51 theorem lines are identical to the shipped `lean_check.log` ✅ |
| `verify_primary.py` | `python3 verify_primary.py > /tmp/r2_primary.log` | rc 0, `PASS 145297 exact rational checks`, byte-identical to `primary.log` ✅ |
| `verify_independent.py` | `python3 verify_independent.py > /tmp/r2_independent.log` | rc 0, `PASS 95389 independent exact checks`, 0 failures, byte-identical to `independent.log` ✅ |
| `weakStability` extra | `/tmp/r2_weak.py`, `/tmp/R2Witness.lean` | 583,804 PASS; witnesses elaborate ✅ |
| PDF text | `pdftotext Manuscript.pdf -` | 9 pages. Zero `??`, zero "undefined". Tables 1–3 numbered in order, so README's "Table 3" is correct ✅ |
| PDF/source sync | `tectonic --only-cached` recompile in `/tmp/r2_tex`; whitespace-normalized `pdftotext` comparison | Identical to the shipped PDF. No TeX warnings, undefined references or overfull boxes; the only warnings are system Fontconfig noise ✅ |
| Leak scan | PDF text, PDF `strings`, and all shipped text/source files: `D-NNNN`, `C-NNNN`, `/home/…`, `ronak_`, Tailscale 100.64/10 IPs, `boxsmall`, `omarchy`, AI vendor and model names | No matches ✅ |
| Metadata | `python3 -m json.tool zenodo-metadata.json` | Valid JSON. The description now states the weak-stability result, consistent with the manuscript ✅ |
| Checksums | `sha256sum -c SHA256SUMS.txt` | 23/23 OK ✅ (checked before and after all gate runs) |

---

## 5. Residual Observations (non-blocking, no action required)

- `python3 audit.py` in the README reproduction steps regenerates `Audit.lean` and `lean_check.log` in place. That is intended. For this sign-off I ran an equivalent audit in `/tmp`, so the shipped files were not touched.
- The Corollary applies `weakStability` with j = h_{k−1} ≤ h = h_k. That ordering holds because β ≥ 0 in the model. The manuscript leaves it implicit, which is acceptable.
- This file, `REFEREE_REVIEW_R2.md`, is not in `SHA256SUMS.txt`. If it is shipped, regenerate the list with the README command.

---

## 6. Sign-Off

Every R1 finding is resolved, with zero regressions, and every release gate passes. Recommendation: APPROVE for release.
