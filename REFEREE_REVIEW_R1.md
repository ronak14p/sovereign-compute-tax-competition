Verdict: REQUEST_CHANGES
Blockers: 3

# Referee Report R1: "Sovereign Solvency under Mobile Compute Capital"

Independent cross-family mathematical and Lean 4.33.1 referee, round 1. Date: 2026-12-17.

Blocker count: **0 P0, 1 P1, 2 P2**. There are also 9 minor notes, which do not block.

---

## 1. Executive Summary

The formal development is in good shape. `lake build --offline` exits 0. A fresh `lake env lean` elaboration of every library file gives no errors, no warnings and no output. None of the forbidden tokens appear. All 50 theorems depend only on `[propext, Classical.choice, Quot.sound]`, and the theorem set matches `Audit.lean` and `lean_check.log` exactly. Every best-response statement is **global** over the feasible interval: the `Best` predicate quantifies over all `z ∈ [0,T]`. Kinks, capacity segments and rate caps are handled, not just interior FOCs.

My independent from-scratch program builds payoffs from the raw model primitives, not from the reduced `P(x;A,C)` form. It maximises them exactly with a piecewise-quadratic solver. It confirms every closed form, both tables, every numerical example in the text, every Lean root-file witness, and the non-vacuity of the hypotheses of all 42 library theorems: **95,389 exact rational checks, all passing**. I found no mathematical error and no false numerical value. All nine references check out.

Three issues need author revision before approval:

- **P1-1.** In the coverage game, every internally stable coalition is held together only by indifference. In the whole stable region, `I_k = O(h_{k-1}) = 1`, and staying is never strictly better than exiting. The body says this in two sentences. The Abstract and Introduction still present the result as a floor that is "self-enforcing" and a clawback that "prevents exit", with no qualifier. Under any strict-stability notion, or with any ε membership cost, no proper coalition is ever stable in this model. Readers need to see that in the headline statements.
- **P2-1.** The formalization-scope disclosure (§10 and Table 3) does not list several steps that the theorem statements rely on but Lean does not prove. Examples are the cooperative benchmark in Theorem 2, the "only if" direction of the small-country premium in Theorem 3, and the hardware/software independence in Theorem 6.
- **P2-2.** The comparative static "increasing N strictly erodes receipts" depends on the chosen corridor normalization: per-corridor cost `Nγ f²/2` and capacity `M/(N−1)`. This normalization bounds aggregate outflow sensitivity in N. The paper should say so.

---

## 2. Lean & Build Audit Table

| Item | Check performed | Result |
|---|---|---|
| Toolchain | `lean --version` after `source env.sh` | Lean 4.33.1 (commit 819816b2), matches `lean-toolchain` ✅ |
| Build | `source env.sh && nice -n 15 lake build --offline` | `Build completed successfully (1000 jobs)`, exit 0 ✅ |
| Warnings / errors | Fresh `lake env lean` on `Core`, `Mobile`, `Haven`, `Treaty` and the root file (forces re-elaboration and avoids cached oleans) | rc=0, **no output** (0 errors, 0 warnings) for all 5 files ✅ |
| Forbidden tokens | grep `sorry│admit│axiom│native_decide│unsafe│implemented_by│partial│opaque│set_option│@[extern]` plus any `@[...]` attribute in every `.lean` file | No matches ✅ |
| Declaration inventory | All `theorem/lemma/def/abbrev/instance/example/structure/notation/macro` in the library | 50 `theorem`s, 11 `def`s (`pay, br, Best, rate, hardware, clip, haven, flow, outside, inside, friction`; `Best` is a Prop def). No `lemma`, `example`, `instance` or `private` ✅ |
| Theorem set vs `Audit.lean` vs `lean_check.log` | Sorted set diff | 50 = 50 = 50, identical ✅ |
| `#print axioms` (independent) | My own scratch audit file: all 50 theorems plus defs `pay`, `haven` | 52/52 report exactly `[propext, Classical.choice, Quot.sound]` ✅ |
| `lakefile.toml` | Options and name | `name = "compute_tax_competition"`, `autoImplicit = false`, `relaxedAutoImplicit = false`, mathlib `rev = "v4.33.1"` ✅ |
| `lake-manifest.json` | Package name and template leftovers | `"name": "compute_tax_competition"`, mathlib `inputRev v4.33.1` (rev 0df444a3). No template names ✅ |
| Mapping completeness | Table 3 vs declared theorems | All 42 library theorems mapped. The 8 root-file examples are named in §10 ✅ |
| Author audit script | Read `audit.py` | Sound for this code base. Its regex `^theorem (\w+)` would miss `lemma`, attribute-prefixed or indented theorems (none exist now; Minor M7) |

---

## 3. Theorem-by-Theorem Mathematical & Statement-Fidelity Audit

Notation: ✅ = paper statement matches Lean (up to disclosed paper-only steps); ⚠ = fidelity or disclosure gap (finding number given).

### Lemma 1 (global best response), Core: `feasible`, `strictBR`, `best_iff`, `curvature`
- `best_iff (T,A,C>0) : Best T A C x ↔ x = br T A C`. `Best` is **global** on `[0,T]`. `strictBR` gives strict inferiority of every other feasible rate, so "unique maximizer, strictly better than every other feasible rate" is exactly formalized ✅.
- The zero tail (`z ≥ A`), the capacity kink `A−C`, the vertex `A/2` and the cap `T` are all covered by the case split in `strictBR` ✅.
- The independent run reproduces the argmax on 743 `(T,A,C)` triples. These include the degenerate cases where the kink coincides with the vertex (`C = A/2`) and the cap equals the vertex.
- `curvature` is a true identity, but no proof uses it (Minor M4).

### Theorem 2 (symmetric N-country game), Mobile
- Flow rule: `f = clip_w((t_j−t_i)/(Nγ))` is the maximizer of `(t_j−t_i)f − Nγf²/2` on `|f|≤w` ✅. Conservation: `conserve` and `conservedClips` (oddness of `clip`, `balanced`) ✅.
- Deviation identity: `(N−1)·clip_w(y) = clip_M((N−1)y)` (paper step, disclosed). Then `deviation` gives `z[M+clip_M(d(r−z))] = d·P(z;b+r,2b)` ✅. I checked this independently against the full N-tuple raw allocation at 6 points per configuration.
- `symmetric : Best T (b+x) C x ↔ x = min T b` (with `b<C`, instantiated at `C=2b`). This gives existence and uniqueness among symmetric profiles. `strictBR` gives strictness ✅.
- `R* = M t*`: `receipts` ✅. `R_coop − R* = M max(0, T − Mγ/p)`: `erosion` proves only the uncapped branch. The cooperative benchmark (`Σ t_i m_i ≤ NMT`, which needs `m_i ≥ 0`) is **prose only** and not disclosed as such ⚠ (P2-1).
- Insolvency test: `critical (M>0, p>0, G<MT)`. It matches, with `G>0` not even needed ✅. Linear bounds: `linearBound`, `vanishing`. Half-critical failure: `arbitrarilyLarge` ✅.
- "Increasing N … strictly erodes receipts": `erosion` plus `rivals` ✅ within the model. The N-dependence comes from the normalization ⚠ (P2-2).
- Independent: global best response of player 0 against the symmetric profile, computed from the **raw N-tuple corridor payoff**, over N ∈ {2,3,4,5,10}, 4 values of M, 5 of γ and 2 of T (200 configurations). The run also rejects 5 candidate spurious symmetric equilibria per configuration, checks the insolvency test at 3 values of G with the exact boundary γ = γ_crit (solvent), and checks conservation and nonnegativity under 300 random heterogeneous profiles. As an exploratory extra (no paper claim), exact best-response dynamics for N=3 converge to the symmetric profile from 3 asymmetric starts.

### Theorem 3 (two unequal countries), Haven
- Reduction to `P(x;L+y,L+S)` and `P(y;S+x,L+S)` from the projection of `d(y−x)` onto `[−s_L,s_S]` (paper step). I re-derived it and checked it numerically from the raw projected flow ✅.
- "For every T>0 the unique Nash pair": `asymmetric` (T ≥ L) and `capped` (0 < T ≤ L) together cover all T>0, as mutual-`Best` iff statements ✅.
- Undercut and net inflow iff `T>S`: `undercut` ✅. Premium: `advantage` (uncapped, identity `(L³−S³)/(9LS)`) and `constrainedPremium` (`S<T≤(2L+S)/3`) ✅. The **"only if"** direction (for `T≤S` both normalized receipts equal `T`) is prose only and not listed ⚠ (P2-1).
- Spoiler limit, "distance S/3 for T ≥ L": `advantage` gives `x−2L/3 = S/3` and `x<L` ✅. The limit itself is disclosed as prose ✅.
- Independent: raw-flow global best responses on 108 `(s_L,s_S,γ,T)` configurations. Uniqueness is checked by showing that `φ(y)=BR_S(BR_L(y))−y` is non-increasing, since each BR is 1-Lipschitz (checked on a grid), with an isolated zero at the claimed `y`. I also checked the iff in both directions, including the `T≤S` branch. Example `(4/5,1/5)`: rates `(3/5,2/5)`, inflow `1/5`, receipts `9/20` and `4/5` ✅.

### Theorem 4 (outsider response under coverage), Treaty
- `q = min{c,(1−r)/h_k}` from `max (1−βk/N)(1−r)q − gq²/2` on `[0,c]` ✅. I re-derived it, including the normalization `g = γM/F`.
- `V(r)=r(1+q(r)) = P(r;h+1,h+hc)/h` (paper step, "rescaling payoffs"). `treatyBR`, `flowFormula` ✅.
- Matching iff `β ≥ N(1−g)/k`: `matchRate`, `coverage`, `transition` (with `β ≤ 1`, `k<N`, matching the paper) ✅.
- Rising region: `risingRegion` has hypotheses `0≤β<δ≤1`, `β < N(1−g)/k` and `g(1+2c) ≥ 1`, exactly as stated ✅. Capacity regime: `capacity` ✅. Non-monotonicity witness `7/8 → 17/20` ✅. It is realisable by a change in β (`g=1/2`, `N=5`, `k=3`, `β=10/21` gives `h=7/10`).
- Independent: the outsider's raw problem, solved by exact global maximisation, over N∈3..8, three values of c, every k, 7 values of g (including the crossing `1/(1+2c)`) and 13+ values of β each (including both cutoffs). The closed forms match everywhere. I confirmed the rising-rate claim in its region and the falling capacity-regime rate below the crossing. Below the region, I found an explicit counterexample to a universal rising-rate claim: `g=1/2`, `c=1/4`, β moving from 0 to 1/10 lowers the rate from `7/8` to `163/188`.

### Theorem 5 (exit, stability, solvency), Treaty
- `stable (0<j≤h, 0<k≤n) : outside j c ≤ inside n k h c ↔ 1 ≤ j`. `enforcement` (`1<k<n`, `0<β≤1`) is equivalent to `g ≥ 1 − β(k−1)/N` ✅. `source` covers β=0 ✅.
- `k_min`: `stableCount` (with `Nat.ceil` of a negative number being 0, so `max 2 ·` behaves correctly for g>1) ✅. `k_solv`: `solventCount` ✅. Its hypotheses (`G<1`, `1≤K`) are weaker than the paper's.
- Global exit vs stay: the defector's exit payoff is the **global** optimum `O(h_{k−1}) ≥ 1`, since matching is always feasible, and `I_k ≤ 1`. So `stable` compares global optima ✅.
- **Stability is never strict.** `I_k ≤ 1 ≤ O(h_{k−1})` always holds, so stability ⇔ `I_k = O = 1`. The independent run confirms that every stable configuration on the grid has `I_k = O = 1`. The body discloses this ("Stability at or above the cutoff is weak"). The Abstract, Introduction and Theorem 5 statement do not ⚠ (P1-1).
- Independent: brute-force stability over all k, a brute-force smallest solvent membership (k = 1..N, with k=N meaning no outsiders) compared against `k_solv`, `k_min` against brute force for β>0, and conservation `k I_k + (N−k)(1+Q) = N`. I also checked that conservation survives 200 random **heterogeneous** outsider flow vectors.

### Theorem 6 (physical anchor), Mobile
- `anchor`: global upper bound on ℝ and the threshold `4aG/B ≤ φ` ✅. Feasibility (`1/(2a) ≤ U`) and the M=0 endpoint are prose, and disclosed ✅.
- "funds G for every γ>0 exactly when φ ≥ φ*": `uniform` (needs `M,p,T>0`) ✅. Failure test: `joint` ✅.
- The independence of the hardware and software games, which gives total receipts `H + M t*`, is a modelling assumption. It is stated in §7 but not listed among the paper-only steps of §10 ⚠ (P2-1). The "unilateral guarantee" paragraph is also a prose argument (logically correct: a best response at the witness profile still falls short).
- Independent: exact maximisation of `H(u)` on `[0,U]` for three values of U in `[1/(2a),1/a]`, uniqueness for φ>0, and the guarantee iff over a 9×3×2 grid. For φ<φ* I used the explicit witness friction `p(G−H)/(2M²)`. Example: `φ*=1/2`, receipts `1/4+9/80=29/80` ✅.

### Root-file examples (`ComputeTaxCompetition.lean`)
All eight examples elaborate and use only standard axioms. Each value they assert is reproduced independently: `225/224`, `6/7`, `⌈75/22⌉=4`, `k_min=3`, `1/8000`, `7/8`, `17/20`, the threshold pair, and so on. They instantiate the main theorems at parameters that satisfy every hypothesis, so they serve as non-vacuity witnesses. The independent program also gives a satisfiable rational witness for every hypothesised library theorem (§6 of `independent.log`).

### Bibliography
| Reference | Status |
|---|---|
| Zodrow & Mieszkowski (1986) JUE 19, 356–370 | ✅ |
| Wilson (1986) JUE 19, 296–315 | ✅ |
| Bucovetsky (1991) JUE 30, 167–181 | ✅ |
| Kanbur & Keen (1993) AER 83, 877–892 | ✅ |
| Keen & Konrad (2013) Handbook of Public Economics vol. 5, ch. 5 (pp. 257–328), doi:10.1016/B978-0-444-53759-1.00005-4 | ✅ (page range could be added) |
| Korinek & Stiglitz (2019), in Agrawal, Gans & Goldfarb (eds.), U. Chicago Press | ✅ (page range could be added) |
| Devereux et al. (2021) OUP | ✅ |
| Haufler & Kato (2024) RIETI DP 24-E-051 | ✅ verified (April 2024). The framing "incomplete coverage across firms" (GMT for large MNEs only) is accurate. An arXiv version (2404.14302) also exists |
| Patel (2026) Zenodo doi:10.5281/zenodo.25260504 | DOI is registered (doi.org returns a 302 redirect to zenodo.org). I did not verify the content. It is a self-citation, framed modestly |

Prior-art framing is appropriately modest: the paper makes no priority claim for the small-country advantage.

---

## 4. Independent Verification Summary

`verify_independent.py` uses only the standard library and `fractions.Fraction`. It is written from scratch and does not import `verify_primary.py`. Output is in `independent.log`.

| Block | Method | Checks |
|---|---|---|
| Lemma 1 | Exact piecewise-quadratic global argmax (kinks plus a 48-cell mesh; each piece's quadratic fit is verified at 3 extra points, so a missed kink raises an error); grid plus 400 random triples; degenerate kink=vertex and cap=vertex cases | 1,865 |
| Theorem 2 | Raw N-tuple corridor payoffs; global BR vs the symmetric profile; spurious-equilibrium rejection; deviation identity; insolvency test with the exact boundary; conservation and nonnegativity under random profiles; cooperative bound; erosion in N; Table 1 | 6,060 |
| Theorem 2 (exploratory) | Exact BR dynamics, N=3, asymmetric starts | 363 |
| Theorem 3 | Raw projected flows; mutual global BR; uniqueness via 1-Lipschitz composition and an isolated zero; iff in both directions including T ≤ S; both premium identities; example | 9,822 |
| Theorems 4–5 | Raw cost-minimising export volumes; global outsider optimum; closed forms; matching cutoff; brute-force stability, k_min and k_solv; conservation (homogeneous and heterogeneous); rising region, capacity regime and a counterexample outside the region; Table 2; all text claims around Table 2 | 75,480 |
| Theorem 6 | Exact hardware maximisation on `[0,U]`; guarantee iff; witness friction; failure test; 29/80 example | 1,750 |
| Non-vacuity | Rational witnesses for all 42 library theorems, plus root-file values | 49 |
| **Total** | | **95,389 PASS** (assertion count, not independent proofs) |

Both tables and every numerical value in the text reproduce exactly. The values are 2/5, 1/8, 9/20, 4/5, 3/5 and 2/5 in §5, 7/8, 17/20, 225/224, 289/280, 64/63, 75/22 → 4, k_min moving from 4 to 3, and 29/80. I also re-ran the author's `verify_primary.py`, writing to scratch: its output is byte-identical to the shipped `primary.log` (`PASS 145297`).

### Release gate
| Item | Result |
|---|---|
| `pdftotext Manuscript.pdf` | 8 pages. No `??`, no undefined citations or references, no layout breakage in the text extraction. Tables are numbered 1, 2, 3 in order (README's "Table 3" reference is correct) ✅ |
| PDF in sync with source | I recompiled `manuscript.tex` with `tectonic --only-cached` in scratch. The whitespace-normalised `pdftotext` output is identical to the shipped PDF's. No TeX warnings ✅ |
| Leak scan (PDF text and strings; all shipped text files) | No `D-NNNN`, `C-NNNN`, workspace directory names, `/home/...`, Tailscale-range IPs, `boxsmall`, `omarchy`, or AI agent/model names ✅ |
| `SHA256SUMS.txt` | `sha256sum -c` passes for all 20 entries. It covers exactly the shipped files, excludes `.lake/` and itself, and there are no symlinks ✅ (see Minor M9 about the three R1 files) |
| `zenodo-metadata.json` | Valid JSON. Title, creator, license (`cc-by-4.0`), description and keywords are consistent with the manuscript ✅ |
| `LICENSE` | CC BY 4.0 for the manuscript, MIT for code, consistent with README and metadata ✅ |

---

## 5. Numbered Findings

### P0: Blockers (soundness)
None.

### P1: Substantive / claim-fidelity

**P1-1. Internal stability is never strict. The headline "self-enforcing / prevents exit" framing must disclose that it rests on indifference.**
- *Facts.* A defector can always match and earn 1, so `O(h_{k−1}) ≥ 1`. A member never earns more than its base: `I_k = 1 − (N−k)Q/k ≤ 1`. Hence `I_k ≥ O(h_{k−1}) ⇔ I_k = O(h_{k−1}) = 1`. Every internally stable coalition in this model is held only by the tie-break "Indifference suffices" (§6.2). The independent run confirms that no stable grid configuration has `I_k > O`. Under strict internal stability, or with any positive membership or administration cost, no proper coalition is ever stable, whatever β is. The paper's second distinction then becomes "matching is achievable, strict stability never is".
- *Where the paper falls short.* The Abstract ("The clawback needed to prevent exit …"), the Introduction ("one that is *self-enforcing*") and the Theorem 5 statement ("internal stability holds exactly when …", "least eligible size") present the stability cutoff without the qualifier. The only disclosure is two sentences after Theorem 5, and "at or above the cutoff" can be misread as saying strictness arises further above the cutoff.
- *Required action.*
  1. In the Abstract and Introduction, say that stability is weak: exit is deterred only up to indifference.
  2. In or right after Theorem 5, state the corollary `I_k ≥ O(h_{k−1}) ⇔ I_k = O(h_{k−1}) = 1`, and that under strict stability (or any ε>0 membership cost) no proper coalition is stable.
  3. Optional but recommended: add a one-line Lean corollary (for example `stable_iff_eq_one : outside j c ≤ inside n k h c ↔ outside j c = 1 ∧ inside n k h c = 1` under the hypotheses of `stable`) and map it in Table 3.
  4. Reword "Stability at or above the cutoff is weak" to "Whenever stability holds it is weak (both payoffs equal one)."

### P2: Clarity / packaging / disclosure

**P2-1. The formalization-scope disclosure is incomplete for steps that the numbered theorems rely on.**
§10 lists the paper-only steps as: combining identical bilateral flows, deriving routing from costs, rescaling payoffs, interpreting expenditure, the small-entrant limit, and hardware feasibility with the zero-software endpoint. The following steps are claimed inside numbered theorems but are neither proved in Lean nor listed:
- (a) **Theorem 2.** The cooperative benchmark `R_coop = MT` per country. This is the bound `Σ_i t_i m_i ≤ T Σ_i m_i = NMT`, which needs `m_i ≥ 0`. It also covers the capped branch of `R_coop − R*` (`erosion` covers only the uncapped branch).
- (b) **Theorem 3.** The "only if" half of "earns more revenue per unit of its initial base exactly when T > S" (for `T ≤ S` both normalized receipts equal `T`). `advantage` and `constrainedPremium` prove only the "if" half.
- (c) **Theorem 4/5.** The member-retention formula `I_k = 1 − (N−k)Q/k` and the outsider objective `V(r;h)=r[1+q(r;h)]`. Lean defines `inside` and `outside` directly by their closed forms, and the equivalence with the quantity model of §6.1 is prose. "Rescaling payoffs" arguably covers V but not the retention accounting.
- (d) **Theorem 6.** Independence of the hardware and software games (so total equilibrium receipts are `H + M t*`), and the "unilateral guarantee" paragraph.

*Required action.* Extend the paper-only list in §10, and preferably add a "paper-only steps" column or footnote to Table 3, so that the items above are listed explicitly. Alternatively, formalize (a) and (b): both are short.

**P2-2. The comparative static in N depends on the normalization. Disclose this.**
The per-corridor cost is `Nγf²/2` and the corridor capacity is `M/(N−1)`. As a result, aggregate outflow sensitivity is `d = (N−1)/(Nγ) ∈ [1/(2γ), 1/γ)`, which is bounded in N. The statement "increasing N … strictly erodes receipts" (§4, with Table 1 "varies the number of competitors") is therefore a bounded, normalization-specific effect: t* falls by at most a factor of 2 as N goes from 2 to ∞. Under a per-corridor cost of `γf²/2`, `d = (N−1)/γ` and erosion would be unbounded in N.
*Required action.* Add one or two sentences in §4, or in Limitations, saying that the scaling of corridor cost and capacity with N is a modelling choice, that it keeps aggregate mobility comparable across N, and that the size and limit of the N effect depend on it.

### Minor notes (non-blocking)
- **M1.** §8: "With a much larger M=1000, G=1 and γ=10⁻⁷, receipts are still only 1/8" does not state N and T. The value needs N=5 and T=1, while the Table 1 caption says M=T=1. State "N=5, T=1" explicitly.
- **M2.** Theorem 4 calls `Q` "outflow per outsider", and the next sentence calls it "inflow". Use one term, for example "leakage per outsider (member outflow to each outsider)".
- **M3.** §8: "With three members a clawback of 1/4 restores solvency". At β=1/4 and k=3 the coalition is **not** internally stable (it needs g ≥ 9/10). Add "(but not internal stability)", in line with the paper's main theme.
- **M4.** `curvature` is not used by any Lean proof. It documents the concavity sentence in the proof of Lemma 1. Either say so or drop it from the mapping.
- **M5.** `anchorExample` proves `… < 1/2` but not the exact value `29/80` quoted in §7. Consider asserting the equality.
- **M6.** Lean reuses the name `p` for φ in `hardware`/`anchor` and for `d` in `deviation`, which clashes with the paper's `p=(N−1)/N`. A sentence in §10 or renaming would help readers. `havenRise` carries an unused hypothesis `_u : 0 < c`.
- **M7.** The `audit.py` declaration regex `^theorem (\w+)` would silently skip `lemma`, `private theorem`, attribute-prefixed or indented theorems. It is correct for the current code. Consider a more robust pattern or an `#eval`-based environment enumeration.
- **M8.** README calls `verify_primary.py` "the independent Python program". It is the author's companion check, so "the rational replication program" is more accurate.
- **M9.** This R1 round adds `verify_independent.py`, `independent.log` and `REFEREE_REVIEW_R1.md` to the directory. They are not in `SHA256SUMS.txt`. Before release, either exclude them from the archive or regenerate the checksum list as the README describes.

---

## 6. What would make this an approval
Fix P1-1 (headline disclosure of weak stability, plus the corollary statement), P2-1 (complete the paper-only list, or formalize items a–b) and P2-2 (one or two sentences on the N-normalization). Then rebuild the PDF and regenerate `SHA256SUMS.txt`. No change to the existing Lean proofs is required, and all mathematics and numerics verified as correct.
