# Independent-order roABP certificates over F₂ — v1.1 (Dec. 31, 2026)

**Milestone B.** The entry point is `Indep.B.main_indep_order_roabp_ips_f2` in `Indep/Main.lean`. It proves the lower bound for every supplied graph cycle and every formal certificate, under the degree and mixing assumptions below. No probability estimate, successful restriction, rank estimate or certificate decomposition is a hypothesis of that theorem.

| Manuscript | SHA-256 |
|---|---|
| `IndepOrder_roABP_IPS_F2_v1_1_2026-12-31.pdf` (9 pp.) | `a3fb38ca7106cc97773d93ece4515c410952dcdb7c2699a7779488730a6f9f4d` |
| `IndepOrder_roABP_IPS_F2_v1_1_2026-12-31.tex` | `7df7fd24e0b421246886fb0c452361d30a78a729877e42ce2d3d17307c6a0faf` |

The baseline is `indep_order_roabp_lean.zip`, SHA-256 `ceb2d4e1ad9f765469f2cffb48ab349a2652e2de69609726426c9cc63821afc8`. The 24 baseline library sources, toolchain file and dependency manifest are byte-identical to their archived versions. The default Lake targets are `Indep` and `MilestoneB`. For the full development, use `import MilestoneB`.

## Statement and scope

Write N = nL, M = 6NL + 9, η = 1/12288, ρ = (η/24)√(η/2) and C₀ = ⌈16/ρ²⌉. Let F = 8(C₀+1). The explicit threshold in `Indep.B.threshold` is

    N ≥ ⌈max(13, exp((640K)²), (10000000 F)³)⌉.

For C_L ≥ 0 and L ≤ C_L log₂ N, `Indep.B.exponent` is the positive constant c = η / (1536 (C₀+1) (6 C_L+9)). Lean proves

    2^[c (M/log₂ M)^(1/3)]  ≤  max(s,W)  ≤  ∑ᵢ,ᵣ wᵢ,ᵣ.

The separate result `Indep.B.bound_in_N` gives 2^[η N^(1/3)/(192 F)] ≤ max(s,W) without the upper degree assumption. These are pointwise bounds above a conservative explicit threshold.

- `Indep.Graph.Cycle` supplies three links. Edge tags separate the graphs, while the endpoints at a common color belong to the same vertex set. Every link has injective endpoint pairs and both degree counts equal L. Its mixing hypothesis bounds the absolute deviation from L|S||U|/n by K√L√(|S||U|) for all shore subsets. The lower degree bound is L ≥ 200 ln N as in the manuscript. Width and dimension logarithms are binary.
- Graph existence, the implication from the singular value estimate to the mixing inequality and both concrete LPS instantiations remain external. This includes the nonsquare PGL₂(q) graph and the square bipartite double cover of PSL₂(q). The results apply to any family satisfying this interface. The package does not certify a prime search, a graph generator or its running time.
- `Indep.B.Var` uses tagged data edges, private bits and selectors, with proved cardinality M. Every unordered pair of incident ports is present. Each color also has a private test. The triple family uses the full Cartesian product. `P` is the multilinear representative defined by Boolean interpolation. `Q` is the raw product, including possible powers of shared variables.
- `ABP` uses positive square width with a selected source and destination. Padding realizes the usual rectangular convention. A duplicate-free, exhaustive variable list represents a permutation, and entries are unrestricted univariate polynomials. Identity layers allow unused variables. Each summand has its own entire program.
- `Certificate.identity` is an equality of multivariate polynomials over `ZMod 2`. Joint linearity is represented by one main factor per summand in the coefficient identity. The two correction families `R` and `Bv` have arbitrary polynomial entries. Neither enters the cost. The paper calls the maximum `W_tot`. The extension calls this `paperCost` and uses `W_tot` for the sum of widths. Both inequalities appear in the main conclusion.

## Proof guide

Names in this table are relative to `Indep.B` except where indicated.

| Files in `Indep/` | What is checked |
|---|---|
| `System`, `Sizes` | Actual formal generators, unsatisfiability, multilinearity, exact variable count, at most 3 + M³ + M generators and positivity of both s and W for every certificate. |
| `Affine`, `Stars`, `Paths`, `Represent` | Interpolation fixes products of disjoint sums of affine paths as formal polynomials. `Stars.primary_formula` identifies this expression with P. `Stars.primary_abp` constructs width 2^(2L), bounded by M^(2⌈C_L⌉). `Paths.triple_abp` and `Paths.boolean_abp` construct widths 8 and 1 in any order. `Stars.listing_bound` bounds arithmetic formula nodes by 33 M^(2⌈C_L⌉+1) + 17 M³ + 5M. This counts expression size with field constants as leaves. It does not time an executable compiler. |
| `Sampler`, `Law`, `Mass` | `joint` uses nested normalized finite averages over one global owner map, local count bits, independent uniform shuffles and independent pair signs. `sideEquiv` reindexes the independent edge bits. The final X and Y labels come from the shuffled orientation. Conditional on each count, `Law.sideSubset`, `Law.direct_probability`, `Law.local_pair` and `Law.independent_matching_law` give the uniform smaller-side injection law, including ties, zero pairs and leftovers. `joint_mass` applies the baseline 2N/5 Chernoff estimate to the event of an empty color. |
| `Partition`, `Specialize`, `Wiring` | The original order is split before sampling. Each of m full blocks has b opposite-graph edges. A tail with fewer than b remains. Cuts can be anywhere between the required opposite edges. `unconditional` works for every such partition. `restrictCert` specializes the exact identity and keeps the same live tags across all slices, giving the baseline rank argument with m cuts. |
| `Slots`, `LocalMGF`, `Product`, `Positions`, `Bridge` | The light-edge event fails with probability at most exp(−N/80). The conditional mean of the crossing count is at least N/1536 by exchangeability and partner counting. The Fisher–Yates and count-bit costs give local squared budget 10d, hence 30N overall. The crossing failure probability is at most exp(−N/(15·3072²)) given good owners. |
| `Counted`, `Imbalance`, `Offset` | `Z_count` identifies the same count with the crossing multigraph. `actual_imbalance` uses the surviving positions in the sliced program. After the greedy cut, flipping labels preserves the sign law. `Offset.split_sum` confines shifts to the complementary signs, including mixed-graph pairs. `orientation_bound` gives exp(−ηm/96) conditional on enough crossings. |
| `Combine`, `Main` | Write d = exp(−N/(15·3072²)) and g = exp(−ηm/96). Given good owners, mixing the two outcomes costs at most d+(1−d)g. Since exp(−N/80) ≤ dg, `total_loss` absorbs the bad-owner event. `unconditional_per_order_tail` proves failure ≤ d+g ≤ 2g in the small-width regime. `strict_dominance` proves d < g for every N > 0 and W ≥ 1. |
| `Scale`, `Large`, `Reduction`, `Main` | The rank argument forces s ≥ 2^(2m) on a common successful sample. The union bound is below one if s < exp(ηm/96)/4, yielding a contradiction. No independence of distinct orders is assumed. The case W ≥ 2^(N^(1/3)) uses width alone. The other branch uses u₀ = log₂(2W), b = ⌈C₀u₀²⌉ and m = ⌊N/b⌋. |

The abstract finite reductions in Milestone A remain available. The final proof uses the rank theorem `Indep.certificate_bound` directly on the joint sample, so the baseline conditional probability hypotheses are discharged inside the extension.

## Reproduce the checks

Lean 4.37.1 and Mathlib v4.37.1 are pinned. The Mathlib revision is `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. In an extracted copy, use Bash with Elan and the standard Mathlib cache.

```bash
set -euo pipefail
lean --version
sha256sum --check MilestoneA.sha256
mapfile -t modules < <(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' Indep.lean MilestoneB.lean Indep/*.lean | sort -u)
lake exe cache get "${modules[@]}"
lake build 2>&1 | tee build.log
if grep -E 'warning:|error:' build.log; then exit 1; fi
lake env lean CheckAxioms.lean > actual-axioms.txt
lake env lean PrintSignatures.lean > actual-signatures.txt
lake env lean Fidelity.lean > actual-fidelity.txt
diff -u Axioms.txt actual-axioms.txt
diff -u Signatures.txt actual-signatures.txt
diff -u Fidelity.txt actual-fidelity.txt
```

There are 48 component files and two import modules. The audit covers 589 source declarations comprising 340 theorems, 198 definitions, 41 abbreviations and 10 structures. These counts exclude projections, recursors and compiler-generated auxiliaries. `CheckAxioms.lean` prints each declaration's transitive axioms and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. `Signatures.txt` is the complete Lean type transcript. `Fidelity.txt` prints the key definitions, structure fields, theorem types and selected axiom dependencies.

The clean extraction test uses a temporary Lake override pointing only to cached external dependencies. All project modules are compiled from source. The archive omits package overrides, local paths, dependency trees and build products. The workflow follows the m4 build and transcript checks, with added checks for baseline hashes and the fidelity transcript. [GitHub Actions run #1](https://github.com/Vanibal93/indep-order-roabp-lean/actions/runs/52908115555) passed on commit [`abd42a2`](https://github.com/Vanibal93/indep-order-roabp-lean/commit/abd42a2d17b5e8e1faf2feb3dddeaa7832021ac0).

