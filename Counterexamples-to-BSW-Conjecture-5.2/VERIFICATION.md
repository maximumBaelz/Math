# Verification report

The Lean sources in this repository were built in a fresh project directory on 16 December 2026 with the ordinary Lake configuration and a local cache of the pinned dependencies. No compiled file from the project itself was provided to the build.

| Check | Result |
| --- | --- |
| Lean | 4.33.1, compiler revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Library | All eight source modules built successfully |
| Axiom report | 117 public declarations, all checked |
| Axiom sets | 115 use only `propext`, `Classical.choice` and `Quot.sound`. Two use only `propext` and `Quot.sound` |
| Kernel replay | All eight named modules, exit status 0 |
| Manuscript | 12 A4 pages, 97 internal links with resolved destinations, no undefined cross-references or overfull or underfull boxes |

## What the checks cover

The kernel checks the formal statements with their explicit hypotheses. The axiom report lists the logical axioms used by each proof. It does not check that a particular Jacobian has the prescribed eigenvalue action or that a classical logarithm satisfies the stated normalization.

The [proof map](lean/PROOF_MAP.md) and §8 distinguish the closed dyadic limit calculation, the formal statements with hypotheses, and the mathematical arguments for applying them. The construction and normalization of the classical elliptic logarithm, the analytic subgroup theorem and the geometric description of the Catalan Jacobians are outside the Lean project.

## Repository checks

The source of the article, the PDF, the Lean proof files, the pinned dependencies, the verification script and the transcripts match the archived version of 16 December 2026 byte for byte. The original build and kernel replay produced the results above. The repository has updated reading and build instructions and refreshed SHA-256 manifests.

For a local check of the saved Lean results, run `python lean/verify.py --recorded` from the repository root. To repeat the proof checks with Lean, follow the [build instructions](lean/README.md).

The article was compiled with pdfLaTeX and all 12 pages were inspected. Each internal PDF link was checked against its destination. The log contains a notice about disabled shell escape for EPS conversion. The article uses no EPS files.
