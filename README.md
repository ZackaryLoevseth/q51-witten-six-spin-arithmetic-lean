# Newton certificates and finite cone arithmetic for Witten 6-spin balancing

Companion Lean formalization for Zackary Loevseth’s manuscript *Balancing genus-zero Witten 6-spin descendant numbers*. This repository contains a **partial formalization**, not the full manuscript theorem.

## Scope

The verified results cover nonnegative finite Newton certificates, a particular exact two-row ledger polynomial, paired recurrence arithmetic, and the theorem that a polynomial with nonnegative iterated forward differences through its degree has nonnegative natural evaluations. They also cover positive denominator clearing and the equivalence and closure of the finite cone under addition and nonnegative scalar multiplication.

**Not formalized:** The geometric Witten classes, recursion identities, full coefficient ledger, degree bound, matrix transfer and complete balancing theorem are not formalized.

No priority or novelty claim is asserted for these supporting formalizations.

## Exact proof targets

- `newton_certificate_nonnegative`
- `cleared_newton_nonnegative`
- `row2_ledger_polynomial_nonnegative`
- `paired_recurrence_factors`
- `SixSpinCertificate.polynomial_nonnegative_of_forward_differences`
- `SixSpinCertificate.cleared_certificate_nonnegative`
- `SixSpinCertificate.cone_mem_iff_scalar_tests`
- `SixSpinCertificate.cone_add`
- `SixSpinCertificate.cone_smul`

## Verification

All 9 selected Solution declarations were independently compiled in the pinned Linux Lean environment; only the three standard Lean axioms appear in their dependency reports. Challenge contains statement placeholders and is not a proof. See [verification/README.md](verification/README.md) and [axiom reports](verification/solution-axioms.log). Official Palomar full mechanical workflow is configured separately; its actual run status must be consulted.

## Reproduce

With Lean v4.37.0-rc1 and pinned Mathlib, run `lake exe cache get` then `lake build`. Challenge and Solution are separate modules.

## Authorship and AI assistance

Zackary Loevseth designed the AI research and verification workflow and is responsible for the companion manuscript and this formalization. Codex agents wrote and ported the Lean proofs, compared scope with the manuscript, and ran the pinned compiler and axiom checks. This record does not claim human line-by-line verification of the Lean code or peer review.

Apache-2.0 (Lean code and this repository).
