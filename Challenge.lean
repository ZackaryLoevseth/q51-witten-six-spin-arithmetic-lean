module

public import Mathlib

@[expose] public section

open BigOperators

/-- Section 6, Newton/binomial certificate sign step: if finite Newton coefficients
    are nonnegative, their expansion is nonnegative at every natural argument.
    This theorem assumes the supplied coefficients and expansion identity. -/
theorem newton_certificate_nonnegative (b z : ℕ) (c : ℕ → ℚ)
    (hc : ∀ k ∈ Finset.range (b + 1), 0 ≤ c k) :
    0 ≤ ∑ k ∈ Finset.range (b + 1), c k * (Nat.choose z k : ℚ) := by
  sorry

/-- A positive denominator preserves the certificate inequality. -/
theorem cleared_newton_nonnegative (b z : ℕ) (c : ℕ → ℚ) (D f : ℚ)
    (hD : 0 < D)
    (hc : ∀ k ∈ Finset.range (b + 1), 0 ≤ c k)
    (hid : f * D = ∑ k ∈ Finset.range (b + 1), c k * (Nat.choose z k : ℚ)) :
    0 ≤ f := by
  sorry


/-- Exact Newton coefficients from anc/output/newton.json,
    test 2row, key (2, 0, (1, 1)). Not a certified re-generation. -/
def row2Newton (k : ℕ) : ℚ :=
  ([342014400, 600465600, 644486400, 417927600, 150854400, 23328000, 0] : List ℚ).getD k 0

theorem row2_ledger_polynomial_nonnegative (z : ℕ) :
    0 ≤ ∑ k ∈ Finset.range 7, row2Newton k * (Nat.choose z k : ℚ) := by
  sorry

/-- Section 4, pairing a numerator of (7) with the denominator at
    k' = m-2-k when m=5d-1; all arithmetic over integers to avoid
    truncated subtraction. -/
theorem paired_recurrence_factors (d m k kp : ℤ)
    (hd : 1 ≤ d) (hm : m = 5*d-1)
    (hk : 0 ≤ k) (hkp : 0 ≤ kp)
    (hpair : k+kp = m-2) :
    6*(kp+1)+4-kp%5 ≤ 6*(m-k-1)+2+k%5 := by
  sorry

open BigOperators Function
open scoped fwdDiff

namespace SixSpinCertificate

/-- Section 6, exact polynomial certificate principle. This includes both
the Newton interpolation identity and the truncation via degree, through
Mathlib's checked Gregory–Newton and forward-difference theorems. -/
theorem polynomial_nonnegative_of_forward_differences
    (P : Polynomial ℚ) (b : ℕ) (hdeg : P.natDegree ≤ b)
    (hcoeff : ∀ k ≤ b, 0 ≤ ((fwdDiff (1 : ℚ))^[k] P.eval) 0)
    (z : ℕ) : 0 ≤ P.eval (z : ℚ) := by
  sorry

/-- Positive denominator clearing with the actual polynomial degree and
iterated-difference hypotheses, without assuming a Newton expansion. -/
theorem cleared_certificate_nonnegative
    (P : Polynomial ℚ) (b : ℕ) (hdeg : P.natDegree ≤ b)
    (hcoeff : ∀ k ≤ b, 0 ≤ ((fwdDiff (1 : ℚ))^[k] P.eval) 0)
    (z : ℕ) (D f : ℚ) (hD : 0 < D) (hid : f * D = P.eval (z : ℚ)) :
    0 ≤ f := by
  sorry

/-- Generator used in Section 5. Here 'a' replaces 40h, and 'b'
replaces 2h−1. For negative D entries the generator equals −a. -/
def coneGenerator {ι : Type*} (a b : ℚ) (D : ι → ℚ) (i : ι) : ℚ :=
  if D i < 0 then -a else b * D i

def ConeMem {ι : Type*} (G M : ι → ℚ) : Prop :=
  ∃ t : ℚ, 0 ≤ t ∧ ∀ i, 0 ≤ M i - t * G i

/-- Equation (8), both directions: the scalar tests are exactly cone
membership for a finite index set, the manuscript's a=40h, b=2h−1
being a specialization. -/
theorem cone_mem_iff_scalar_tests
    {ι : Type*} [Fintype ι] (D M : ι → ℚ) (a b : ℚ)
    (ha : 0 < a) (hb : 0 < b) :
    ConeMem (coneGenerator a b D) M ↔
      (∀ i, 0 ≤ D i → 0 ≤ M i) ∧
      (∀ i j, 0 < D i → D j < 0 → 0 ≤ a * M i + b * D i * M j) := by
  sorry

/-- Closure under addition is part of the parity cone proof. -/
theorem cone_add {ι : Type*} {G M N : ι → ℚ}
    (hM : ConeMem G M) (hN : ConeMem G N) :
    ConeMem G (fun i => M i + N i) := by
  sorry

/-- Closure under nonnegative scalar multiplication. -/
theorem cone_smul {ι : Type*} {G M : ι → ℚ} {c : ℚ}
    (hc : 0 ≤ c) (hM : ConeMem G M) : ConeMem G (fun i => c * M i) := by
  sorry


end SixSpinCertificate
