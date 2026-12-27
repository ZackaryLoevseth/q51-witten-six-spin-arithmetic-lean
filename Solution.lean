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
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (hc k hk) (by positivity)

/-- A positive denominator preserves the certificate inequality. -/
theorem cleared_newton_nonnegative (b z : ℕ) (c : ℕ → ℚ) (D f : ℚ)
    (hD : 0 < D)
    (hc : ∀ k ∈ Finset.range (b + 1), 0 ≤ c k)
    (hid : f * D = ∑ k ∈ Finset.range (b + 1), c k * (Nat.choose z k : ℚ)) :
    0 ≤ f := by
  have hs := newton_certificate_nonnegative b z c hc
  rw [← hid] at hs
  exact nonneg_of_mul_nonneg_left hs hD

#print axioms newton_certificate_nonnegative
#print axioms cleared_newton_nonnegative

/-- Exact Newton coefficients from anc/output/newton.json,
    test 2row, key (2, 0, (1, 1)). Not a certified re-generation. -/
def row2Newton (k : ℕ) : ℚ :=
  ([342014400, 600465600, 644486400, 417927600, 150854400, 23328000, 0] : List ℚ).getD k 0

theorem row2_ledger_polynomial_nonnegative (z : ℕ) :
    0 ≤ ∑ k ∈ Finset.range 7, row2Newton k * (Nat.choose z k : ℚ) := by
  apply newton_certificate_nonnegative 6 z row2Newton
  intro k hk
  have hk' : k < 7 := Finset.mem_range.mp hk
  interval_cases k <;> norm_num [row2Newton, List.getD]

/-- Section 4, pairing a numerator of (7) with the denominator at
    k' = m-2-k when m=5d-1; all arithmetic over integers to avoid
    truncated subtraction. -/
theorem paired_recurrence_factors (d m k kp : ℤ)
    (hd : 1 ≤ d) (hm : m = 5*d-1)
    (hk : 0 ≤ k) (hkp : 0 ≤ kp)
    (hpair : k+kp = m-2) :
    6*(kp+1)+4-kp%5 ≤ 6*(m-k-1)+2+k%5 := by
  omega

#print axioms row2_ledger_polynomial_nonnegative
#print axioms paired_recurrence_factors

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
  have hnewton := shift_eq_sum_fwdDiff_iter (1 : ℚ) P.eval z 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at hnewton
  rw [hnewton]
  apply Finset.sum_nonneg
  intro k _
  by_cases hk : k ≤ b
  · exact mul_nonneg (by positivity) (hcoeff k hk)
  · have hz := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
        (P := P) (n := k) (by omega)
    rw [hz]
    simp

/-- Positive denominator clearing with the actual polynomial degree and
iterated-difference hypotheses, without assuming a Newton expansion. -/
theorem cleared_certificate_nonnegative
    (P : Polynomial ℚ) (b : ℕ) (hdeg : P.natDegree ≤ b)
    (hcoeff : ∀ k ≤ b, 0 ≤ ((fwdDiff (1 : ℚ))^[k] P.eval) 0)
    (z : ℕ) (D f : ℚ) (hD : 0 < D) (hid : f * D = P.eval (z : ℚ)) :
    0 ≤ f := by
  have hf := polynomial_nonnegative_of_forward_differences P b hdeg hcoeff z
  rw [← hid] at hf
  exact nonneg_of_mul_nonneg_left hf hD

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
  classical
  constructor
  · rintro ⟨t, ht, hmt⟩
    constructor
    · intro i hi
      have hm := hmt i
      simp only [coneGenerator, ite_eq_right (not_lt.mpr hi)] at hm
      have hp := mul_nonneg ht (mul_nonneg hb.le hi)
      linarith
    · intro i j hi hj
      have hmi := hmt i
      have hmj := hmt j
      simp only [coneGenerator, ite_eq_right (not_lt.mpr hi.le),
        ite_eq_left hj] at hmi hmj
      have h1 := mul_nonneg ha.le hmi
      have h2 := mul_nonneg (mul_nonneg hb.le hi.le) hmj
      nlinarith only [h1,h2]
  · rintro ⟨h0, hcross⟩
    let S : Finset ℚ := insert 0 ((Finset.univ.filter (fun j : ι => D j < 0)).image
      (fun j => -M j / a))
    have h0S : 0 ∈ S := by simp [S]
    let t : ℚ := S.max' ⟨0,h0S⟩
    have ht : 0 ≤ t := Finset.le_max' S 0 h0S
    refine ⟨t, ht, ?_⟩
    intro i
    by_cases hi : D i < 0
    · have hiS : -M i / a ∈ S := by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩
      have hle : -M i / a ≤ t := Finset.le_max' S _ hiS
      have hm := (div_le_iff₀ ha).mp hle
      simp only [coneGenerator, ite_eq_left hi]
      nlinarith only [hm]
    · have hi0 : 0 ≤ D i := le_of_not_gt hi
      by_cases hiz : D i = 0
      · simpa [coneGenerator,hi,hiz] using h0 i hi0
      · have hip : 0 < D i := lt_of_le_of_ne hi0 (Ne.symm hiz)
        have hprod : 0 < b * D i := mul_pos hb hip
        have hupper : t ≤ M i / (b * D i) := by
          apply Finset.max'_le
          intro y hy
          rcases Finset.mem_insert.mp hy with hy0 | hy'
          · rw [hy0]
            exact div_nonneg (h0 i hi0) hprod.le
          · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy'
            have hjneg : D j < 0 := (Finset.mem_filter.mp hj).2
            apply (le_div_iff₀ hprod).mpr
            have hh := hcross i j hip hjneg
            have hh' : -M j * (b * D i) ≤ M i * a := by
              nlinarith only [hh]
            calc
              (-M j / a) * (b * D i) = (-M j * (b * D i))/a := by ring
              _ ≤ M i := (div_le_iff₀ ha).mpr hh'
        have hmul := (le_div_iff₀ hprod).mp hupper
        simp only [coneGenerator, ite_eq_right hi]
        linarith only [hmul]

/-- Closure under addition is part of the parity cone proof. -/
theorem cone_add {ι : Type*} {G M N : ι → ℚ}
    (hM : ConeMem G M) (hN : ConeMem G N) :
    ConeMem G (fun i => M i + N i) := by
  obtain ⟨t,ht,hMt⟩ := hM
  obtain ⟨s,hs,hNs⟩ := hN
  refine ⟨t+s, add_nonneg ht hs, ?_⟩
  intro i
  linarith only [hMt i,hNs i,show (t+s)*G i=t*G i+s*G i by ring]

/-- Closure under nonnegative scalar multiplication. -/
theorem cone_smul {ι : Type*} {G M : ι → ℚ} {c : ℚ}
    (hc : 0 ≤ c) (hM : ConeMem G M) : ConeMem G (fun i => c * M i) := by
  obtain ⟨t,ht,hMt⟩ := hM
  refine ⟨c*t,mul_nonneg hc ht,?_⟩
  intro i
  have h := mul_nonneg hc (hMt i)
  nlinarith only [h]

#print axioms polynomial_nonnegative_of_forward_differences
#print axioms cleared_certificate_nonnegative
#print axioms cone_mem_iff_scalar_tests
#print axioms cone_add
#print axioms cone_smul

end SixSpinCertificate
