import Mathlib

/-!
# Arbitrarily small sums for the denominators 2, 3, and 5

On the three-dimensional torus the unit phases can cancel the constant term.
The logarithms of 2, 3, and 5 are linearly independent over the rationals:
clearing denominators and exponentiating gives an integer-exponent relation
between three distinct primes, so all exponents vanish by unique factorization.
The project formalizes this independence in the H2 proof for
Erdos967.erdos_967.variants.two_three_five.R1.

Kronecker's theorem for a linear torus flow therefore makes the phases
exp(-it log 2), exp(-it log 3), and exp(-it log 5) jointly dense. It supplies
the hypothesis PhaseApproximation below. Consequently the modulus of the
actual sum has infimum zero. In this Lean file the torus density is an explicit
hypothesis. The phase cancellation and its transfer are checked by the kernel.

Reference for the density statement: Gerald Teschl, Ordinary Differential
Equations and Dynamical Systems, section 8.6, equations (8.103)–(8.104).
-/

namespace Erdos967NearZero

open Complex

/-- The phase of the normalized summand at denominator `n`. -/
noncomputable def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((-(t * Real.log n) : ℝ) * I)

noncomputable def term (t : ℝ) (n : ℕ) : ℂ :=
  1 / (n : ℂ) ^ (1 + t * I : ℂ)

theorem term_eq_phase_div (t : ℝ) {n : ℕ} (hn : 0 < n) :
    term t n = phase t n / (n : ℂ) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold term phase
  rw [one_div, cpow_def_of_ne_zero hnC, ← exp_neg, ← ofReal_natCast,
    ← ofReal_log hnR.le]
  rw [show (-(↑(Real.log n) * (1 + ↑t * I)) : ℂ) =
    (-(t * Real.log n) : ℝ) * I - (Real.log n : ℂ) by push_cast; ring]
  rw [sub_eq_add_neg, exp_add, exp_neg, ← ofReal_exp, Real.exp_log hnR, div_eq_mul_inv]

/-- An explicit zero on the torus allowing the three unit phases to vary independently. -/
theorem phase_cancellation :
    ∃ u v w : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      1 + u / 2 + v / 3 + w / 5 = 0 := by
  let y : ℝ := Real.sqrt (1/9 - (289/900 : ℝ)^2)
  have hy : y ^ 2 = 1/9 - (289/900 : ℝ)^2 := Real.sq_sqrt (by norm_num)
  let v : ℂ := ⟨-289/300, 3*y⟩
  let w : ℂ := ⟨-161/180, -5*y⟩
  have hv : ‖v‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [v]
    nlinarith
  have hw : ‖w‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [w]
    nlinarith
  refine ⟨-1, v, w, by simp, by nlinarith [norm_nonneg v], by nlinarith [norm_nonneg w], ?_⟩
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have h5 : (5 : ℂ) ≠ 0 := by norm_num
  field_simp
  apply Complex.ext <;> simp [v,w,Complex.mul_re,Complex.mul_im] <;> ring

/-- Coordinatewise approximation by the actual phases, supplied mathematically by Kronecker. -/
def PhaseApproximation : Prop :=
  ∀ u v w : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ,
      ‖phase t 2 - u‖ < ε ∧ ‖phase t 3 - v‖ < ε ∧ ‖phase t 5 - w‖ < ε

/-- The geometric and norm estimates isolate the input required from Kronecker's theorem. -/
theorem arbitrarily_small_of_phase_approximation (h : PhaseApproximation)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, ‖1 + term t 2 + term t 3 + term t 5‖ < ε := by
  obtain ⟨u,v,w,hu,hv,hw,hzero⟩ := phase_cancellation
  obtain ⟨t,h₂,h₃,h₅⟩ := h u v w hu hv hw (ε/2) (by positivity)
  refine ⟨t, ?_⟩
  rw [term_eq_phase_div t (n := 2) (by decide), term_eq_phase_div t (n := 3) (by decide),
    term_eq_phase_div t (n := 5) (by decide)]
  push_cast
  have heq : 1 + phase t 2 / 2 + phase t 3 / 3 + phase t 5 / 5 =
      (phase t 2 - u) / 2 + (phase t 3 - v) / 3 + (phase t 5 - w) / 5 := by
    linear_combination hzero
  rw [heq]
  calc
    _ ≤ ‖(phase t 2-u)/2 + (phase t 3-v)/3‖ + ‖(phase t 5-w)/5‖ := norm_add_le _ _
    _ ≤ (‖(phase t 2-u)/2‖ + ‖(phase t 3-v)/3‖) + ‖(phase t 5-w)/5‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ < ε := by
      simp only [norm_div]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      have h5 : ‖(5 : ℂ)‖ = 5 := by norm_num
      rw [h2,h3,h5]
      linarith

#print axioms phase_cancellation
#print axioms arbitrarily_small_of_phase_approximation

end Erdos967NearZero
