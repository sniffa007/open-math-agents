import TorusDensity

/-!
# Arbitrarily small Erdős–Ingham sums for the denominators 2, 3, and 5

Kronecker density for a finite torus is proved in TorusDensity. The
arithmetic step applies it to the logarithms of the three distinct primes.
The explicit cancellation of three unit phases then gives values of the
actual sum arbitrarily close to zero.

The logarithmic independence proof is adapted from the project's checked
proofs/Erdos967.erdos_967.variants.two_three_five.R1.H2.lean.
Problem source: https://www.erdosproblems.com/967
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

/-- Coordinatewise approximation by the actual phases, supplied below by the formalized Kronecker theorem. -/
def PhaseApproximation : Prop :=
  ∀ u v w : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
    ∀ ε : ℝ, 0 < ε → ∃ t : ℝ,
      ‖phase t 2 - u‖ < ε ∧ ‖phase t 3 - v‖ < ε ∧ ‖phase t 5 - w‖ < ε

/-- The geometric and norm estimates transfer phase approximation to small values's theorem. -/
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

-- The arithmetic proof below is adapted from the project proof of
-- Erdos967.erdos_967.variants.two_three_five.R1.H2.
namespace LogIndependence

theorem vq (p n : ℕ) [Fact p.Prime] (h : ¬ p ∣ n) : padicValRat p (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h, Nat.cast_zero]

theorem vs (p : ℕ) [hp : Fact p.Prime] : padicValRat p (p : ℚ) = 1 :=
  padicValRat.self hp.out.one_lt

theorem val (p : ℕ) [Fact p.Prime] (a b c : ℤ) :
    padicValRat p (((2 : ℕ) : ℚ) ^ a * ((3 : ℕ) : ℚ) ^ b * ((5 : ℕ) : ℚ) ^ c) =
      a * padicValRat p ((2 : ℕ) : ℚ) + b * padicValRat p ((3 : ℕ) : ℚ) +
        c * padicValRat p ((5 : ℕ) : ℚ) := by
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h3 : ((3 : ℕ) : ℚ) ≠ 0 := by norm_num
  have h5 : ((5 : ℕ) : ℚ) ≠ 0 := by norm_num
  rw [padicValRat.mul (mul_ne_zero (zpow_ne_zero a h2) (zpow_ne_zero b h3)) (zpow_ne_zero c h5),
    padicValRat.mul (zpow_ne_zero a h2) (zpow_ne_zero b h3),
    padicValRat.zpow, padicValRat.zpow, padicValRat.zpow]

end LogIndependence

open LogIndependence in
theorem logarithms_independent : LinearIndependent ℚ ![Real.log 2, Real.log 3, Real.log 5] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg0
  have e0 : (![Real.log 2, Real.log 3, Real.log 5] : Fin 3 → ℝ) 0 = Real.log 2 := rfl
  have e1 : (![Real.log 2, Real.log 3, Real.log 5] : Fin 3 → ℝ) 1 = Real.log 3 := rfl
  have e2 : (![Real.log 2, Real.log 3, Real.log 5] : Fin 3 → ℝ) 2 = Real.log 5 := rfl
  have hg : (g 0 : ℝ) * Real.log 2 + (g 1 : ℝ) * Real.log 3 + (g 2 : ℝ) * Real.log 5 = 0 := by
    simpa [Fin.sum_univ_three, Rat.smul_def, e0, e1, e2] using hg0
  -- clear denominators
  have hd : ∀ i, ((g i).den : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (g i).den_ne_zero
  have hD : ((g 0).den * (g 1).den * (g 2).den : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hd 0) (hd 1)) (hd 2)
  obtain ⟨n0, hn0⟩ : ∃ n : ℤ, (n : ℚ) = g 0 * ((g 0).den * (g 1).den * (g 2).den) :=
    ⟨(g 0).num * (g 1).den * (g 2).den, by push_cast; rw [← Rat.mul_den_eq_num (g 0)]; ring⟩
  obtain ⟨n1, hn1⟩ : ∃ n : ℤ, (n : ℚ) = g 1 * ((g 0).den * (g 1).den * (g 2).den) :=
    ⟨(g 1).num * (g 0).den * (g 2).den, by push_cast; rw [← Rat.mul_den_eq_num (g 1)]; ring⟩
  obtain ⟨n2, hn2⟩ : ∃ n : ℤ, (n : ℚ) = g 2 * ((g 0).den * (g 1).den * (g 2).den) :=
    ⟨(g 2).num * (g 0).den * (g 1).den, by push_cast; rw [← Rat.mul_den_eq_num (g 2)]; ring⟩
  have c0 : (n0 : ℝ) = (g 0 : ℝ) * ((g 0).den * (g 1).den * (g 2).den : ℝ) := by
    exact_mod_cast hn0
  have c1 : (n1 : ℝ) = (g 1 : ℝ) * ((g 0).den * (g 1).den * (g 2).den : ℝ) := by
    exact_mod_cast hn1
  have c2 : (n2 : ℝ) = (g 2 : ℝ) * ((g 0).den * (g 1).den * (g 2).den : ℝ) := by
    exact_mod_cast hn2
  have hreal : (n0 : ℝ) * Real.log 2 + (n1 : ℝ) * Real.log 3 + (n2 : ℝ) * Real.log 5 = 0 := by
    rw [c0, c1, c2]
    linear_combination ((g 0).den * (g 1).den * (g 2).den : ℝ) * hg
  -- exponentiate
  have p2 : (0 : ℝ) < (2 : ℝ) ^ n0 := zpow_pos (by norm_num) n0
  have p3 : (0 : ℝ) < (3 : ℝ) ^ n1 := zpow_pos (by norm_num) n1
  have p5 : (0 : ℝ) < (5 : ℝ) ^ n2 := zpow_pos (by norm_num) n2
  have hlog : Real.log ((2 : ℝ) ^ n0 * (3 : ℝ) ^ n1 * (5 : ℝ) ^ n2) = 0 := by
    rw [Real.log_mul (mul_pos p2 p3).ne' p5.ne', Real.log_mul p2.ne' p3.ne',
      Real.log_zpow, Real.log_zpow, Real.log_zpow]
    exact hreal
  have h1 : (2 : ℝ) ^ n0 * (3 : ℝ) ^ n1 * (5 : ℝ) ^ n2 = 1 :=
    Real.eq_one_of_pos_of_log_eq_zero (mul_pos (mul_pos p2 p3) p5) hlog
  have hq : ((2 : ℕ) : ℚ) ^ n0 * ((3 : ℕ) : ℚ) ^ n1 * ((5 : ℕ) : ℚ) ^ n2 = 1 := by
    have h1' : ((((2 : ℕ) : ℚ) ^ n0 * ((3 : ℕ) : ℚ) ^ n1 * ((5 : ℕ) : ℚ) ^ n2 : ℚ) : ℝ) =
        ((1 : ℚ) : ℝ) := by
      push_cast
      exact h1
    exact Rat.cast_injective h1'
  -- valuations
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have v2 := val 2 n0 n1 n2
  have v3 := val 3 n0 n1 n2
  have v5 := val 5 n0 n1 n2
  rw [hq, padicValRat.one, vs 2, vq 2 3 (by decide), vq 2 5 (by decide)] at v2
  rw [hq, padicValRat.one, vs 3, vq 3 2 (by decide), vq 3 5 (by decide)] at v3
  rw [hq, padicValRat.one, vs 5, vq 5 2 (by decide), vq 5 3 (by decide)] at v5
  have z0 : n0 = 0 := by omega
  have z1 : n1 = 0 := by omega
  have z2 : n2 = 0 := by omega
  rw [z0, Int.cast_zero, eq_comm, mul_eq_zero] at hn0
  rw [z1, Int.cast_zero, eq_comm, mul_eq_zero] at hn1
  rw [z2, Int.cast_zero, eq_comm, mul_eq_zero] at hn2
  have g0 : g 0 = 0 := hn0.resolve_right hD
  have g1 : g 1 = 0 := hn1.resolve_right hD
  have g2 : g 2 = 0 := hn2.resolve_right hD
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2


private theorem phase_approximation : PhaseApproximation := by
  intro u v w hu hv hw ε hε
  let ω : Fin 3 → ℝ := ![Real.log 2, Real.log 3, Real.log 5]
  let q : Fin 3 → Circle :=
    ![⟨u, mem_sphere_zero_iff_norm.mpr hu⟩,
      ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩,
      ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩]
  let θ : Fin 3 → AddCircle (2 * Real.pi) := fun i => (Complex.arg (q i : ℂ) : ℝ)
  let F : (Fin 3 → AddCircle (2 * Real.pi)) → (Fin 3 → ℂ) :=
    fun z i => fourier 1 (z i)
  have hF : Continuous F := continuous_pi fun i =>
    (fourier 1).continuous.comp (continuous_apply i)
  have hcoe (a : ℝ) : fourier 1 (a : AddCircle (2 * Real.pi)) =
      Complex.exp ((a : ℂ) * I) := by
    rw [fourier_coe_apply]
    have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; positivity
    congr 1
    push_cast
    field_simp
  have hθ (i : Fin 3) : F θ i = (q i : ℂ) := by
    change fourier 1 ((Complex.arg (q i : ℂ) : ℝ) : AddCircle (2*Real.pi)) = _
    rw [hcoe, ← Circle.coe_exp, Circle.exp_arg]
  obtain ⟨δ,hδ,hnear⟩ :=
    Metric.continuousAt_iff.mp (hF.continuousAt (x := θ)) ε hε
  have hd := Erdos967Torus.denseRange_torusFlow (ω := ω) logarithms_independent
  obtain ⟨s,hs⟩ := Metric.denseRange_iff.mp hd θ δ hδ
  have hdist := hnear (by simpa [dist_comm] using hs)
  have hcoordinate (i : Fin 3) :
      ‖Complex.exp ((s * ω i : ℝ) * I) - (q i : ℂ)‖ < ε := by
    have hc := (dist_pi_lt_iff hε).mp hdist i
    change dist (fourier 1 ((s * ω i : ℝ) : AddCircle (2*Real.pi))) (F θ i) < ε at hc
    rwa [hcoe, hθ, dist_eq_norm] at hc
  refine ⟨-s, ?_, ?_, ?_⟩
  · simpa [phase, ω, q] using hcoordinate (0 : Fin 3)
  · simpa [phase, ω, q] using hcoordinate (1 : Fin 3)
  · simpa [phase, ω, q] using hcoordinate (2 : Fin 3)

/-- For denominators 2, 3, and 5 the modulus has no positive uniform lower bound. -/
theorem arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, ‖1 + term t 2 + term t 3 + term t 5‖ < ε :=
  arbitrarily_small_of_phase_approximation phase_approximation ε hε

#print axioms arbitrarily_small

/-- The infimum of the moduli of the Erdős–Ingham sum for these denominators is zero. -/
theorem infimum_modulus_eq_zero :
    sInf (Set.range fun t : ℝ => ‖1 + term t 2 + term t 3 + term t 5‖) = 0 := by
  let f : ℝ → ℝ := fun t => ‖1 + term t 2 + term t 3 + term t 5‖
  have hbound : BddBelow (Set.range f) := ⟨0, by
    rintro _ ⟨t,rfl⟩
    exact norm_nonneg _⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty f) (by
    rintro _ ⟨t,rfl⟩
    exact norm_nonneg _))
  by_contra! hp
  obtain ⟨t,ht⟩ := arbitrarily_small _ hp
  exact (not_lt_of_ge (csInf_le hbound ⟨t,rfl⟩)) ht

#print axioms infimum_modulus_eq_zero

end Erdos967NearZero
