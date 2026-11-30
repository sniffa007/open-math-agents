import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Necessary torus phase bounds for a zero

At a zero of a weighted sum of unit phases with constant term 1, the norm of
the constant term plus one summand is at most the total weight of the
remaining summands. Squaring bounds the real part of the selected phase.
-/

namespace Erdos967NearZero

/-- The sum of the other weights gives a bound on the real part of one unit phase. -/
theorem phase_re_bound {u : ℂ} (hu : ‖u‖ = 1) {a R : ℝ} (hR : 0 ≤ R)
    (h : ‖1 + (a : ℂ) * u‖ ≤ R) :
    1 + a ^ 2 + 2 * a * u.re ≤ R ^ 2 := by
  have hsq := (sq_le_sq₀ (norm_nonneg _) hR).mpr h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul] at hsq
  rw [Complex.normSq_eq_norm_sq u, hu, one_pow] at hsq
  simpa [Complex.normSq_ofReal, Complex.mul_re, pow_two, mul_assoc] using hsq

/-- At a finite cancellation, selecting one phase bounds its real part in
terms of the total weight of every other summand. -/
theorem phase_re_bound_at_sum_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (u : ι → ℂ) (ha : ∀ i ∈ s, 0 ≤ a i) (hu : ∀ i ∈ s, ‖u i‖ = 1)
    {j : ι} (hj : j ∈ s) (hz : 1 + (∑ i ∈ s, (a i : ℂ) * u i) = 0) :
    1 + a j ^ 2 + 2 * a j * (u j).re ≤ (∑ i ∈ s.erase j, a i) ^ 2 := by
  classical
  have hs (i : ι) (hi : i ∈ s.erase j) : i ∈ s := Finset.mem_of_mem_erase hi
  apply phase_re_bound (hu j hj) (Finset.sum_nonneg fun i hi => ha i (hs i hi))
  rw [← Finset.sum_erase_add s (fun i => (a i : ℂ) * u i) hj] at hz
  have he : 1 + (a j : ℂ) * u j = -(∑ i ∈ s.erase j, (a i : ℂ) * u i) := by
    linear_combination hz
  rw [he, norm_neg]
  calc
    _ ≤ ∑ i ∈ s.erase j, ‖(a i : ℂ) * u i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s.erase j, a i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Complex.norm_real, abs_of_nonneg (ha i (hs i hi)), hu i (hs i hi)]
private theorem three_phase_re_bound {u v w : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hz : 1 + (a : ℂ) * u + (b : ℂ) * v + (c : ℂ) * w = 0) :
    1 + a ^ 2 + 2 * a * u.re ≤ (b + c) ^ 2 := by
  apply phase_re_bound hu (add_nonneg hb hc)
  have he : 1 + (a : ℂ) * u = -((b : ℂ) * v + (c : ℂ) * w) := by
    linear_combination hz
  rw [he, norm_neg]
  calc
    _ ≤ ‖(b : ℂ) * v‖ + ‖(c : ℂ) * w‖ := norm_add_le _ _
    _ = b + c := by simp [hv, hw, Complex.norm_real, abs_of_nonneg hb, abs_of_nonneg hc]

/-- Every cancellation on the three-prime torus is confined to these three caps. -/
theorem phase_caps {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hz : 1 + u / 2 + v / 3 + w / 5 = 0) :
    u.re ≤ -869/900 ∧ v.re ≤ -559/600 ∧ w.re ≤ -311/360 := by
  have h {u' v' w' : ℂ} {a b c : ℝ} (ha' : ‖u'‖ = 1) (hb' : ‖v'‖ = 1)
      (hc' : ‖w'‖ = 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
      (he : 1 + (a : ℂ) * u' + (b : ℂ) * v' + (c : ℂ) * w' = 0) :=
    three_phase_re_bound ha' hb' hc' hb hc he
  have h₂ := h hu hv hw (a := 1/2) (b := 1/3) (c := 1/5) (by norm_num) (by norm_num)
    (by push_cast; linear_combination hz)
  have h₃ := h hv hu hw (a := 1/3) (b := 1/2) (c := 1/5) (by norm_num) (by norm_num)
    (by push_cast; linear_combination hz)
  have h₅ := h hw hu hv (a := 1/5) (b := 1/2) (c := 1/3) (by norm_num) (by norm_num)
    (by push_cast; linear_combination hz)
  exact ⟨by linarith, by linarith, by linarith⟩

#print axioms phase_re_bound
#print axioms phase_re_bound_at_sum_zero
#print axioms phase_caps

end Erdos967NearZero
