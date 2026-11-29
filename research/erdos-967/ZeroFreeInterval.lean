import NearZero

/-!
# A certified zero-free interval for the denominators 2, 3, and 5

On the symmetric interval of radius 19π/(4 log 3), the cosine phase for the denominator 2
is at least -9/10 or that for the denominator 3 is at least -3/4. In either case the real part of the whole sum
is at least 1/60. The proof uses exact inequalities throughout.
-/

namespace Erdos967NearZero

open Complex

private theorem real_term (t : ℝ) {n : ℕ} (hn : 0 < n) :
    (term t n).re = Real.cos (t * Real.log n) / (n : ℝ) := by
  rw [term_eq_phase_div t hn]
  unfold phase
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.exp_re]
  generalize Real.log (n : ℝ) = l
  simp [Complex.mul_re, Complex.mul_im]

private theorem cos_lower_first {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 5*Real.pi/6) :
    -(9/10 : ℝ) ≤ Real.cos x := by
  have hπ := Real.pi_pos
  have h := Real.antitoneOn_cos
    (show x ∈ Set.Icc (0 : ℝ) Real.pi from ⟨hx₀, by linarith⟩)
    (show 5*Real.pi/6 ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by linarith, by linarith⟩) hx
  rw [show 5*Real.pi/6 = Real.pi - Real.pi/6 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_six] at h
  have hs : Real.sqrt 3 ≤ 9/5 := by
    have he : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  linarith

private theorem cos_lower_second {x : ℝ} (hl : 5*Real.pi/4 ≤ x) (hu : x ≤ 11*Real.pi/4) :
    -(3/4 : ℝ) ≤ Real.cos x := by
  have hπ := Real.pi_pos
  have hx : |x - 2 * Real.pi| ≤ 3 * Real.pi / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := Real.antitoneOn_cos
    (show |x - 2 * Real.pi| ∈ Set.Icc (0 : ℝ) Real.pi from ⟨abs_nonneg _, by linarith⟩)
    (show 3*Real.pi/4 ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by linarith, by linarith⟩) hx
  rw [show 3*Real.pi/4 = Real.pi - Real.pi/4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four, Real.cos_abs, Real.cos_sub_two_pi] at h
  have hs : Real.sqrt 2 ≤ 3/2 := by
    have he : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private theorem log_ratio : 3 * Real.log 2 ≤ 2 * Real.log 3 := by
  have h := Real.log_le_log (show 0 < (2 : ℝ)^3 by norm_num)
    (show (2 : ℝ)^3 ≤ (3 : ℝ)^2 by norm_num)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

private theorem log_ratio_lower : 3 * Real.log 3 ≤ 5 * Real.log 2 := by
  have h := Real.log_le_log (show 0 < (3 : ℝ)^3 by norm_num)
    (show (3 : ℝ)^3 ≤ (2 : ℝ)^5 by norm_num)
  simpa only [Real.log_pow, Nat.cast_ofNat] using h

/-- A uniform positive real-part margin, including both endpoints. -/
theorem real_part_ge_on_interval (t : ℝ) (ht : |t| ≤ 19*Real.pi/(4*Real.log 3)) :
    1/60 ≤ (1 + term t 2 + term t 3 + term t 5).re := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have l5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hs : |t| * Real.log 3 ≤ 19 * Real.pi / 4 := by
    have h := (le_div_iff₀ (show 0 < 4 * Real.log 3 by positivity)).mp ht
    linarith
  have rel := mul_le_mul_of_nonneg_left log_ratio (abs_nonneg t)
  have even_cos (l : ℝ) (hl : 0 ≤ l) : Real.cos (t*l) = Real.cos (|t| * l) := by
    have he := Real.cos_abs (t*l)
    rw [abs_mul, abs_of_nonneg hl] at he
    exact he.symm
  simp only [Complex.add_re, Complex.one_re, real_term t (n := 2) (by decide),
    real_term t (n := 3) (by decide), real_term t (n := 5) (by decide), Nat.cast_ofNat]
  rw [even_cos _ l2.le, even_cos _ l3.le, even_cos _ l5.le]
  have h5 := Real.neg_one_le_cos (|t| * Real.log 5)
  have h2min := Real.neg_one_le_cos (|t| * Real.log 2)
  have h3min := Real.neg_one_le_cos (|t| * Real.log 3)
  by_cases h2 : |t| * Real.log 2 ≤ 5*Real.pi/6
  · have hcos := cos_lower_first (mul_nonneg (abs_nonneg t) l2.le) h2
    linarith
  have hlo : 5*Real.pi/4 ≤ |t| * Real.log 3 := by linarith [lt_of_not_ge h2]
  by_cases hmid : |t| * Real.log 3 ≤ 11*Real.pi/4
  · have hcos := cos_lower_second hlo hmid
    linarith
  by_cases hupper : |t| * Real.log 3 ≤ 13*Real.pi/4
  · have hlower := mul_le_mul_of_nonneg_left log_ratio_lower (abs_nonneg t)
    have hcos := cos_lower_second (x := |t| * Real.log 2)
      (by linarith [lt_of_not_ge hmid, Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  · have hcos := cos_lower_second (x := |t| * Real.log 3 - 2*Real.pi)
      (by linarith [lt_of_not_ge hupper]) (by linarith)
    rw [Real.cos_sub_two_pi] at hcos
    linarith

theorem nonzero_on_interval (t : ℝ) (ht : |t| ≤ 19*Real.pi/(4*Real.log 3)) :
    1 + term t 2 + term t 3 + term t 5 ≠ 0 := by
  intro hz
  have h := real_part_ge_on_interval t ht
  rw [hz, Complex.zero_re] at h
  norm_num at h

#print axioms real_part_ge_on_interval
#print axioms nonzero_on_interval



/-- A rational endpoint contained in the certified interval. -/
theorem nonzero_on_rational_interval (t : ℝ) (ht : |t| ≤ 679/50) :
    1 + term t 2 + term t 3 + term t 5 ≠ 0 := by
  apply nonzero_on_interval t
  refine ht.trans ((le_div_iff₀ (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 3)] :
    0 < 4 * Real.log 3)).mpr ?_)
  linarith [Real.pi_gt_d4, Real.log_three_lt_d9]

/-- The sum of the three frequency bounds, divided by their denominators. -/
noncomputable def realPartSlope : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5

/-- A global bound for the error in replacing a point by a sample. -/
theorem abs_realPart_sub_le (t s : ℝ) :
    |(1 + term t 2 + term t 3 + term t 5).re -
      (1 + term s 2 + term s 3 + term s 5).re| ≤ realPartSlope * |t-s| := by
  let d (n : ℕ) := (Real.cos (t * Real.log n) - Real.cos (s * Real.log n)) / n
  have hd (n : ℕ) (hn : 1 < n) : |d n| ≤ Real.log n / (n : ℝ) * |t-s| := by
    have hl : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn)).le
    have h := Real.abs_cos_sub_cos_le (t*Real.log n) (s*Real.log n)
    rw [← sub_mul, abs_mul, abs_of_nonneg hl] at h
    dsimp [d]
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
    calc
      _ ≤ |t-s| * Real.log n / (n : ℝ) := div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
      _ = _ := by ring
  have he : (1 + term t 2 + term t 3 + term t 5).re -
      (1 + term s 2 + term s 3 + term s 5).re = d 2 + d 3 + d 5 := by
    simp only [Complex.add_re, Complex.one_re,
      real_term _ (n := 2) (by decide), real_term _ (n := 3) (by decide),
      real_term _ (n := 5) (by decide)]
    simp only [d, Nat.cast_ofNat]
    ring
  rw [he]
  calc
    _ ≤ |d 2 + d 3| + |d 5| := abs_add_le _ _
    _ ≤ (|d 2| + |d 3|) + |d 5| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by
      unfold realPartSlope
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add (hd 2 (by decide)) (hd 3 (by decide))) (hd 5 (by decide))

/-- A sample whose real-part margin beats the Lipschitz error certifies nonvanishing. -/
theorem nonzero_of_sample (t s : ℝ) (r : ℝ) (hr : |t-s| ≤ r)
    (hs : realPartSlope * r < (1 + term s 2 + term s 3 + term s 5).re) :
    1 + term t 2 + term t 3 + term t 5 ≠ 0 := by
  have hC : 0 ≤ realPartSlope := by
    unfold realPartSlope
    positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2),
      Real.log_pos (by norm_num : (1 : ℝ) < 3),
      Real.log_pos (by norm_num : (1 : ℝ) < 5)]
  have he := (abs_realPart_sub_le t s).trans (mul_le_mul_of_nonneg_left hr hC)
  intro hz
  rw [hz, Complex.zero_re, zero_sub, abs_neg] at he
  exact (not_le_of_gt hs) ((le_abs_self _).trans he)

#print axioms nonzero_on_rational_interval
#print axioms nonzero_of_sample

end Erdos967NearZero
