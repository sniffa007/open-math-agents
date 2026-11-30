import NearZero
import PhaseCaps

/-!
# A certified zero-free interval for the denominators 2, 3, and 5

On the symmetric interval of radius 19π/(4 log 3), the cosine phase for the denominator 2
is at least -9/10 or that for the denominator 3 is at least -3/4. In either case the real part of the whole sum
is at least 1/60. PhaseCaps bounds the real part of each unit phase at any zero.
The imaginary part excludes the first overlap of the individual phase bounds.
Alternating the cosine exclusions at 2 and 3 then gives nonvanishing on
the larger symmetric interval of radius 21π/(2 log 3). All bounds are exact.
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

theorem cosine_caps (t : ℝ) (hz : 1 + term t 2 + term t 3 + term t 5 = 0) :
    Real.cos (|t| * Real.log 2) ≤ -869/900 ∧
    Real.cos (|t| * Real.log 3) ≤ -559/600 ∧
    Real.cos (|t| * Real.log 5) ≤ -311/360 := by
  have hn (n : ℕ) : ‖phase t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hre (n : ℕ) (hn' : 0 < n) : (phase t n).re = Real.cos (|t| * Real.log n) := by
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n from hn'))
    have he := Real.cos_abs (t * Real.log n)
    rw [abs_mul, abs_of_nonneg hl] at he
    rw [he, phase, Complex.exp_re]
    generalize Real.log (n : ℝ) = l
    simp [Complex.mul_re, Complex.mul_im]
  simp only [term_eq_phase_div t (n := 2) (by decide),
    term_eq_phase_div t (n := 3) (by decide), term_eq_phase_div t (n := 5) (by decide),
    Nat.cast_ofNat] at hz
  simpa only [hre 2 (by decide), hre 3 (by decide), hre 5 (by decide), Nat.cast_ofNat] using
    phase_caps (hn 2) (hn 3) (hn 5) hz

/-- The phase bound at 3 extends the symmetric zero-free interval. -/
theorem nonzero_on_extended_interval (t : ℝ) (ht : |t| ≤ 39*Real.pi/(8*Real.log 3)) :
    1 + term t 2 + term t 3 + term t 5 ≠ 0 := by
  by_cases hshort : |t| ≤ 19*Real.pi/(4*Real.log 3)
  · exact nonzero_on_interval t hshort
  intro hz
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlo := (div_lt_iff₀ (show 0 < 4 * Real.log 3 by positivity)).mp (lt_of_not_ge hshort)
  have hhi := (le_div_iff₀ (show 0 < 8 * Real.log 3 by positivity)).mp ht
  let x := |t| * Real.log 3
  have hp := Real.pi_pos
  have hc := Real.antitoneOn_cos
    (show Real.pi/8 ∈ Set.Icc (0 : ℝ) Real.pi from ⟨by positivity, by linarith⟩)
    (show 5*Real.pi-x ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩)
    (show Real.pi/8 ≤ 5*Real.pi-x by dsimp [x]; linarith)
  have hs₂ : Real.sqrt 2 ≤ 10/7 := by
    have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hs₃ : Real.sqrt (2 + Real.sqrt 2) ≤ 93/50 := by
    have hs : (Real.sqrt (2 + Real.sqrt 2))^2 = 2 + Real.sqrt 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 + Real.sqrt 2)]
  rw [Real.cos_pi_div_eight] at hc
  have he : Real.cos x = -Real.cos (5*Real.pi-x) := by
    calc
      Real.cos x = Real.cos ((x-2*Real.pi)-2*Real.pi) := by
        rw [Real.cos_sub_two_pi, Real.cos_sub_two_pi]
      _ = Real.cos (Real.pi-(5*Real.pi-x)) := by congr 1; ring
      _ = _ := Real.cos_pi_sub _
  have hcap := (cosine_caps t hz).2.1
  change Real.cos x ≤ -559/600 at hcap
  linarith


private theorem imag_term (t : ℝ) {n : ℕ} (hn : 0 < n) :
    (term t n).im = -Real.sin (t * Real.log n) / (n : ℝ) := by
  rw [term_eq_phase_div t hn]
  unfold phase
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.exp_im]
  generalize Real.log (n : ℝ) = l
  simp [Complex.mul_re, Complex.mul_im]

private theorem sin_lower_between {d x : ℝ}
    (hd : 0 ≤ d) (hlo : d ≤ x) (hhi : x ≤ Real.pi-d) : Real.sin d ≤ Real.sin x := by
  have h : d ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith [Real.pi_pos], by linarith⟩
  by_cases hx : x ≤ Real.pi/2
  · exact Real.monotoneOn_sin h ⟨by linarith [Real.pi_pos], hx⟩ hlo
  rw [← Real.sin_pi_sub x]
  exact Real.monotoneOn_sin h ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)

private theorem sin_small_angles :
    3/16 ≤ Real.sin (Real.pi/16) ∧ 3/8 ≤ Real.sin (Real.pi/8) := by
  have hs₀ : Real.sqrt 2 ≤ 10/7 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num), Real.sqrt_nonneg 2]
  have hsqrt : 3/4 ≤ Real.sqrt (2-Real.sqrt 2) := by
    have he := Real.sq_sqrt (show 0 ≤ 2-Real.sqrt 2 by linarith)
    nlinarith [Real.sqrt_nonneg (2-Real.sqrt 2)]
  have hs : 3/8 ≤ Real.sin (Real.pi/8) := by
    rw [Real.sin_pi_div_eight]
    linarith
  have hsin : 0 ≤ Real.sin (Real.pi/16) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [show Real.pi / 8 = 2*(Real.pi/16) by ring, Real.sin_two_mul] at hs
  exact ⟨by nlinarith [mul_nonneg hsin (sub_nonneg.mpr (Real.cos_le_one (Real.pi/16)))],
    by rw [Real.sin_pi_div_eight]; linarith⟩

private theorem log_power_compare {a b : ℝ} (ha : 0 < a) {m n : ℕ}
    (h : a ^ m ≤ b ^ n) : (m : ℝ) * Real.log a ≤ (n : ℝ) * Real.log b := by
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos ha m) h

private theorem sine_sum_zero (t : ℝ) (hz : 1 + term t 2 + term t 3 + term t 5 = 0) :
    Real.sin (|t| * Real.log 2) / 2 + Real.sin (|t| * Real.log 3) / 3 +
      Real.sin (|t| * Real.log 5) / 5 = 0 := by
  have hi := congrArg Complex.im hz
  simp only [Complex.add_im, Complex.one_im, Complex.zero_im, imag_term t (n := 2) (by decide),
    imag_term t (n := 3) (by decide), imag_term t (n := 5) (by decide), Nat.cast_ofNat] at hi
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    linarith
  rw [abs_of_neg (lt_of_not_ge ht)]
  simp only [neg_mul, Real.sin_neg]
  linarith

/-- On the next phase interval the imaginary parts cannot cancel at a zero. -/
theorem nonzero_on_wider_interval (t : ℝ) (ht : |t| ≤ 21*Real.pi/(4*Real.log 3)) :
    1 + term t 2 + term t 3 + term t 5 ≠ 0 := by
  by_cases hshort : |t| ≤ 39*Real.pi/(8*Real.log 3)
  · exact nonzero_on_extended_interval t hshort
  intro hz
  have hlo := (div_lt_iff₀ (show 0 < 8*Real.log 3 by positivity)).mp (lt_of_not_ge hshort)
  have hhi := (le_div_iff₀ (show 0 < 4*Real.log 3 by positivity)).mp ht
  have h₂lo := mul_le_mul_of_nonneg_left
    (show 17 * Real.log 3 ≤ 27 * Real.log 2 by
      simpa only [Nat.cast_ofNat] using
        log_power_compare (a := 3) (b := 2) (m := 17) (n := 27) (by norm_num) (by norm_num))
    (abs_nonneg t)
  have h₂hi := mul_le_mul_of_nonneg_left log_ratio (abs_nonneg t)
  have h₅lo := mul_le_mul_of_nonneg_left
    (show 19 * Real.log 3 ≤ 13 * Real.log 5 by
      simpa only [Nat.cast_ofNat] using
        log_power_compare (a := 3) (b := 5) (m := 19) (n := 13) (by norm_num) (by norm_num))
    (abs_nonneg t)
  have h₅hi := mul_le_mul_of_nonneg_left
    (show 2 * Real.log 5 ≤ 3 * Real.log 3 by
      simpa only [Nat.cast_ofNat] using
        log_power_compare (a := 5) (b := 3) (m := 2) (n := 3) (by norm_num) (by norm_num))
    (abs_nonneg t)
  have hp := Real.pi_pos
  have sin_shift (x : ℝ) (n : ℕ) :
      Real.sin (x + (n : ℝ)*(2*Real.pi) + Real.pi) = -Real.sin x := by
    rw [Real.sin_add_pi, Real.sin_add_nat_mul_two_pi]
  have hsin₂ := sin_lower_between (d := Real.pi/16) (x := |t| * Real.log 2-3*Real.pi)
    (by positivity) (by linarith) (by linarith)
  have hsin₅ := sin_lower_between (d := Real.pi/8) (x := |t| * Real.log 5-7*Real.pi)
    (by positivity) (by linarith) (by linarith)
  have he₂ := sin_shift (|t| * Real.log 2-3*Real.pi) 1
  have he₅ := sin_shift (|t| * Real.log 5-7*Real.pi) 3
  rw [show |t| * Real.log 2-3*Real.pi+(1 : ℕ)*(2*Real.pi)+Real.pi =
    |t| * Real.log 2 by push_cast; ring] at he₂
  rw [show |t| * Real.log 5-7*Real.pi+(3 : ℕ)*(2*Real.pi)+Real.pi =
    |t| * Real.log 5 by push_cast; ring] at he₅
  have hc₃ := (cosine_caps t hz).2.1
  have hs₃ : Real.sin (|t| * Real.log 3) ≤ 1/2 := by
    by_contra! hs
    have hc : (9/10 : ℝ) ≤ -Real.cos (|t| * Real.log 3) := by linarith
    have hcosSq := (sq_le_sq₀ (by norm_num) (by linarith [hc])).mpr hc
    have hsinSq := (sq_le_sq₀ (by norm_num) (by linarith [hs])).mpr hs.le
    nlinarith [Real.sin_sq_add_cos_sq (|t| * Real.log 3)]
  have hsum := sine_sum_zero t hz
  obtain ⟨hb₂, hb₅⟩ := sin_small_angles
  linarith

private theorem cos_lower_on_even_turn {x : ℝ} (n : ℕ)
    (hlo : 5 * Real.pi / 4 + n * (2 * Real.pi) ≤ x)
    (hhi : x ≤ 11 * Real.pi / 4 + n * (2 * Real.pi)) :
    -(3/4 : ℝ) ≤ Real.cos x := by
  have h := cos_lower_second (x := x - n * (2 * Real.pi)) (by linarith) (by linarith)
  rw [← Real.cos_add_nat_mul_two_pi (x - n * (2 * Real.pi)) n, sub_add_cancel] at h
  exact h

/-- Alternating the phase exclusions at 2 and 3 gives a contiguous larger interval. -/
theorem nonzero_on_phase_gap (t : ℝ) (ht : |t| ≤ 21 * Real.pi / (2 * Real.log 3)) :
    1 + term t 2 + term t 3 + term t 5 ≠ 0 := by
  by_cases hshort : |t| ≤ 21 * Real.pi / (4 * Real.log 3)
  · exact nonzero_on_wider_interval t hshort
  intro hz
  have hl := (div_lt_iff₀ (show 0 < 4 * Real.log 3 by positivity)).mp (lt_of_not_ge hshort)
  have hu := (le_div_iff₀ (show 0 < 2 * Real.log 3 by positivity)).mp ht
  have h₂lo := mul_le_mul_of_nonneg_left
    (show 17 * Real.log 3 ≤ 27 * Real.log 2 by
      simpa only [Nat.cast_ofNat] using
        log_power_compare (a := 3) (b := 2) (m := 17) (n := 27) (by norm_num) (by norm_num))
    (abs_nonneg t)
  have h₂hi := mul_le_mul_of_nonneg_left
    (show 30 * Real.log 2 ≤ 19 * Real.log 3 by
      simpa only [Nat.cast_ofNat] using
        log_power_compare (a := 2) (b := 3) (m := 30) (n := 19) (by norm_num) (by norm_num))
    (abs_nonneg t)
  have hp := Real.pi_pos
  obtain ⟨hc₂, hc₃, _⟩ := cosine_caps t hz
  by_cases hfirst : |t| * Real.log 3 ≤ 15 * Real.pi / 2
  · have h := cos_lower_on_even_turn (x := |t| * Real.log 2) 1
      (by norm_num; linarith) (by norm_num; linarith)
    linarith
  by_cases hsecond : |t| * Real.log 3 ≤ 35 * Real.pi / 4
  · have h := cos_lower_on_even_turn (x := |t| * Real.log 3) 3
      (by norm_num; linarith [lt_of_not_ge hfirst]) (by norm_num; linarith)
    linarith
  · have h := cos_lower_on_even_turn (x := |t| * Real.log 2) 2
      (by norm_num; linarith [lt_of_not_ge hsecond]) (by norm_num; linarith)
    linarith

#print axioms nonzero_on_phase_gap

#print axioms nonzero_on_wider_interval

#print axioms cosine_caps
#print axioms nonzero_on_extended_interval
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
