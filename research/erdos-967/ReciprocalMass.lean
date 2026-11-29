import Mathlib

/-!
# The finite Erdős–Ingham sum for reciprocal mass at most one

For a finite set A of integers greater than one with reciprocal sum at most one,
the function 1 + sum of n^(-1-it) over A is nonzero for every real t.

At the boundary, a zero would force every summand to point along the negative
real axis. The resulting identities for the cosine phases imply that each
smaller denominator divides each larger one. This implies that the reciprocal
sum is strictly less than one.

Problem source: https://www.erdosproblems.com/967
The project records the proof in team notes 505312, 505314, and 505315.
Checked with Lean 4.33.1 and the Mathlib revision pinned by the project.
-/

open Complex Finset

namespace Erdos967ReciprocalMass

noncomputable def reciprocalTerm (t : ℝ) (n : ℕ) : ℂ :=
  1 / (n : ℂ) ^ (1 + t * Complex.I : ℂ)

theorem norm_reciprocalTerm (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖reciprocalTerm t n‖ = 1 / (n : ℝ) := by
  simp [reciprocalTerm, Complex.norm_natCast_cpow_of_pos hn, Complex.mul_re]

theorem nonzero_of_reciprocal_mass {ι : Type*} (A : Finset ι) (a : ι → ℕ) (hA : ∀ n ∈ A, 0 < a n)
    (hmass : (∑ n ∈ A, 1 / (a n : ℝ)) < 1) (t : ℝ) :
    1 + (∑ n ∈ A, reciprocalTerm t (a n)) ≠ 0 := by
  intro hz
  have hn : ‖∑ n ∈ A, reciprocalTerm t (a n)‖ ≤ ∑ n ∈ A, 1 / (a n : ℝ) := by
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun n hn => norm_reciprocalTerm t (hA n hn))
  have he : (∑ n ∈ A, reciprocalTerm t (a n)) = -1 := by linear_combination hz
  rw [he, norm_neg, norm_one] at hn
  linarith

theorem reciprocalTerm_re (t : ℝ) {n : ℕ} (hn : 0 < n) :
    (reciprocalTerm t n).re = Real.cos (t * Real.log n) / (n : ℝ) := by
  have hz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  unfold reciprocalTerm
  rw [one_div, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_neg,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hr.le, Complex.exp_re]
  have hreal : (-(↑(Real.log n) * (1 + ↑t * I) : ℂ)).re = -Real.log n := by
    generalize Real.log (n : ℝ) = L
    simp [Complex.mul_re, Complex.mul_im]
  have himag : (-(↑(Real.log n) * (1 + ↑t * I) : ℂ)).im = -(t * Real.log n) := by
    generalize Real.log (n : ℝ) = L
    simp [Complex.mul_re, Complex.mul_im, mul_comm]
  rw [hreal, himag, Real.cos_neg, Real.exp_neg, Real.exp_log hr, div_eq_mul_inv, mul_comm]

theorem reciprocal_mass_of_dvd_chain (A : Finset ℕ)
    (hA : ∀ n ∈ A, 1 < n) (hd : ∀ x ∈ A, ∀ y ∈ A, x < y → x ∣ y) :
    (∑ n ∈ A, 1 / (n : ℝ)) < 1 := by
  classical
  have bound (S : Finset ℕ) (hS : S ⊆ A) :
      ∃ m : ℕ, 0 < m ∧ (m = 1 ∨ m ∈ S) ∧
        (∑ n ∈ S, 1 / (n : ℝ)) ≤ 1 - 1 / (m : ℝ) := by
    induction S using Finset.induction_on_max with
    | empty => exact ⟨1, by decide, Or.inl rfl, by norm_num⟩
    | insert a S hmax ih =>
      have haS : a ∉ S := fun ha => (hmax a ha).false
      have hsub : S ⊆ A := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have ha : a ∈ A := hS (mem_insert_self _ _)
      have ha2 := hA a ha
      obtain ⟨m, hm, hmem, hsum⟩ := ih hsub
      have htwo : 2 * m ≤ a := by
        rcases hmem with rfl | hmem
        · omega
        obtain ⟨k, hk⟩ := hd m (hsub hmem) a ha (hmax m hmem)
        have hk2 : 2 ≤ k := by
          by_contra! hh
          interval_cases k <;> simp_all

        calc
          2 * m ≤ k * m := Nat.mul_le_mul_right m hk2
          _ = a := by rw [hk, mul_comm]
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have htR : 2 * (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast htwo
      have hrec : 2 * (1 / (a : ℝ)) ≤ 1 / (m : ℝ) := by
        rw [le_div_iff₀ hmR]
        calc
          _ = (2 * (m : ℝ)) / (a : ℝ) := by ring
          _ ≤ 1 := (div_le_iff₀ haR).mpr (by simpa using htR)
      refine ⟨a, by omega, Or.inr (mem_insert_self _ _), ?_⟩
      rw [sum_insert haS]
      linarith
  obtain ⟨m, hm, _, hsum⟩ := bound A (fun _ h => h)
  exact hsum.trans_lt (sub_lt_self _ (one_div_pos.mpr (by exact_mod_cast hm)))

theorem dvd_of_matched_cosines {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hxy : x < y)
    {t : ℝ} (cx : Real.cos (t * Real.log x) = -1)
    (cy : Real.cos (t * Real.log y) = -1) : x ∣ y := by
  have ex (n : ℕ) (hn : 1 < n) (hc : Real.cos (t * Real.log n) = -1) :
      ∃ k : ℕ, 0 < k ∧ (k : ℝ) * Real.pi = |t| * Real.log n := by
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have habs : Real.cos (|t| * Real.log n) = -1 := by
      rw [← abs_of_pos hl, ← abs_mul, Real.cos_abs, hc]
    obtain ⟨j, hj⟩ := Real.cos_eq_neg_one_iff.mp habs
    let m : ℤ := 1 + 2*j
    have hm : (m : ℝ) * Real.pi = |t| * Real.log n := by
      push_cast [m]
      linarith only [hj]
    have hmn : 0 ≤ m := by
      have hnon : 0 ≤ (m : ℝ) * Real.pi := hm.symm ▸ mul_nonneg (abs_nonneg t) hl.le
      exact_mod_cast nonneg_of_mul_nonneg_left hnon Real.pi_pos
    have hmp : 0 < m := by dsimp [m] at *; omega
    have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmn
    exact ⟨m.toNat, by omega, hcast.symm ▸ hm⟩
  obtain ⟨a, ha, haeq⟩ := ex x hx cx
  obtain ⟨b, hb, hbeq⟩ := ex y hy cy
  have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast hx)
  have hlogy : Real.log (x : ℝ) < Real.log (y : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hxy)
  have ht : 0 < |t| := by
    have hpos : 0 < (a : ℝ) * Real.pi := mul_pos (by exact_mod_cast ha) Real.pi_pos
    rw [haeq] at hpos
    exact pos_of_mul_pos_left hpos hlogx.le
  have hab : a ≤ b := by
    have hlt : (a : ℝ) * Real.pi < (b : ℝ) * Real.pi := by
      rw [haeq, hbeq]
      exact mul_lt_mul_of_pos_left hlogy ht
    by_contra! hba
    have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba.le
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hbaR Real.pi_pos.le)) hlt
  have hlogs : (b : ℝ) * Real.log x = (a : ℝ) * Real.log y := by
    apply (mul_right_cancel₀ Real.pi_ne_zero)
    calc
      _ = ((b : ℝ) * Real.pi) * Real.log x := by ring
      _ = ((a : ℝ) * Real.pi) * Real.log y := by rw [haeq, hbeq]; ring
      _ = _ := by ring
  have hpowers : x ^ b = y ^ a := by
    have he : (x : ℝ) ^ b = (y : ℝ) ^ a := by
      rw [← Real.exp_log (show 0 < (x : ℝ) ^ b by positivity),
        ← Real.exp_log (show 0 < (y : ℝ) ^ a by positivity), Real.log_pow, Real.log_pow, hlogs]
    exact_mod_cast he
  exact (Nat.pow_dvd_pow_iff ha.ne').mp (hpowers ▸ pow_dvd_pow x hab)

theorem nonzero_at_most_unit_mass (A : Finset ℕ) (hA : ∀ n ∈ A, 1 < n)
    (hmass : (∑ n ∈ A, 1 / (n : ℝ)) ≤ 1) (t : ℝ) :
    1 + (∑ n ∈ A, reciprocalTerm t n) ≠ 0 := by
  intro hz
  have hpos (n : ℕ) (hn : n ∈ A) : 0 < n := (hA n hn).pos
  have hzsum : (∑ n ∈ A, reciprocalTerm t n) = -1 := by linear_combination hz
  have hre : (∑ n ∈ A, (reciprocalTerm t n).re) = -1 := by
    simpa using congrArg Complex.re hzsum
  have hn (n : ℕ) (h : n ∈ A) : 0 ≤ 1 / (n : ℝ) + (reciprocalTerm t n).re := by
    have he := Complex.re_le_norm (-(reciprocalTerm t n))
    rw [Complex.neg_re, norm_neg, norm_reciprocalTerm t (hpos n h)] at he
    linarith
  have hs : (∑ n ∈ A, (1 / (n : ℝ) + (reciprocalTerm t n).re)) = 0 := by
    refine le_antisymm ?_ (sum_nonneg hn)
    rw [sum_add_distrib, hre]
    linarith
  have phase (n : ℕ) (h : n ∈ A) : Real.cos (t * Real.log n) = -1 := by
    have he := (sum_eq_zero_iff_of_nonneg hn).mp hs n h
    rw [reciprocalTerm_re t (hpos n h), ← add_div] at he
    have hreal : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos n h).ne'
    have hzero := (div_eq_zero_iff.mp he).resolve_right hreal
    linarith
  have hchain : ∀ x ∈ A, ∀ y ∈ A, x < y → x ∣ y :=
    fun x hx y hy hxy => dvd_of_matched_cosines (hA x hx) (hA y hy) hxy (phase x hx) (phase y hy)
  exact nonzero_of_reciprocal_mass A id hpos (reciprocal_mass_of_dvd_chain A hA hchain) t hz

#print axioms nonzero_at_most_unit_mass

end Erdos967ReciprocalMass
