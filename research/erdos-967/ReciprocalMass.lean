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

/-!
A product triple gives a stronger bound. If a, b and a*b are distinct
members of the set, the reciprocal sum may be as large as 1 + 2/(a*b).
Weighted Cauchy–Schwarz gives the bound, and the divisibility-chain
argument above excludes equality.
-/

private noncomputable def phase (t : ℝ) (n : ℕ) : ℂ := n * reciprocalTerm t n

private theorem phase_norm (t : ℝ) {n : ℕ} (hn : 0 < n) : ‖phase t n‖ = 1 := by
  rw [phase, norm_mul, Complex.norm_natCast, norm_reciprocalTerm t hn]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

private theorem phase_mul (t : ℝ) (a b : ℕ) : phase t (a*b) = phase t a * phase t b := by
  simp only [phase, reciprocalTerm, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, one_div, mul_inv_rev]
  ring

private theorem phase_deficit (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖1 + phase t n‖ ^ 2 / (n : ℝ) = 2 * (1 / (n : ℝ) + (reciprocalTerm t n).re) := by
  have hsq : Complex.normSq (phase t n) = 1 := by
    rw [Complex.normSq_eq_norm_sq, phase_norm t hn, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, hsq]
  simp only [Complex.normSq_one, one_mul, Complex.conj_re]
  have hre : (phase t n).re = (n : ℝ) * (reciprocalTerm t n).re := by
    simp [phase, Complex.mul_re]
  rw [hre]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem phase_pair_bound (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b < a*b) :
    let total := ‖1 + u‖ ^ 2 / a + (‖1 + v‖ ^ 2 / b + ‖1 + u*v‖ ^ 2 / (a*b))
    4 / (a*b) ≤ total ∧ (total ≤ 4 / (a*b) → u = -1 ∧ v = -1) := by
  let d := ‖1 + u‖
  let e := ‖1 + v‖
  have ht : ‖1 - u*v‖ ≤ d+e := by
    rw [show 1-u*v = (1+v)-v*(1+u) by ring]
    simpa [norm_mul, hv, d, e, add_comm] using norm_sub_le (1+v) (v*(1+u))
  let f (i : Fin 2) : ℝ := ![d,e] i
  let g (i : Fin 2) : ℝ := ![a,b] i
  have hg : ∀ i ∈ (univ : Finset (Fin 2)), 0 < g i := by
    intro i _
    fin_cases i <;> simp [g, ha, hb]
  have hcs := sq_sum_div_le_sum_sq_div univ f hg
  simp [Fin.sum_univ_two, f, g] at hcs
  have hcs' := (div_le_iff₀ (add_pos ha hb)).mp hcs
  have H : 0 ≤ d ^ 2 / a + e ^ 2 / b := by positivity
  have htm : ‖1-u*v‖ ^ 2 ≤ (d^2/a+e^2/b) * (a*b) := by
    calc
      _ ≤ (d+e)^2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
      _ ≤ (d^2/a+e^2/b) * (a+b) := hcs'
      _ ≤ _ := mul_le_mul_of_nonneg_left hab.le H
  have hs : ‖1-u*v‖ ^ 2 + ‖1+u*v‖ ^ 2 = 4 := by
    simp only [← Complex.normSq_eq_norm_sq]
    have hnorm : Complex.normSq (u*v) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, hu, hv]
      norm_num
    simp only [Complex.normSq_sub, Complex.normSq_add, Complex.normSq_one, hnorm]
    ring
  dsimp only
  have heq : 4 / (a*b) = ‖1-u*v‖ ^ 2 / (a*b) + ‖1+u*v‖ ^ 2 / (a*b) := by
    rw [← add_div, hs]
  have hbase := (div_le_iff₀ (mul_pos ha hb)).mpr htm
  refine ⟨by rw [heq]; dsimp [d,e] at hbase; linarith, ?_⟩
  intro hle
  have hzero : d^2/a+e^2/b = 0 := by
    by_contra hn
    have hpos : 0 < d^2/a+e^2/b := lt_of_le_of_ne H (Ne.symm hn)
    have hstrict : ‖1-u*v‖ ^ 2 < (d^2/a+e^2/b)*(a*b) :=
      ((pow_le_pow_left₀ (norm_nonneg _) ht 2).trans hcs').trans_lt
        (mul_lt_mul_of_pos_left hab hpos)
    have hh := (div_lt_iff₀ (mul_pos ha hb)).mpr hstrict
    rw [heq] at hle
    dsimp [d,e] at hh
    linarith
  have hd : d = 0 := by
    have he' : 0 ≤ e^2/b := by positivity
    have hdl : d^2/a ≤ 0 := by linarith
    have hds := (div_le_iff₀ ha).mp hdl
    nlinarith [sq_nonneg d]
  have he : e = 0 := by
    have hh : e^2/b ≤ 0 := by simpa [hd] using hzero.le
    have hes := (div_le_iff₀ hb).mp hh
    nlinarith [sq_nonneg e]
  have hdu : 1 + u = 0 := norm_eq_zero.mp hd
  have hev : 1 + v = 0 := norm_eq_zero.mp he
  exact ⟨by linear_combination hdu, by linear_combination hev⟩

theorem nonzero_of_product_bound (S : Finset ℕ) (hS : ∀ n ∈ S, 1 < n)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hc : a*b ∈ S)
    (hmass : (∑ n ∈ S, 1 / (n : ℝ)) ≤ 1 + 2 / ((a : ℝ) * b)) (t : ℝ) :
    1 + (∑ n ∈ S, reciprocalTerm t n) ≠ 0 := by
  classical
  have ha1 := hS a ha
  have hb1 := hS b hb
  have hac : a ≠ a*b := by nlinarith
  have hbc : b ≠ a*b := by nlinarith
  let T : Finset ℕ := {a,b,a*b}
  have sub : T ⊆ S := by intro n hn; simp [T] at hn; rcases hn with rfl|rfl|rfl <;> assumption
  let f (n : ℕ) := ‖1 + phase t n‖
  have haR : (0 : ℝ) < a := by exact_mod_cast ha1.pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb1.pos
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have habR : (a : ℝ) + b < a*b := by
    have hlarge : (3 : ℝ) ≤ a ∨ (3 : ℝ) ≤ b := by
      have : 3 ≤ a ∨ 3 ≤ b := by omega
      exact this.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
    rcases hlarge with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr h)]
  have pair := phase_pair_bound (phase t a) (phase t b) (phase_norm t ha1.pos)
    (phase_norm t hb1.pos) (a : ℝ) (b : ℝ) haR hbR habR
  rw [← phase_mul] at pair
  have hT : (∑ n ∈ T, f n ^ 2 / (n : ℝ)) =
      ‖1 + phase t a‖ ^ 2 / (a : ℝ) +
        (‖1 + phase t b‖ ^ 2 / (b : ℝ) + ‖1 + phase t (a*b)‖ ^ 2 / ((a : ℝ)*b)) := by
    simp [T, f, hab, hac, hbc, sum_insert]
  intro hz
  have hsum : (∑ n ∈ S, reciprocalTerm t n) = -1 := by linear_combination hz
  have hre : (∑ n ∈ S, (reciprocalTerm t n).re) = -1 := by
    simpa using congrArg Complex.re hsum
  have he : (∑ n ∈ S, f n ^ 2 / (n : ℝ)) =
      2 * ((∑ n ∈ S, 1 / (n : ℝ)) - 1) := by
    calc
      _ = ∑ n ∈ S, 2 * (1 / (n : ℝ) + (reciprocalTerm t n).re) :=
        sum_congr rfl fun n hn => phase_deficit t (hS n hn).pos
      _ = _ := by rw [← mul_sum, sum_add_distrib, hre, sub_eq_add_neg]
  have whole : (∑ n ∈ S, f n ^ 2 / (n : ℝ)) ≤ 4 / ((a : ℝ)*b) := by
    rw [he, div_eq_mul_inv]
    rw [div_eq_mul_inv] at hmass
    linarith
  have part := sum_le_sum_of_subset_of_nonneg (f := fun n => f n ^ 2 / (n : ℝ))
    sub (fun _ _ _ => by positivity)
  have ⟨hpa,hpb⟩ := pair.2 (hT ▸ (part.trans whole))
  have hpab : phase t (a*b) = 1 := by rw [phase_mul, hpa, hpb]; norm_num
  have hout : (∑ n ∈ S.erase (a*b), f n ^ 2 / (n : ℝ)) = 0 := by
    have hdecomp := sum_erase_add S (fun n => f n ^ 2 / (n : ℝ)) hc
    have hterm : f (a*b) ^ 2 / (↑(a*b) : ℝ) = 4 / ((a : ℝ)*b) := by
      simp [f, hpab]
      norm_num
    rw [hterm] at hdecomp
    exact le_antisymm (by linarith) (sum_nonneg fun _ _ => by positivity)
  have hneg (n : ℕ) (hn : n ∈ S.erase (a*b)) : Real.cos (t * Real.log n) = -1 := by
    have hzero := (sum_eq_zero_iff_of_nonneg (fun n _ => by
      positivity : ∀ n ∈ S.erase (a*b), 0 ≤ f n ^ 2 / (n : ℝ))).mp hout n hn
    have hnS := mem_of_mem_erase hn
    rw [show f n ^ 2 / (n : ℝ) = _ from phase_deficit t (hS n hnS).pos,
      reciprocalTerm_re t (hS n hnS).pos, ← add_div] at hzero
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (hS n hnS).pos.ne'
    have hz := (div_eq_zero_iff.mp (mul_eq_zero.mp hzero |>.resolve_left (by norm_num))).resolve_right hnR
    linarith
  have hchain := reciprocal_mass_of_dvd_chain (S.erase (a*b))
    (fun _ hn => hS _ (mem_of_mem_erase hn)) (fun x hx y hy hxy =>
      dvd_of_matched_cosines (hS _ (mem_of_mem_erase hx)) (hS _ (mem_of_mem_erase hy))
        hxy (hneg x hx) (hneg y hy))
  have hex : (reciprocalTerm t (a*b)).re = 1 / ((a : ℝ)*b) := by
    have hh := congrArg Complex.re hpab
    simp [phase, Complex.mul_re] at hh
    apply (eq_div_iff (mul_ne_zero haR.ne' hbR.ne')).mpr
    simpa [mul_comm] using hh
  have herase : (∑ n ∈ S.erase (a*b), (reciprocalTerm t n).re) =
      -(∑ n ∈ S.erase (a*b), 1 / (n : ℝ)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun n hn => by
      rw [reciprocalTerm_re t (hS _ (mem_of_mem_erase hn)).pos, hneg n hn, neg_div]
  have hdecomp := sum_erase_add S (fun n => (reciprocalTerm t n).re) hc
  rw [herase, hex, hre] at hdecomp
  have hpos : 0 < 1 / ((a : ℝ)*b) := by positivity
  linarith

theorem nonzero_two_three_six_thirty (t : ℝ) :
    1 + (∑ n ∈ ({2,3,6,30} : Finset ℕ), reciprocalTerm t n) ≠ 0 := by
  refine nonzero_of_product_bound _ ?_ (a := 2) (b := 3) (by decide) (by decide)
    (by decide) (by decide) ?_ t
  · intro n hn
    simp at hn
    omega
  · norm_num [sum_insert]

#print axioms nonzero_of_product_bound
#print axioms nonzero_two_three_six_thirty

theorem nonzero_boundary_example (t : ℝ) :
    1 + (∑ n ∈ ({2,3,4,6,12} : Finset ℕ), reciprocalTerm t n) ≠ 0 := by
  refine nonzero_of_product_bound _ ?_ (a := 2) (b := 3) (by decide) (by decide)
    (by decide) (by decide) ?_ t
  · intro n hn
    simp at hn
    omega
  · norm_num [sum_insert]

#print axioms nonzero_boundary_example

end Erdos967ReciprocalMass
