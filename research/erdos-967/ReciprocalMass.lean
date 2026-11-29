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
Pairwise disjoint product triples give a larger bound. Each triple
a, b, a*b contributes 2/(a*b) to the permitted reciprocal sum above one.
Weighted Cauchy–Schwarz on each triple gives the bound. At equality,
the denominators other than the products form a divisibility chain.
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

/-- The three denominators associated with one pair of factors. -/
def productTriple (p : ℕ × ℕ) : Finset ℕ := {p.1, p.2, p.1 * p.2}

private noncomputable def deficit (t : ℝ) (n : ℕ) : ℝ :=
  ‖1 + phase t n‖ ^ 2 / (n : ℝ)

private theorem deficit_nonneg (t : ℝ) (n : ℕ) : 0 ≤ deficit t n := by
  unfold deficit
  positivity

private theorem productTriple_deficit (t : ℝ) (p : ℕ × ℕ)
    (ha : 1 < p.1) (hb : 1 < p.2) (hab : p.1 ≠ p.2) :
    let total := ∑ n ∈ productTriple p, deficit t n
    4 / ((p.1 : ℝ) * p.2) ≤ total ∧
      (total ≤ 4 / ((p.1 : ℝ) * p.2) → phase t p.1 = -1 ∧ phase t p.2 = -1) := by
  obtain ⟨a,b⟩ := p
  dsimp only at ha hb hab ⊢
  have hac : a ≠ a*b := by nlinarith
  have hbc : b ≠ a*b := by nlinarith
  have haR : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb.pos
  have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have habR : (a : ℝ) + b < a*b := by
    have hlarge : (3 : ℝ) ≤ a ∨ (3 : ℝ) ≤ b := by
      have : 3 ≤ a ∨ 3 ≤ b := by omega
      exact this.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
    rcases hlarge with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr h)]
  have h := phase_pair_bound (phase t a) (phase t b) (phase_norm t ha.pos)
    (phase_norm t hb.pos) (a : ℝ) (b : ℝ) haR hbR habR
  rw [← phase_mul] at h
  simpa [productTriple, deficit, hab, hac, hbc, sum_insert] using h

private theorem deficit_sum_at_zero (S : Finset ℕ) (hS : ∀ n ∈ S, 1 < n)
    (t : ℝ) (hz : 1 + (∑ n ∈ S, reciprocalTerm t n) = 0) :
    (∑ n ∈ S, deficit t n) = 2 * ((∑ n ∈ S, 1 / (n : ℝ)) - 1) := by
  have hsum : (∑ n ∈ S, reciprocalTerm t n) = -1 := by linear_combination hz
  have hre : (∑ n ∈ S, (reciprocalTerm t n).re) = -1 := by
    simpa using congrArg Complex.re hsum
  calc
    _ = ∑ n ∈ S, 2 * (1 / (n : ℝ) + (reciprocalTerm t n).re) :=
      sum_congr rfl fun n hn => phase_deficit t (hS n hn).pos
    _ = _ := by rw [← mul_sum, sum_add_distrib, hre, sub_eq_add_neg]

theorem nonzero_of_disjoint_product_triples (S : Finset ℕ) (hS : ∀ n ∈ S, 1 < n)
    (P : Finset (ℕ × ℕ)) (hsub : ∀ p ∈ P, productTriple p ⊆ S)
    (hdistinct : ∀ p ∈ P, p.1 ≠ p.2)
    (hdisj : (P : Set (ℕ × ℕ)).PairwiseDisjoint productTriple)
    (hmass : (∑ n ∈ S, 1 / (n : ℝ)) ≤
      1 + ∑ p ∈ P, 2 / ((p.1 : ℝ) * p.2)) (t : ℝ) :
    1 + (∑ n ∈ S, reciprocalTerm t n) ≠ 0 := by
  classical
  have hU : P.biUnion productTriple ⊆ S := by
    intro n hn
    obtain ⟨p, hp, hnp⟩ := mem_biUnion.mp hn
    exact hsub p hp hnp
  let prod (p : ℕ × ℕ) := p.1 * p.2
  let cost (p : ℕ × ℕ) : ℝ := 4 / ((p.1 : ℝ) * p.2)
  let total (p : ℕ × ℕ) := ∑ n ∈ productTriple p, deficit t n
  have triple (p : ℕ × ℕ) (hp : p ∈ P) :
      cost p ≤ total p ∧
        (total p ≤ cost p → phase t p.1 = -1 ∧ phase t p.2 = -1) :=
    productTriple_deficit t p (hS _ (hsub p hp (by simp [productTriple])))
      (hS _ (hsub p hp (by simp [productTriple]))) (hdistinct p hp)
  have hsum_le : (∑ p ∈ P, total p) ≤ ∑ n ∈ S, deficit t n := by
    rw [show (∑ p ∈ P, total p) = ∑ n ∈ P.biUnion productTriple, deficit t n from
      (sum_biUnion hdisj).symm]
    exact sum_le_sum_of_subset_of_nonneg hU fun n _ _ => deficit_nonneg t n
  intro hz
  have hdouble : (∑ p ∈ P, cost p) = 2 * (∑ p ∈ P, 2 / ((p.1 : ℝ) * p.2)) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [cost]; ring
  have hwhole : (∑ n ∈ S, deficit t n) ≤ ∑ p ∈ P, cost p := by
    rw [deficit_sum_at_zero S hS t hz, hdouble]
    linarith
  have heq_each (p : ℕ × ℕ) (hp : p ∈ P) : total p = cost p := by
    have hn : ∀ q ∈ P, 0 ≤ total q - cost q := fun q hq => sub_nonneg.mpr (triple q hq).1
    have he : (∑ q ∈ P, (total q - cost q)) = 0 := by
      refine le_antisymm ?_ (sum_nonneg hn)
      rw [sum_sub_distrib]
      exact sub_nonpos.mpr (hsum_le.trans hwhole)
    exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp he p hp)
  have hphase (p : ℕ × ℕ) (hp : p ∈ P) : phase t (prod p) = 1 := by
    obtain ⟨hpa,hpb⟩ := (triple p hp).2 (heq_each p hp).le
    dsimp [prod]
    rw [phase_mul, hpa, hpb]
    norm_num
  let C := P.image prod
  have hC : C ⊆ S := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact hsub p hp (by simp [prod, productTriple])
  have hinj : Set.InjOn prod (P : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    by_contra hpq
    exact (Finset.disjoint_left.mp (hdisj hp hq hpq))
      (show prod p ∈ productTriple p by simp [prod, productTriple])
      (show prod p ∈ productTriple q by rw [he]; simp [prod, productTriple])
  have hCeq : (∑ n ∈ C, deficit t n) = ∑ p ∈ P, cost p := by
    change (∑ n ∈ P.image prod, deficit t n) = _
    rw [sum_image (fun _ hp _ hq h => hinj hp hq h)]
    exact sum_congr rfl fun p hp => by
      simp [deficit, hphase p hp, prod, cost]
      norm_num
  have hzero : (∑ n ∈ S \ C, deficit t n) = 0 := by
    have he := sum_sdiff (f := deficit t) hC
    rw [hCeq] at he
    exact le_antisymm (by linarith) (sum_nonneg fun n _ => deficit_nonneg t n)
  have hneg (n : ℕ) (hn : n ∈ S \ C) : Real.cos (t * Real.log n) = -1 := by
    have he := (sum_eq_zero_iff_of_nonneg (fun n _ => deficit_nonneg t n)).mp hzero n hn
    have hnS := (mem_sdiff.mp hn).1
    change ‖1 + phase t n‖ ^ 2 / (n : ℝ) = 0 at he
    rw [phase_deficit t (hS n hnS).pos, reciprocalTerm_re t (hS n hnS).pos, ← add_div] at he
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (hS n hnS).pos.ne'
    have hzero' := (div_eq_zero_iff.mp (mul_eq_zero.mp he |>.resolve_left (by norm_num))).resolve_right hnR
    linarith
  have hchain := reciprocal_mass_of_dvd_chain (S \ C)
    (fun n hn => hS n (mem_sdiff.mp hn).1)
    (fun x hx y hy hxy => dvd_of_matched_cosines (hS x (mem_sdiff.mp hx).1)
      (hS y (mem_sdiff.mp hy).1) hxy (hneg x hx) (hneg y hy))
  have hpos (n : ℕ) (hn : n ∈ C) : 0 ≤ (reciprocalTerm t n).re := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have hpr := congrArg Complex.re (hphase p hp)
    have hnR : (0 : ℝ) < prod p := by exact_mod_cast (hS _ (hC hn)).pos
    simp [phase, Complex.mul_re] at hpr
    by_contra! hneg'
    have hlt := mul_neg_of_pos_of_neg hnR hneg'
    linarith
  have hminus : (∑ n ∈ S \ C, (reciprocalTerm t n).re) =
      -(∑ n ∈ S \ C, 1 / (n : ℝ)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun n hn => by
      rw [reciprocalTerm_re t (hS _ (mem_sdiff.mp hn).1).pos, hneg n hn, neg_div]
  have hdecomp := sum_sdiff (f := fun n => (reciprocalTerm t n).re) hC
  have hsum : (∑ n ∈ S, reciprocalTerm t n) = -1 := by linear_combination hz
  have hre : (∑ n ∈ S, (reciprocalTerm t n).re) = -1 := by
    simpa using congrArg Complex.re hsum
  rw [hminus, hre] at hdecomp
  have hnonneg := sum_nonneg hpos
  linarith

/-- The bound for one product triple, including its boundary. -/
theorem nonzero_of_product_bound (S : Finset ℕ) (hS : ∀ n ∈ S, 1 < n)
    {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (hc : a*b ∈ S)
    (hmass : (∑ n ∈ S, 1 / (n : ℝ)) ≤ 1 + 2 / ((a : ℝ) * b)) (t : ℝ) :
    1 + (∑ n ∈ S, reciprocalTerm t n) ≠ 0 := by
  apply nonzero_of_disjoint_product_triples S hS {(a,b)} _ _ _ _ t
  · intro p hp n hn
    obtain rfl : p = (a,b) := by simpa using hp
    simp [productTriple] at hn
    rcases hn with rfl | rfl | rfl <;> assumption
  · intro p hp
    obtain rfl : p = (a,b) := by simpa using hp
    exact hab
  · intro p hp q hq hpq
    have he : p = (a,b) := by simpa using hp
    have hf : q = (a,b) := by simpa using hq
    exact (hpq (he.trans hf.symm)).elim
  · simpa using hmass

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

/-- The reciprocal sum is 11/8, exactly the bound from (2,3) and (4,12). -/
theorem nonzero_two_disjoint_triples_example (t : ℝ) :
    1 + (∑ n ∈ ({2,3,4,6,12,48,72,144} : Finset ℕ), reciprocalTerm t n) ≠ 0 := by
  let P : Finset (ℕ × ℕ) := {(2,3), (4,12)}
  refine nonzero_of_disjoint_product_triples _ ?_ P ?_ ?_ ?_ ?_ t
  · intro n hn
    simp at hn
    omega
  · intro p hp
    have hp' : p = (2,3) ∨ p = (4,12) := by simpa [P] using hp
    rcases hp' with rfl | rfl <;> decide
  · intro p hp
    have hp' : p = (2,3) ∨ p = (4,12) := by simpa [P] using hp
    rcases hp' with rfl | rfl <;> decide
  · intro p hp q hq hpq
    have hp' : p = (2,3) ∨ p = (4,12) := by simpa [P] using hp
    have hq' : q = (2,3) ∨ q = (4,12) := by simpa [P] using hq
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact (hpq rfl).elim
    · decide
    · decide
    · exact (hpq rfl).elim
  · norm_num [P, sum_insert]

#print axioms nonzero_of_disjoint_product_triples
#print axioms nonzero_two_disjoint_triples_example

/-!
Weighted product triples need only satisfy a local constraint: the sum of the
weights of triples containing any one denominator is at most one. Their
weighted allowances add. The bound is inclusive, and the finite example below
certifies a strict improvement over every disjoint family for that set.
-/

/-- The sum of the weights of triples that contain the given denominator. -/
def incidentWeight (P : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => n ∈ productTriple p), w p

/-- Product triples may overlap if their total weight at every denominator is at most one. -/
theorem nonzero_of_weighted_product_triples (S : Finset ℕ) (hS : ∀ n ∈ S, 1 < n)
    (P : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (hsub : ∀ p ∈ P, productTriple p ⊆ S)
    (hdistinct : ∀ p ∈ P, p.1 ≠ p.2) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hcapacity : ∀ n ∈ S, incidentWeight P w n ≤ 1)
    (hmass : (∑ n ∈ S, 1 / (n : ℝ)) ≤
      1 + ∑ p ∈ P, w p * (2 / ((p.1 : ℝ) * p.2))) (t : ℝ) :
    1 + (∑ n ∈ S, reciprocalTerm t n) ≠ 0 := by
  classical
  let cost (p : ℕ × ℕ) : ℝ := 4 / ((p.1 : ℝ) * p.2)
  let total (p : ℕ × ℕ) := ∑ n ∈ productTriple p, deficit t n
  have htriple (p : ℕ × ℕ) (hp : p ∈ P) :
      cost p ≤ total p ∧
        (total p ≤ cost p → phase t p.1 = -1 ∧ phase t p.2 = -1) :=
    productTriple_deficit t p (hS _ (hsub p hp (by simp [productTriple])))
      (hS _ (hsub p hp (by simp [productTriple]))) (hdistinct p hp)
  have hbalance : (∑ p ∈ P, w p * total p) = ∑ n ∈ S, incidentWeight P w n * deficit t n := by
    calc
      _ = ∑ p ∈ P, ∑ n ∈ S, if n ∈ productTriple p then w p * deficit t n else 0 := by
        apply sum_congr rfl
        intro p hp
        dsimp [total]
        rw [mul_sum, ← sum_filter]
        have he : S.filter (fun n => n ∈ productTriple p) = productTriple p := by
          ext n
          exact ⟨fun hn => (mem_filter.mp hn).2, fun hn => mem_filter.mpr ⟨hsub p hp hn, hn⟩⟩
        rw [he]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        rw [incidentWeight, sum_mul, sum_filter]
  have hlocal_le : (∑ p ∈ P, w p * cost p) ≤ ∑ p ∈ P, w p * total p :=
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (htriple p hp).1 (hw p hp)
  have hslots_le : (∑ p ∈ P, w p * total p) ≤ ∑ n ∈ S, deficit t n := by
    rw [hbalance]
    exact sum_le_sum fun n hn =>
      (mul_le_mul_of_nonneg_right (hcapacity n hn) (deficit_nonneg t n)).trans_eq (one_mul _)
  intro hz
  have hdouble : (∑ p ∈ P, w p * cost p) =
      2 * (∑ p ∈ P, w p * (2 / ((p.1 : ℝ) * p.2))) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [cost]; ring
  have hwhole : (∑ n ∈ S, deficit t n) ≤ ∑ p ∈ P, w p * cost p := by
    rw [deficit_sum_at_zero S hS t hz, hdouble]
    linarith
  have hactive (p : ℕ × ℕ) (hp : p ∈ P) (hwp : 0 < w p) :
      phase t p.1 = -1 ∧ phase t p.2 = -1 := by
    have hn : ∀ q ∈ P, 0 ≤ w q * (total q - cost q) :=
      fun q hq => mul_nonneg (hw q hq) (sub_nonneg.mpr (htriple q hq).1)
    have he : (∑ q ∈ P, w q * (total q - cost q)) = 0 := by
      simp_rw [mul_sub, sum_sub_distrib]
      exact sub_eq_zero.mpr (le_antisymm (hslots_le.trans hwhole) hlocal_le)
    have hdiff := (sum_eq_zero_iff_of_nonneg hn).mp he p hp
    have htotal := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hwp.ne')
    exact (htriple p hp).2 htotal.le
  have hslack (n : ℕ) (hn : n ∈ S) : (1 - incidentWeight P w n) * deficit t n = 0 := by
    have hnonneg : ∀ m ∈ S, 0 ≤ (1 - incidentWeight P w m) * deficit t m :=
      fun m hm => mul_nonneg (sub_nonneg.mpr (hcapacity m hm)) (deficit_nonneg t m)
    have he : (∑ m ∈ S, (1 - incidentWeight P w m) * deficit t m) = 0 := by
      simp_rw [sub_mul, one_mul, sum_sub_distrib, ← hbalance]
      exact sub_eq_zero.mpr (le_antisymm (hwhole.trans hlocal_le) hslots_le)
    exact (sum_eq_zero_iff_of_nonneg hnonneg).mp he n hn
  let C := (P.filter fun p => 0 < w p).image (fun p => p.1 * p.2)
  have hC : C ⊆ S := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    exact hsub p (mem_filter.mp hp).1 (by simp [productTriple])
  have hout (n : ℕ) (hn : n ∈ S \ C) : deficit t n = 0 := by
    by_cases h : ∃ p ∈ P, n ∈ productTriple p ∧ 0 < w p
    · obtain ⟨p,hp,hnp,hwp⟩ := h
      have ⟨ha,hb⟩ := hactive p hp hwp
      simp [productTriple] at hnp
      rcases hnp with rfl | rfl | rfl
      · simp [deficit, ha]
      · simp [deficit, hb]
      · exact ((mem_sdiff.mp hn).2 (mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hwp⟩,rfl⟩)).elim
    · have hi : incidentWeight P w n = 0 := by
        apply sum_eq_zero
        intro p hp
        obtain ⟨hp,hnp⟩ := mem_filter.mp hp
        exact le_antisymm (le_of_not_gt (fun hwp => h ⟨p,hp,hnp,hwp⟩)) (hw p hp)
      simpa [hi] using hslack n (mem_sdiff.mp hn).1
  have hneg (n : ℕ) (hn : n ∈ S \ C) : Real.cos (t * Real.log n) = -1 := by
    have he := hout n hn
    have hnS := (mem_sdiff.mp hn).1
    change ‖1 + phase t n‖ ^ 2 / (n : ℝ) = 0 at he
    rw [phase_deficit t (hS n hnS).pos, reciprocalTerm_re t (hS n hnS).pos, ← add_div] at he
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (hS n hnS).pos.ne'
    have hzero' := (div_eq_zero_iff.mp (mul_eq_zero.mp he |>.resolve_left (by norm_num))).resolve_right hnR
    linarith
  have hchain := reciprocal_mass_of_dvd_chain (S \ C)
    (fun n hn => hS n (mem_sdiff.mp hn).1)
    (fun x hx y hy hxy => dvd_of_matched_cosines (hS x (mem_sdiff.mp hx).1)
      (hS y (mem_sdiff.mp hy).1) hxy (hneg x hx) (hneg y hy))
  have hpos (n : ℕ) (hn : n ∈ C) : 0 ≤ (reciprocalTerm t n).re := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have ⟨ha,hb⟩ := hactive p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    have hp' : phase t (p.1*p.2) = 1 := by rw [phase_mul, ha, hb]; norm_num
    have hpr := congrArg Complex.re hp'
    have hnR : (0 : ℝ) < (p.1*p.2 : ℕ) := by exact_mod_cast (hS _ (hC hn)).pos
    simp [phase, Complex.mul_re] at hpr
    by_contra! hneg'
    push_cast at hnR
    linarith [mul_neg_of_pos_of_neg hnR hneg']
  have hminus : (∑ n ∈ S \ C, (reciprocalTerm t n).re) =
      -(∑ n ∈ S \ C, 1 / (n : ℝ)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun n hn => by
      rw [reciprocalTerm_re t (hS _ (mem_sdiff.mp hn).1).pos, hneg n hn, neg_div]
  have hdecomp := sum_sdiff (f := fun n => (reciprocalTerm t n).re) hC
  have hsum : (∑ n ∈ S, reciprocalTerm t n) = -1 := by linear_combination hz
  have hre : (∑ n ∈ S, (reciprocalTerm t n).re) = -1 := by
    simpa using congrArg Complex.re hsum
  rw [hminus, hre] at hdecomp
  have hnonneg := sum_nonneg hpos
  linarith

def overlapExample : Finset ℕ := {2,4,5,8,10,20,23}

theorem nonzero_overlap_example (t : ℝ) :
    1 + (∑ n ∈ overlapExample, reciprocalTerm t n) ≠ 0 := by
  let P : Finset (ℕ × ℕ) := {(2,4), (2,5), (4,5)}
  refine nonzero_of_weighted_product_triples _ ?_ P (fun _ => 1/2) ?_ ?_ ?_ ?_ ?_ t
  · intro n hn
    simp [overlapExample] at hn
    omega
  · intro p hp
    have hp' : p = (2,4) ∨ p = (2,5) ∨ p = (4,5) := by simpa [P] using hp
    rcases hp' with rfl | rfl | rfl <;> decide
  · intro p hp
    have hp' : p = (2,4) ∨ p = (2,5) ∨ p = (4,5) := by simpa [P] using hp
    rcases hp' with rfl | rfl | rfl <;> decide
  · norm_num
  · intro n hn
    simp [overlapExample] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [incidentWeight, sum_filter] <;> norm_num [P, productTriple, sum_insert]
  · norm_num [overlapExample, P, sum_insert]

#print axioms nonzero_of_weighted_product_triples
#print axioms nonzero_overlap_example


private def overlapPairs : Finset (ℕ × ℕ) :=
  (overlapExample.product overlapExample).filter
    (fun p => p.1 ≠ p.2 ∧ productTriple p ⊆ overlapExample)

private theorem overlapPairs_intersect :
    ∀ p q : ↥overlapPairs, (productTriple p.val ∩ productTriple q.val).Nonempty := by
  decide

private theorem overlapPairs_min_product :
    ∀ p : ↥overlapPairs, 8 ≤ p.val.1 * p.val.2 := by
  decide

theorem overlap_example_disjoint_allowance (P : Finset (ℕ × ℕ))
    (hsub : ∀ p ∈ P, productTriple p ⊆ overlapExample)
    (hne : ∀ p ∈ P, p.1 ≠ p.2)
    (hdisj : (P : Set (ℕ × ℕ)).PairwiseDisjoint productTriple) :
    (∑ p ∈ P, 2 / ((p.1 : ℝ) * p.2)) ≤ 1/4 := by
  have hP : P ⊆ overlapPairs := by
    intro p hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, hne p hp, hsub p hp⟩
    · exact hsub p hp (by simp [productTriple])
    · exact hsub p hp (by simp [productTriple])
  have hcard : P.card ≤ 1 := card_le_one.mpr fun p hp q hq => by
    by_contra hpq
    obtain ⟨n, hn⟩ := overlapPairs_intersect ⟨p,hP hp⟩ ⟨q,hP hq⟩
    exact (Finset.disjoint_left.mp (hdisj hp hq hpq)) (mem_inter.mp hn).1 (mem_inter.mp hn).2
  calc
    _ ≤ ∑ _ ∈ P, (1/4 : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hprod : (8 : ℝ) ≤ (p.1 : ℝ) * p.2 := by
        exact_mod_cast overlapPairs_min_product ⟨p, hP hp⟩
      have hpos : 0 < (p.1 : ℝ) * p.2 := by linarith
      exact (div_le_iff₀ hpos).mpr (by linarith)
    _ ≤ _ := by
      have hcast : (P.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      simp [sum_const]
      linarith

theorem overlap_example_mass :
    (∑ n ∈ overlapExample, 1 / (n : ℝ)) = 1167 / 920 := by
  norm_num [overlapExample, sum_insert]

#print axioms overlap_example_disjoint_allowance
end Erdos967ReciprocalMass
