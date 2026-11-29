import Mathlib

namespace Erdos967Torus

open Complex Filter MeasureTheory
open scoped Topology

noncomputable def mode (ω t : ℝ) : ℂ :=
  Complex.exp ((ω : ℂ) * I * t)

private theorem mode_norm (ω t : ℝ) : ‖mode ω t‖ = 1 := by
  unfold mode
  rw [show (ω : ℂ) * I * t = ((ω*t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

noncomputable def timeAverage (f : ℝ → ℂ) (T : ℝ) : ℂ :=
  (∫ t in (0 : ℝ)..T, f t) / T

/-- An explicit O(1/T) bound for the average of a nonconstant mode. -/
theorem norm_timeAverage_mode_le (ω T : ℝ) (hω : ω ≠ 0) (hT : 0 < T) :
    ‖timeAverage (mode ω) T‖ ≤ 2 / |ω| / T := by
  have hc : (ω : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) I_ne_zero
  unfold timeAverage
  change ‖(∫ t in (0 : ℝ)..T, Complex.exp (((ω : ℂ) * I) * t)) / (T : ℂ)‖ ≤ _
  rw [integral_exp_mul_complex hc]
  simp only [norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hT]
  apply div_le_div_of_nonneg_right _ hT.le
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have h := norm_sub_le (mode ω T) (mode ω 0)
  rw [mode_norm, mode_norm] at h
  norm_num at h ⊢
  simpa [mode] using h

theorem tendsto_timeAverage_mode (ω : ℝ) (hω : ω ≠ 0) :
    Tendsto (timeAverage (mode ω)) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact norm_timeAverage_mode_le ω T hω hT
  · have h := tendsto_const_nhds (x := 2 / |ω|) |>.mul
        (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0))
    change Tendsto (fun T : ℝ => (2 / |ω|) / T) atTop (𝓝 0)
    simpa only [mul_zero, div_eq_mul_inv] using h

theorem tendsto_timeAverage_constant (c : ℂ) :
    Tendsto (timeAverage (fun _ => c)) atTop (𝓝 c) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hTC : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  simp [timeAverage, Algebra.smul_def, hTC]

#print axioms tendsto_timeAverage_mode



/-- Every finite combination of nonconstant modes has time average zero. -/
theorem tendsto_timeAverage_sum_modes {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (ω : ι → ℝ) (hω : ∀ i ∈ s, ω i ≠ 0) :
    Tendsto (timeAverage (fun t => ∑ i ∈ s, c i * mode (ω i) t)) atTop (𝓝 0) := by
  have he (T : ℝ) : timeAverage (fun t => ∑ i ∈ s, c i * mode (ω i) t) T =
      ∑ i ∈ s, c i * timeAverage (mode (ω i)) T := by
    unfold timeAverage
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_const_mul]
      ring
    · intro i _
      apply Continuous.intervalIntegrable
      unfold mode
      fun_prop
  have hm (i : ι) (hi : i ∈ s) :
      Tendsto (fun T => c i * timeAverage (mode (ω i)) T) atTop (𝓝 (0 : ℂ)) := by
    simpa using tendsto_const_nhds.mul (tendsto_timeAverage_mode (ω i) (hω i hi))
  have H := tendsto_finsetSum s hm
  simpa only [Finset.sum_const_zero] using H.congr (fun T => (he T).symm)

/-- Convergence against continuous tests of a full-support finite measure forces density. -/
theorem denseRange_of_continuous_time_tests {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [Measure.IsOpenPosMeasure μ] (g : ℝ → X)
    (h : ∀ f : C(X, ℝ),
      Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, f (g t)) / T) atTop
        (𝓝 (∫ x, f x ∂μ))) : DenseRange g := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  by_contra! hn
  let f : C(X, ℝ) := ⟨fun y => max 0 (ε - dist x y), by fun_prop⟩
  have hf0 (t : ℝ) : f (g t) = 0 := by
    change max 0 (ε - dist x (g t)) = 0
    exact max_eq_left (sub_nonpos.mpr (by simpa [dist_comm] using hn t))
  have hl := h f
  simp only [hf0, intervalIntegral.integral_zero, zero_div] at hl
  have hz := tendsto_nhds_unique hl tendsto_const_nhds
  have hpos : 0 < ∫ y, f y ∂μ := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := x) f.continuous
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ ?_
    · exact fun y => le_max_left 0 _
    · change max 0 (ε - dist x x) ≠ 0
      simpa [hε.le] using hε.ne'
  linarith

#print axioms tendsto_timeAverage_sum_modes
#print axioms denseRange_of_continuous_time_tests



/-- Uniform Lipschitz bounds extend pointwise convergence from dense tests to every test. -/
theorem tendsto_for_all_of_dense_tests {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (D : Set X) (hD : Dense D) (F : ℝ → X → Y) (L : X → Y)
    (hF : ∀ᶠ T : ℝ in atTop, ∀ x y, dist (F T x) (F T y) ≤ dist x y)
    (hL : ∀ x y, dist (L x) (L y) ≤ dist x y)
    (h : ∀ x ∈ D, Tendsto (fun T => F T x) atTop (𝓝 (L x))) :
    ∀ x, Tendsto (fun T => F T x) atTop (𝓝 (L x)) := by
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hd, hy⟩ := Metric.dense_iff.mp hD x (ε/3) (by positivity)
  have hv := Metric.tendsto_nhds.mp (h y hy) (ε/3) (by positivity)
  filter_upwards [hv, hF] with T ht hdist
  have h₁ := dist_triangle (F T x) (F T y) (L x)
  have h₂ := dist_triangle (F T y) (L y) (L x)
  have h₃ := hdist x y
  have h₄ := hL y x
  rw [dist_comm y x] at h₄
  have hd' : dist x y < ε/3 := by simpa [Metric.mem_ball, dist_comm] using hd
  linarith

#print axioms tendsto_for_all_of_dense_tests



section Monomials

open Finset Algebra Submodule Set AddCircle
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {P : ℝ}

/-- Products of the one-dimensional Fourier characters on a finite torus. -/
noncomputable def torusMonomial (k : ι → ℤ) : C(ι → AddCircle P, ℂ) :=
  ⟨fun x => ∏ i, fourier (k i) (x i),
    continuous_finsetProd _ fun i _ => (fourier (k i)).continuous.comp (continuous_apply i)⟩

private theorem monomial_zero : torusMonomial (P := P) (0 : ι → ℤ) = 1 := by
  ext x
  simp [torusMonomial]

private theorem monomial_add (a b : ι → ℤ) :
    torusMonomial (P := P) (a+b) = torusMonomial a * torusMonomial b := by
  ext x
  simp [torusMonomial, Finset.prod_mul_distrib]

private theorem monomial_neg (a : ι → ℤ) :
    torusMonomial (P := P) (-a) = star (torusMonomial a) := by
  ext x
  change (∏ i, fourier (-a i) (x i)) = star (∏ i, fourier (a i) (x i))
  simp only [fourier_neg]
  exact (map_prod (starRingEnd ℂ) _ _).symm

private noncomputable def torusAlgebra : StarSubalgebra ℂ C(ι → AddCircle P, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range torusMonomial)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (torusMonomial (ι := ι) (P := P))) ≤
      star (Algebra.adjoin ℂ (Set.range (torusMonomial (ι := ι) (P := P))))
    refine adjoin_le ?_
    rintro - ⟨n, rfl⟩
    exact subset_adjoin ⟨-n, monomial_neg n⟩

private theorem torusAlgebra_span :
    Subalgebra.toSubmodule (torusAlgebra (ι := ι) (P := P)).toSubalgebra =
      span ℂ (Set.range torusMonomial) := by
  apply adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨0, monomial_zero⟩ ?_ hx
  rintro - - - - ⟨m, rfl⟩ ⟨n, rfl⟩
  exact ⟨m+n, monomial_add m n⟩

private theorem torusAlgebra_separates [hP : Fact (0 < P)] :
    (torusAlgebra (ι := ι) (P := P)).SeparatesPoints := by
  classical
  intro x y hxy
  have hne : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨i, hi⟩ := hne
  let k : ι → ℤ := fun j => if j = i then 1 else 0
  have heval (z : ι → AddCircle P) :
      torusMonomial k z = fourier 1 (z i) := by
    change (∏ j, fourier (k j) (z j)) = _
    rw [Finset.prod_eq_single i]
    · simp [k]
    · intro j _ hji
      simp [k, hji]
    · simp
  refine ⟨_, ⟨torusMonomial k, subset_adjoin ⟨k, rfl⟩, rfl⟩, ?_⟩
  change torusMonomial k x ≠ torusMonomial k y
  rw [heval x, heval y, fourier_one, fourier_one]
  intro h
  exact hi (injective_toCircle hP.out.ne' (Subtype.ext h))

theorem dense_torus_monomials [Fact (0 < P)] :
    Dense ((span ℂ (Set.range (torusMonomial (ι := ι) (P := P)))) :
      Set C(ι → AddCircle P, ℂ)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← torusAlgebra_span]
  exact congrArg (fun A : StarSubalgebra ℂ C(ι → AddCircle P, ℂ) =>
      A.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      torusAlgebra torusAlgebra_separates)

end Monomials

#print axioms dense_torus_monomials



section Flow

open Finset AddCircle

/-- The torus trajectory with frequencies `ω`, in angle coordinates modulo 2π. -/
noncomputable def torusFlow {ι : Type*} (ω : ι → ℝ) (t : ℝ) : ι → AddCircle (2 * Real.pi) :=
  fun i => ((t * ω i : ℝ) : AddCircle (2 * Real.pi))

theorem torusMonomial_flow {ι : Type*} [Fintype ι] (k : ι → ℤ) (ω : ι → ℝ) (t : ℝ) :
    torusMonomial k (torusFlow ω t) = mode (∑ i, (k i : ℝ) * ω i) t := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; positivity
  unfold torusMonomial torusFlow mode
  change (∏ i, fourier (k i) ((t * ω i : ℝ) : AddCircle (2*Real.pi))) = _
  simp_rw [fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

theorem frequency_ne_zero_of_linearIndependent {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : LinearIndependent ℚ ω) {k : ι → ℤ} (hk : k ≠ 0) :
    (∑ i, (k i : ℝ) * ω i) ≠ 0 := by
  intro h
  have h' : ∑ i, (k i : ℚ) • ω i = 0 := by
    simpa [Rat.smul_def] using h
  have hall := Fintype.linearIndependent_iff.mp hω (fun i => (k i : ℚ)) h'
  apply hk
  funext i
  exact_mod_cast hall i

theorem tendsto_timeAverage_torus_monomial {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : LinearIndependent ℚ ω) {k : ι → ℤ} (hk : k ≠ 0) :
    Tendsto (timeAverage (fun t => torusMonomial k (torusFlow ω t))) atTop (𝓝 0) := by
  simp_rw [torusMonomial_flow]
  exact tendsto_timeAverage_mode _ (frequency_ne_zero_of_linearIndependent hω hk)

end Flow

#print axioms tendsto_timeAverage_torus_monomial



section Averages

open ContinuousMap Submodule

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (g : ℝ → X) (hg : Continuous g)

private theorem integral_lipschitz (f k : C(X,ℂ)) :
    dist (∫ x, f x ∂μ) (∫ x, k x ∂μ) ≤ dist f k := by
  have hi (u : C(X,ℂ)) : Integrable u μ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [dist_eq_norm, ← integral_sub (hi f) (hi k), dist_eq_norm]
  have hh := norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (f-k) x)
  simpa using hh

include hg

omit [MeasurableSpace X] [BorelSpace X] in
private theorem average_lipschitz (T : ℝ) (hT : 0 < T) (f k : C(X,ℂ)) :
    dist (timeAverage (f ∘ g) T) (timeAverage (k ∘ g) T) ≤ dist f k := by
  have hi (u : C(X,ℂ)) : IntervalIntegrable (u ∘ g) volume 0 T :=
    (u.continuous.comp hg).intervalIntegrable _ _
  rw [dist_eq_norm, dist_eq_norm]
  unfold timeAverage
  rw [← sub_div, ← intervalIntegral.integral_sub (hi f) (hi k), norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hT]
  apply (div_le_iff₀ hT).mpr
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (fun t _ => ContinuousMap.norm_coe_le_norm (f-k) (g t))
  simpa [abs_of_pos hT] using hh

/-- It suffices to check convergence of averages on continuous generators with dense span. -/
theorem average_of_dense_span (D : Set C(X,ℂ)) (hD : Dense (span ℂ D : Set C(X,ℂ)))
    (h : ∀ f ∈ D, Tendsto (timeAverage (f ∘ g)) atTop (𝓝 (∫ x, f x ∂μ))) :
    ∀ f : C(X,ℂ), Tendsto (timeAverage (f ∘ g)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_for_all_of_dense_tests _ hD (fun T f => timeAverage (f ∘ g) T)
    (fun f => ∫ x, f x ∂μ) ?_ (integral_lipschitz μ) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact average_lipschitz g hg T hT
  · intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact h f hf
    | zero => simp [timeAverage]
    | add f k _ _ ihf ihk =>
      have hi (u : C(X,ℂ)) : Integrable u μ :=
        u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [show (∫ x, (f+k) x ∂μ) = (∫ x, f x ∂μ) + ∫ x, k x ∂μ from integral_add (hi f) (hi k)]
      apply (ihf.add ihk).congr
      intro T
      have hit (u : C(X,ℂ)) : IntervalIntegrable (u ∘ g) volume 0 T :=
        (u.continuous.comp hg).intervalIntegrable _ _
      simp only [timeAverage, Function.comp_apply, ContinuousMap.add_apply]
      have hadd := intervalIntegral.integral_add (hit f) (hit k)
      change (∫ t in 0..T, f (g t) + k (g t)) =
        (∫ t in 0..T, f (g t)) + ∫ t in 0..T, k (g t) at hadd
      rw [hadd, add_div]
    | smul c f _ ih =>
      rw [show (∫ x, (c • f) x ∂μ) = c * ∫ x, f x ∂μ from integral_const_mul c _]
      apply (tendsto_const_nhds.mul ih).congr
      intro T
      simp only [timeAverage, Function.comp_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [intervalIntegral.integral_const_mul]
      ring

end Averages

#print axioms average_of_dense_span



section Kronecker

open AddCircle Finset

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Continuous-parameter Kronecker density for finitely many independent frequencies. -/
theorem denseRange_torusFlow {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : LinearIndependent ℚ ω) : DenseRange (torusFlow ω) := by
  let μ : Measure (ι → AddCircle (2 * Real.pi)) :=
    Measure.pi (fun _ => haarAddCircle)
  have hg : Continuous (torusFlow ω) := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' _).comp (continuous_id.mul continuous_const)
  have hm (k : ι → ℤ) :
      Tendsto (timeAverage (torusMonomial k ∘ torusFlow ω)) atTop
        (𝓝 (∫ x, torusMonomial k x ∂μ)) := by
    by_cases hk : k = 0
    · subst k
      rw [monomial_zero]
      simpa [Function.comp_def] using tendsto_timeAverage_constant (1 : ℂ)
    · have hz : (∫ x, torusMonomial k x ∂μ) = 0 := by
        change (∫ x : ι → AddCircle (2*Real.pi), ∏ i, fourier (k i) (x i) ∂μ) = 0
        rw [integral_fintype_prod_eq_prod]
        have hki : ∃ i, k i ≠ 0 := by
          by_contra! he
          exact hk (funext he)
        obtain ⟨i, hi⟩ := hki
        apply prod_eq_zero (mem_univ i)
        exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
          (fourier_add_half_inv_index hi (by positivity : 0 < 2*Real.pi))
      rw [hz]
      exact tendsto_timeAverage_torus_monomial hω hk
  have htests := average_of_dense_span μ (torusFlow ω) hg (Set.range torusMonomial)
    dense_torus_monomials (by rintro _ ⟨k,rfl⟩; exact hm k)
  refine denseRange_of_continuous_time_tests μ (torusFlow ω) ?_
  intro f
  let F : C(ι → AddCircle (2*Real.pi), ℂ) :=
    ⟨fun x => Complex.ofReal (f x), Complex.continuous_ofReal.comp f.continuous⟩
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (htests F)
  simpa [Function.comp_def, timeAverage, F, intervalIntegral.integral_ofReal,
    integral_complex_ofReal, ← Complex.ofReal_div] using ht

end Kronecker

#print axioms denseRange_torusFlow

end Erdos967Torus
