import OMAStatements.S_opg_seymours_self_minor_conjecture

/-!
# Proper self-minors of rays with attachments

`ray_with_leaves` handles any sequence of finite leaf counts, including unbounded
sequences. Its branch sets exhibit a proper self-minor in the definitions of the
project statement by @lzvxck. The more general `recurring_attachments` allows
attached graphs that embed, preserving their attachment edges, at arbitrarily
late sites after a finite prefix.

The branch sets on the ray are consecutive intervals. Attachments move to their
chosen copies, and at least one interval contains an edge to contract.
`wqo_tail` supplies the eventual embedding condition for well-quasi-ordered
attachment types.

Checked with Lean 4.33.1 in the project's pinned formal-conjectures environment.
The import uses the module name assigned by the project to
`statements/opg-seymours-self-minor-conjecture.lean`.
-/

namespace OMA.S_opg_seymours_self_minor_conjecture.RayAttachments

private theorem connected_segment {X : Type*} (G : SimpleGraph (ℕ ⊕ X))
    (path : ∀ i : ℕ, G.Adj (.inl i) (.inl (i+1))) {b c : ℕ} (hbc : b < c) :
    (G.induce (Sum.inl '' Set.Ico b c)).Connected := by
  let H := G.induce (Sum.inl '' Set.Ico b c)
  let v (i : ℕ) (hi : i ∈ Set.Ico b c) : ↥((Sum.inl : ℕ → ℕ ⊕ X) '' Set.Ico b c) := ⟨.inl i, i, hi, rfl⟩
  have hb : b ∈ Set.Ico b c := ⟨le_rfl, hbc⟩
  have reach (i : ℕ) (hi : i ∈ Set.Ico b c) : H.Reachable (v b hb) (v i hi) := by
    obtain ⟨hle, hlt⟩ := hi
    induction i, hle using Nat.le_induction with
    | base => exact .refl _
    | succ j hj ih =>
      exact (ih (by omega)).trans (show H.Adj (v j ⟨hj, by omega⟩) (v (j+1) ⟨by omega, hlt⟩) from path j).reachable
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨v b hb, ?_⟩
  rintro ⟨_, i, hi, rfl⟩
  exact reach i hi


theorem movable_exterior {X : Type*} (G : SimpleGraph (ℕ ⊕ X))
    (path : ∀ i : ℕ, G.Adj (.inl i) (.inl (i+1)))
    (induced : ∀ i j : ℕ, G.Adj (.inl i) (.inl j) → j = i+1 ∨ i = j+1)
    (c : ℕ → ℕ) (hc : 0 < c 0 ∨ ∃ j, c j + 1 < c (j+1)) (hm : StrictMono c) (e : X ↪ X)
    (hedge : ∀ x y, G.Adj (.inr x) (.inr y) → G.Adj (.inr (e x)) (.inr (e y)))
    (cover : ∀ i x, G.Adj (.inl i) (.inr x) →
      ∃ m, c i ≤ m ∧ m < c (i+1) ∧ G.Adj (.inl m) (.inr (e x))) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  let B : ℕ ⊕ X → Set (ℕ ⊕ X) := Sum.elim (fun i => Sum.inl '' Set.Ico (c i) (c (i+1)))
    (fun x => {Sum.inr (e x)})
  have inside {i m : ℕ} (h : m ∈ Set.Ico (c i) (c (i+1))) : Sum.inl m ∈ B (.inl i) :=
    ⟨m, h, rfl⟩
  have bridge (i : ℕ) : ∃ x ∈ B (.inl i), ∃ y ∈ B (.inl (i+1)), G.Adj x y := by
    have h : c i < c (i+1) := hm (Nat.lt_succ_self i)
    have h' : c (i+1) < c (i+1+1) := hm (Nat.lt_succ_self (i+1))
    refine ⟨.inl (c (i+1)-1), inside ⟨by omega, by omega⟩,
      .inl (c (i+1)), inside ⟨le_rfl, h'⟩, ?_⟩
    have heq : c (i+1)-1+1 = c (i+1) := by omega
    simpa only [heq] using path (c (i+1)-1)
  have exterior (i : ℕ) (x : X) (ha : G.Adj (.inl i) (.inr x)) :
      ∃ u ∈ B (.inl i), ∃ v ∈ B (.inr x), G.Adj u v := by
    obtain ⟨m, hlo, hhi, hm'⟩ := cover i x ha
    exact ⟨_, inside ⟨hlo,hhi⟩, _, rfl, hm'⟩
  refine ⟨B, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i|x)
    · exact connected_segment G path (hm (Nat.lt_succ_self i))
    · change (G.induce {Sum.inr (e x)}).Connected
      exact SimpleGraph.Connected.of_subsingleton
  · rintro (i|x) (j|y) h
    · apply Set.disjoint_left.mpr
      rintro _ ⟨m, ⟨h1,h2⟩, rfl⟩ ⟨k, ⟨h3,h4⟩, he⟩
      cases he
      rcases lt_trichotomy i j with hij|rfl|hji
      · have : c (i+1) ≤ c j := hm.monotone (Nat.succ_le_of_lt hij)
        omega
      · exact h rfl
      · have : c (j+1) ≤ c i := hm.monotone (Nat.succ_le_of_lt hji)
        omega
    · simp [B, Set.disjoint_singleton_right]
    · simp [B, Set.disjoint_singleton_left]
    · simpa [B] using h
  · rintro (i|x) (j|y) ha
    · rcases induced i j ha with rfl|rfl
      · exact bridge i
      · obtain ⟨u, hu, v, hv, huv⟩ := bridge j
        exact ⟨v, hv, u, hu, huv.symm⟩
    · exact exterior i y ha
    · obtain ⟨u, hu, v, hv, huv⟩ := exterior j x ha.symm
      exact ⟨v, hv, u, hu, huv.symm⟩
    · exact ⟨_, rfl, _, rfl, hedge x y ha⟩
  · rcases hc with h0 | ⟨j,hj⟩
    · refine Or.inl ⟨.inl 0, ?_⟩
      rintro (i|x)
      · rintro ⟨m, ⟨hl,_⟩, he⟩
        cases he
        have := hm.monotone (Nat.zero_le i)
        omega
      · simp [B]
    · exact Or.inr (Or.inl ⟨.inl j, .inl (c j), inside ⟨le_rfl, by omega⟩,
        .inl (c j+1), inside ⟨by omega, hj⟩, by simp⟩)
theorem recurring_attachments {Y : ℕ → Type*} (G : SimpleGraph (ℕ ⊕ (Σ n, Y n)))
    (path : ∀ i : ℕ, G.Adj (.inl i) (.inl (i+1)))
    (induced : ∀ i j : ℕ, G.Adj (.inl i) (.inl j) → j = i+1 ∨ i = j+1)
    (atSite : ∀ i (z : Σ n, Y n), G.Adj (.inl i) (.inr z) → i = z.1)
    (sameSite : ∀ x y : Σ n, Y n, G.Adj (.inr x) (.inr y) → x.1 = y.1)
    (N : ℕ) (copies : ∀ i ≥ N, ∀ b : ℕ, ∃ k ≥ b, ∃ f : Y i ↪ Y k,
      (∀ x y, G.Adj (.inr ⟨i,x⟩) (.inr ⟨i,y⟩) →
        G.Adj (.inr ⟨k,f x⟩) (.inr ⟨k,f y⟩)) ∧
      ∀ x, G.Adj (.inl i) (.inr ⟨i,x⟩) → G.Adj (.inl k) (.inr ⟨k,f x⟩)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let Works (i k : ℕ) := ∃ f : Y i ↪ Y k,
      (∀ x y, G.Adj (.inr ⟨i,x⟩) (.inr ⟨i,y⟩) →
        G.Adj (.inr ⟨k,f x⟩) (.inr ⟨k,f y⟩)) ∧
      ∀ x, G.Adj (.inl i) (.inr ⟨i,x⟩) → G.Adj (.inl k) (.inr ⟨k,f x⟩)
  have ident (i : ℕ) : Works i i := ⟨Function.Embedding.refl _, fun _ _ h => h, fun _ h => h⟩
  let pick (i b : ℕ) := if hi : N ≤ i then (copies i hi b).choose else i
  have chosen (i b : ℕ) : Works i (pick i b) := by
    by_cases hi : N ≤ i
    · simpa [pick, hi] using (copies i hi b).choose_spec.2
    · simpa [pick, hi] using ident i
  have bound {i b : ℕ} (hi : N ≤ i) : b ≤ pick i b := by
    simpa [pick, hi] using (copies i hi b).choose_spec.1
  let c : ℕ → ℕ := Nat.rec (pick 0 1) (fun i prev => pick (i+1) (prev+2))
  have early {i : ℕ} (hi : i < N) : c i = i := by
    cases i <;> simp [c, pick, Nat.not_le_of_lt hi]
  have step (i : ℕ) : c i < c (i+1) := by
    by_cases h : N ≤ i+1
    · exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (bound h)
    · rw [early (by omega : i < N), early (by omega : i+1 < N)]
      omega
  have hm := strictMono_nat_of_lt_succ step
  have gap : c N + 1 < c (N+1) := bound (Nat.le_succ N)
  have spec (n : ℕ) : Works n (c n) := by
    cases n with
    | zero => exact chosen 0 1
    | succ i => exact chosen (i+1) (c i+2)
  let f (n : ℕ) : Y n ↪ Y (c n) := (spec n).choose
  let e : (Σ n, Y n) ↪ (Σ n, Y n) :=
    ⟨Sigma.map c (fun i => f i), hm.injective.sigma_map (fun i => (f i).injective)⟩
  apply movable_exterior G path induced c (Or.inr ⟨N, gap⟩) hm e
  · rintro ⟨i,x⟩ ⟨j,y⟩ ha
    obtain rfl : i = j := sameSite _ _ ha
    exact (spec i).choose_spec.1 x y ha
  · rintro i ⟨j,x⟩ ha
    obtain rfl : i = j := atSite _ _ ha
    exact ⟨c i, le_rfl, hm (Nat.lt_succ_self i), (spec i).choose_spec.2 x ha⟩


theorem wqo_tail {T : Type*} {R : T → T → Prop} (h : WellQuasiOrdered R) (t : ℕ → T) :
    ∃ N, ∀ i ≥ N, ∀ b, ∃ k ≥ b, R (t i) (t k) := by
  by_contra! fail
  choose bad lower threshold past using fail
  let start : ℕ → ℕ := Nat.rec 0 (fun _ b => max (b+1) (threshold b))
  have inc : StrictMono start := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  obtain ⟨m,n,hmn,hr⟩ := h (fun j => t (bad (start j)))
  have hbound : threshold (start m) ≤ start (m+1) := le_max_right _ _
  exact past (start m) (bad (start n))
    (hbound.trans ((inc.monotone (Nat.succ_le_of_lt hmn)).trans (lower _))) hr

theorem ray_with_leaves (d : ℕ → ℕ) (G : SimpleGraph (ℕ ⊕ (Σ n, Fin (d n))))
    (path : ∀ i : ℕ, G.Adj (.inl i) (.inl (i+1)))
    (induced : ∀ i j : ℕ, G.Adj (.inl i) (.inl j) → j = i+1 ∨ i = j+1)
    (attach : ∀ i (x : Σ n, Fin (d n)), G.Adj (.inl i) (.inr x) ↔ i = x.1)
    (leaves : ∀ x y : Σ n, Fin (d n), ¬ G.Adj (.inr x) (.inr y)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨N,hN⟩ := wqo_tail (wellQuasiOrdered_le (α := ℕ)) d
  apply recurring_attachments G path induced (fun i z => (attach i z).mp)
    (fun x y h => (leaves x y h).elim) N
  intro i hi b
  obtain ⟨k,hk,hd⟩ := hN i hi b
  let f : Fin (d i) ↪ Fin (d k) := ⟨Fin.castLE hd, fun _ _ h => Fin.ext (congrArg (fun v : Fin (d k) => v.val) h)⟩
  exact ⟨k,hk,f,fun x y h => (leaves _ _ h).elim, fun x _ => (attach k _).mpr rfl⟩

#print axioms recurring_attachments
#print axioms ray_with_leaves
end OMA.S_opg_seymours_self_minor_conjecture.RayAttachments
