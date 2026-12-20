import Target

private def c3aa7_complex {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V) :
    ℕ → Finset (Finset V) :=
  Nat.rec (motive := fun _ => Finset (Finset V)) {{v₀}}
    (fun s previous =>
      previous ∪ previous.biUnion (fun σ =>
        σ.powerset.image (fun β => insert (v (s + 1) σ) β)))

private lemma c3aa7_complex_zero {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V) :
    c3aa7_complex v₀ v 0 = {{v₀}} := rfl

private lemma c3aa7_complex_succ {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V) (s : ℕ) :
    c3aa7_complex v₀ v (s + 1) =
      c3aa7_complex v₀ v s ∪ (c3aa7_complex v₀ v s).biUnion (fun σ =>
        σ.powerset.image (fun β => insert (v (s + 1) σ) β)) := rfl

private lemma c3aa7_complex_mono {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    {s t : ℕ} (hst : s ≤ t) : c3aa7_complex v₀ v s ⊆ c3aa7_complex v₀ v t := by
  induction hst with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    exact Finset.Subset.trans ih Finset.subset_union_left

private lemma c3aa7_mem_origin {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V) :
    ∀ s : ℕ, ∀ τ ∈ c3aa7_complex v₀ v s, ∀ x ∈ τ,
      x = v₀ ∨ ∃ t σ, 1 ≤ t ∧ t ≤ s ∧ x = v t σ := by
  intro s
  induction s with
  | zero =>
    intro τ hτ x hx
    simp only [c3aa7_complex_zero, Finset.mem_singleton] at hτ
    subst hτ
    simp only [Finset.mem_singleton] at hx
    exact Or.inl hx
  | succ s ih =>
    intro τ hτ x hx
    rw [c3aa7_complex_succ, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · rcases ih τ hτ x hx with rfl | ⟨t, σ, ht1, hts, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, σ, ht1, by omega, rfl⟩
    · rw [Finset.mem_biUnion] at hτ
      rcases hτ with ⟨σ, hσ, hτ⟩
      rw [Finset.mem_image] at hτ
      rcases hτ with ⟨β, hβ, rfl⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Or.inr ⟨s + 1, σ, by omega, le_rfl, rfl⟩
      · have hxσ : x ∈ σ := Finset.mem_powerset.mp hβ hx
        rcases ih σ hσ x hxσ with rfl | ⟨t, σ', ht1, hts, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨t, σ', ht1, by omega, rfl⟩

private lemma c3aa7_fresh {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry v)) (hne : ∀ s σ, v s σ ≠ v₀)
    {s t : ℕ} (hst : s < t) (σ : Finset V) :
    ∀ τ ∈ c3aa7_complex v₀ v s, v t σ ∉ τ := by
  intro τ hτ hmem
  rcases c3aa7_mem_origin v₀ v s τ hτ (v t σ) hmem with heq | ⟨t', σ', _, ht's, heq⟩
  · exact hne t σ heq
  · have hpair : (t, σ) = (t', σ') := hinj heq
    have : t = t' := congrArg Prod.fst hpair
    omega

private lemma c3aa7_new_not_mem {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry v)) (hne : ∀ s σ, v s σ ≠ v₀)
    (s : ℕ) (σ β : Finset V) :
    insert (v (s + 1) σ) β ∉ c3aa7_complex v₀ v s := by
  intro hmem
  exact c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ _ hmem (Finset.mem_insert_self _ _)

private lemma c3aa7_new_inj {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry v)) (hne : ∀ s σ, v s σ ≠ v₀)
    (s : ℕ) {σ₁ σ₂ β₁ β₂ : Finset V}
    (hσ₁ : σ₁ ∈ c3aa7_complex v₀ v s) (hσ₂ : σ₂ ∈ c3aa7_complex v₀ v s)
    (hβ₁ : β₁ ⊆ σ₁) (hβ₂ : β₂ ⊆ σ₂)
    (heq : insert (v (s + 1) σ₁) β₁ = insert (v (s + 1) σ₂) β₂) :
    σ₁ = σ₂ ∧ β₁ = β₂ := by
  have h1 : v (s + 1) σ₁ ∈ insert (v (s + 1) σ₂) β₂ := by
    rw [← heq]; exact Finset.mem_insert_self _ _
  rw [Finset.mem_insert] at h1
  have hv : v (s + 1) σ₁ = v (s + 1) σ₂ := by
    rcases h1 with h1 | h1
    · exact h1
    · exact False.elim (c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₁ σ₂ hσ₂ (hβ₂ h1))
  have hσ : σ₁ = σ₂ := congrArg Prod.snd (hinj (a₁ := (s + 1, σ₁)) (a₂ := (s + 1, σ₂)) hv)
  subst hσ
  have hnot1 : v (s + 1) σ₁ ∉ β₁ := fun h =>
    c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₁ σ₁ hσ₁ (hβ₁ h)
  have hnot2 : v (s + 1) σ₁ ∉ β₂ := fun h =>
    c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₁ σ₁ hσ₁ (hβ₂ h)
  have hβ : β₁ = β₂ := by
    have := congrArg (fun S => S.erase (v (s + 1) σ₁)) heq
    simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
  exact ⟨rfl, hβ⟩

private def c3aa7_top {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V) : ℕ → Finset V
  | 0 => {v₀}
  | s + 1 => insert (v (s + 1) (c3aa7_top v₀ v s)) (c3aa7_top v₀ v s)

private lemma c3aa7_top_props {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry v)) (hne : ∀ s σ, v s σ ≠ v₀) :
    ∀ s : ℕ,
      c3aa7_top v₀ v s ∈ c3aa7_complex v₀ v s ∧
      (c3aa7_top v₀ v s).card = s + 1 ∧
      (∀ τ ∈ c3aa7_complex v₀ v s, τ.card ≤ s + 1) ∧
      (∀ τ ∈ c3aa7_complex v₀ v s, τ.card = s + 1 → τ = c3aa7_top v₀ v s) := by
  intro s
  induction s with
  | zero =>
    refine ⟨by simp [c3aa7_top, c3aa7_complex_zero], by simp [c3aa7_top], ?_, ?_⟩
    · intro τ hτ
      simp only [c3aa7_complex_zero, Finset.mem_singleton] at hτ
      subst hτ; simp
    · intro τ hτ _
      simp only [c3aa7_complex_zero, Finset.mem_singleton] at hτ
      exact hτ
  | succ s ih =>
    rcases ih with ⟨htop_mem, htop_card, hle, huniq⟩
    have hnot : v (s + 1) (c3aa7_top v₀ v s) ∉ c3aa7_top v₀ v s :=
      c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) _ _ htop_mem
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c3aa7_complex_succ, Finset.mem_union]
      right
      rw [Finset.mem_biUnion]
      exact ⟨c3aa7_top v₀ v s, htop_mem,
        Finset.mem_image.mpr ⟨c3aa7_top v₀ v s, Finset.mem_powerset_self _, rfl⟩⟩
    · simp [c3aa7_top, Finset.card_insert_of_notMem hnot, htop_card]
    · intro τ hτ
      rw [c3aa7_complex_succ, Finset.mem_union] at hτ
      rcases hτ with hτ | hτ
      · exact Nat.le_succ_of_le (hle τ hτ)
      · rw [Finset.mem_biUnion] at hτ
        rcases hτ with ⟨σ, hσ, hτ⟩
        rw [Finset.mem_image] at hτ
        rcases hτ with ⟨β, hβ, rfl⟩
        have h1 : β.card ≤ σ.card := Finset.card_le_card (Finset.mem_powerset.mp hβ)
        have h2 : σ.card ≤ s + 1 := hle σ hσ
        exact le_trans (Finset.card_insert_le _ _) (by omega)
    · intro τ hτ hcard
      rw [c3aa7_complex_succ, Finset.mem_union] at hτ
      rcases hτ with hτ | hτ
      · have := hle τ hτ; omega
      · rw [Finset.mem_biUnion] at hτ
        rcases hτ with ⟨σ, hσ, hτ⟩
        rw [Finset.mem_image] at hτ
        rcases hτ with ⟨β, hβ, rfl⟩
        have hβσ : β ⊆ σ := Finset.mem_powerset.mp hβ
        have hnotβ : v (s + 1) σ ∉ β := fun h =>
          c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ σ hσ (hβσ h)
        rw [Finset.card_insert_of_notMem hnotβ] at hcard
        have hβcard : β.card = s + 1 := by omega
        have hσcard : σ.card = s + 1 := le_antisymm (hle σ hσ) (hβcard ▸ Finset.card_le_card hβσ)
        have hσtop : σ = c3aa7_top v₀ v s := huniq σ hσ hσcard
        have hβeq : β = σ := Finset.eq_of_subset_of_card_le hβσ (by omega)
        subst hβeq; subst hσtop; rfl

private def c3aa7_fvec {V : Type} [DecidableEq V] (C : Finset (Finset V)) (τ : Finset V) (r : ℕ) : ℕ :=
  (C.filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + r)).card

private def c3aa7_step (N : ℕ) (u : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = 0 then u 0 else u r + ∑ j ∈ Finset.range (N + 1), j.choose (r - 1) * u j

private def c3aa7_b (m r : ℕ) : ℕ := m.choose r

private lemma c3aa7_step_mono (N : ℕ) {u w : ℕ → ℕ} (h : ∀ r, u r ≤ w r) :
    ∀ r, c3aa7_step N u r ≤ c3aa7_step N w r := by
  intro r
  unfold c3aa7_step
  split_ifs
  · exact h 0
  · apply Nat.add_le_add (h r)
    apply Finset.sum_le_sum
    intro j _
    exact Nat.mul_le_mul_left _ (h j)

private lemma c3aa7_step_strict (N : ℕ) {u w : ℕ → ℕ}
    (h : ∀ r, u r ≤ w r) (h1 : u 1 < w 1) :
    c3aa7_step N u 1 < c3aa7_step N w 1 := by
  unfold c3aa7_step
  simp only [one_ne_zero, ↓reduceIte]
  apply Nat.add_lt_add_of_lt_of_le h1
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul_left _ (h j)

private lemma c3aa7_step_iter_mono (N : ℕ) :
    ∀ k {u w : ℕ → ℕ}, (∀ r, u r ≤ w r) → ∀ r, (c3aa7_step N)^[k] u r ≤ (c3aa7_step N)^[k] w r := by
  intro k
  induction k with
  | zero => intro u w h r; exact h r
  | succ k ih =>
    intro u w h r
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact c3aa7_step_mono N (ih h) r

private lemma c3aa7_step_iter_strict (N : ℕ) :
    ∀ k {u w : ℕ → ℕ}, (∀ r, u r ≤ w r) → u 1 < w 1 →
      (c3aa7_step N)^[k] u 1 < (c3aa7_step N)^[k] w 1 := by
  intro k
  induction k with
  | zero => intro u w _ h1; exact h1
  | succ k ih =>
    intro u w h h1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact c3aa7_step_strict N (c3aa7_step_iter_mono N k h) (ih h h1)

private lemma c3aa7_step_b0 (N : ℕ) :
    c3aa7_step N (c3aa7_b 0) = c3aa7_b 1 := by
  funext r
  unfold c3aa7_step c3aa7_b
  rcases r with _ | _ | r
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_zero_right, one_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; cases j with | zero => contradiction | succ j => simp
    · intro h; simp at h
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h0 : Nat.choose 0 (r + 2) = 0 := rfl
    have h1 : Nat.choose 1 (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, h1, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    cases j with
    | zero => simp
    | succ j => simp

private lemma c3aa7_b_le_step {N m : ℕ} (hm : m ≤ N) :
    ∀ r, c3aa7_b (m + 1) r ≤ c3aa7_step N (c3aa7_b m) r := by
  intro r
  unfold c3aa7_step c3aa7_b
  rcases r with _ | r
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_succ_succ]
    rw [add_comm (m.choose r)]
    apply Nat.add_le_add_left
    by_cases hr : r ≤ m
    · have hmem : r ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
      have hterm := Finset.single_le_sum (f := fun j => j.choose r * m.choose j)
        (fun j _ => Nat.zero_le _) hmem
      simpa using hterm
    · have : m.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega

private lemma c3aa7_b_lt_step_one {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    c3aa7_b (m + 1) 1 < c3aa7_step N (c3aa7_b m) 1 := by
  unfold c3aa7_step c3aa7_b
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, one_mul,
    Nat.choose_one_right]
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hsum := Finset.sum_le_sum_of_subset hsub (f := fun j => m.choose j)
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), Nat.choose_zero_right,
    Nat.choose_one_right] at hsum
  omega

private lemma c3aa7_b_lt_iter_b1 {N : ℕ} :
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      (∀ r, c3aa7_b (k + 1) r ≤ (c3aa7_step N)^[k] (c3aa7_b 1) r) ∧
      c3aa7_b (k + 1) 1 < (c3aa7_step N)^[k] (c3aa7_b 1) 1 := by
  intro k hk1 hkN
  induction k with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simp only [Nat.zero_add, Function.iterate_one]
      exact ⟨c3aa7_b_le_step (by omega), c3aa7_b_lt_step_one le_rfl (by omega)⟩
    · rcases ih (by omega) (by omega) with ⟨hle, hlt⟩
      rw [Function.iterate_succ_apply']
      refine ⟨fun r => le_trans (c3aa7_b_le_step (by omega) r) (c3aa7_step_mono N hle r), ?_⟩
      exact lt_of_le_of_lt (c3aa7_b_le_step (by omega) 1) (c3aa7_step_strict N hle hlt)

private lemma c3aa7_card_inter_subsets {V : Type} [DecidableEq V] {τ σ : Finset V}
    (hτσ : τ ⊆ σ) (k : ℕ) :
    (σ.powerset.filter (fun β => τ ⊆ β ∧ β.card = τ.card + k)).card =
      (σ.card - τ.card).choose k := by
  have hbij :
      (σ.powerset.filter (fun β => τ ⊆ β ∧ β.card = τ.card + k)).card =
        ((σ \ τ).powersetCard k).card := by
    apply Finset.card_bij (fun β _ => β \ τ)
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hβ
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hβ.1 Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hβ.2.1, hβ.2.2]
      omega
    · intro β₁ hβ₁ β₂ hβ₂ heq
      simp only [Finset.mem_filter] at hβ₁ hβ₂
      have h1 : β₁ = (β₁ \ τ) ∪ τ := (Finset.sdiff_union_of_subset hβ₁.2.1).symm
      have h2 : β₂ = (β₂ \ τ) ∪ τ := (Finset.sdiff_union_of_subset hβ₂.2.1).symm
      rw [h1, h2, heq]
    · intro γ hγ
      rw [Finset.mem_powersetCard] at hγ
      refine ⟨γ ∪ τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        have hdisj : Disjoint γ τ :=
          Finset.disjoint_of_subset_left hγ.1 Finset.sdiff_disjoint
        refine ⟨Finset.union_subset (Finset.Subset.trans hγ.1 Finset.sdiff_subset) hτσ,
          Finset.subset_union_right, ?_⟩
        rw [Finset.card_union_of_disjoint hdisj, hγ.2, add_comm]
      · have hdisj : Disjoint γ τ :=
          Finset.disjoint_of_subset_left hγ.1 Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hτσ]

private lemma c3aa7_fvec_succ {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry v)) (hne : ∀ s σ, v s σ ≠ v₀)
    {N s : ℕ} (hsN : s + 1 ≤ N) {τ : Finset V} (hτ : τ ∈ c3aa7_complex v₀ v s) :
    ∀ r : ℕ, c3aa7_fvec (c3aa7_complex v₀ v (s + 1)) τ r =
      c3aa7_step N (c3aa7_fvec (c3aa7_complex v₀ v s) τ) r := by
  intro r
  rcases r with _ | r
  · unfold c3aa7_step c3aa7_fvec
    simp only [↓reduceIte, add_zero]
    have h1 : ((c3aa7_complex v₀ v (s + 1)).filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card)) = {τ} := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨_, hsub, hcard⟩
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
      · rintro rfl
        exact ⟨c3aa7_complex_mono v₀ v (Nat.le_succ s) hτ, Finset.Subset.rfl, rfl⟩
    have h2 : ((c3aa7_complex v₀ v s).filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card)) = {τ} := by
      ext ρ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro ⟨_, hsub, hcard⟩
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
      · rintro rfl
        exact ⟨hτ, Finset.Subset.rfl, rfl⟩
    rw [h1, h2]
  · unfold c3aa7_step
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold c3aa7_fvec
    rw [c3aa7_complex_succ, Finset.filter_union]
    have hdisj : Disjoint
        ((c3aa7_complex v₀ v s).filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + (r + 1)))
        (((c3aa7_complex v₀ v s).biUnion (fun σ =>
          σ.powerset.image (fun β => insert (v (s + 1) σ) β))).filter
          (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + (r + 1))) := by
      rw [Finset.disjoint_left]
      intro ρ h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [Finset.mem_biUnion] at h2
      rcases h2.1 with ⟨σ, _, hρ⟩
      rw [Finset.mem_image] at hρ
      rcases hρ with ⟨β, _, rfl⟩
      exact c3aa7_new_not_mem v₀ v hinj hne s σ β h1.1
    rw [Finset.card_union_of_disjoint hdisj]
    congr 1
    rw [Finset.filter_biUnion]
    have hpw : ((c3aa7_complex v₀ v s) : Set (Finset V)).PairwiseDisjoint (fun σ =>
        (σ.powerset.image (fun β => insert (v (s + 1) σ) β)).filter
          (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + (r + 1))) := by
      intro σ₁ hσ₁ σ₂ hσ₂ hneσ
      rw [Function.onFun, Finset.disjoint_left]
      intro ρ h1 h2
      rw [Finset.mem_filter, Finset.mem_image] at h1 h2
      rcases h1.1 with ⟨β₁, hβ₁, rfl⟩
      rcases h2.1 with ⟨β₂, hβ₂, heq⟩
      exact hneσ (c3aa7_new_inj v₀ v hinj hne s hσ₁ hσ₂
        (Finset.mem_powerset.mp hβ₁) (Finset.mem_powerset.mp hβ₂) heq.symm).1
    rw [Finset.card_biUnion hpw]
    have hterm : ∀ σ ∈ c3aa7_complex v₀ v s,
        ((σ.powerset.image (fun β => insert (v (s + 1) σ) β)).filter
          (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + (r + 1))).card =
        if τ ⊆ σ then (σ.card - τ.card).choose r else 0 := by
      intro σ hσ
      split_ifs with hτσ
      · have heq :
            ((σ.powerset.image (fun β => insert (v (s + 1) σ) β)).filter
              (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + (r + 1))).card =
            (σ.powerset.filter (fun β => τ ⊆ β ∧ β.card = τ.card + r)).card := by
          apply Finset.card_bij (fun ρ _ => ρ.erase (v (s + 1) σ))
          · intro ρ hρ
            rw [Finset.mem_filter, Finset.mem_image] at hρ
            rcases hρ.1 with ⟨β, hβ, rfl⟩
            have hnotβ : v (s + 1) σ ∉ β := fun h =>
              c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ σ hσ (Finset.mem_powerset.mp hβ h)
            have hnotτ : v (s + 1) σ ∉ τ :=
              c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ τ hτ
            rw [Finset.erase_insert hnotβ, Finset.mem_filter]
            refine ⟨hβ, ?_, ?_⟩
            · intro x hx
              have hx' := hρ.2.1 hx
              rw [Finset.mem_insert] at hx'
              rcases hx' with rfl | hx'
              · exact False.elim (hnotτ hx)
              · exact hx'
            · have hc := hρ.2.2
              rw [Finset.card_insert_of_notMem hnotβ] at hc
              omega
          · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
            rw [Finset.mem_filter, Finset.mem_image] at hρ₁ hρ₂
            rcases hρ₁.1 with ⟨β₁, hβ₁, rfl⟩
            rcases hρ₂.1 with ⟨β₂, hβ₂, rfl⟩
            have hnot1 : v (s + 1) σ ∉ β₁ := fun h =>
              c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ σ hσ (Finset.mem_powerset.mp hβ₁ h)
            have hnot2 : v (s + 1) σ ∉ β₂ := fun h =>
              c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ σ hσ (Finset.mem_powerset.mp hβ₂ h)
            rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at heq
            rw [heq]
          · intro β hβ
            rw [Finset.mem_filter] at hβ
            have hnotβ : v (s + 1) σ ∉ β := fun h =>
              c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ σ hσ (Finset.mem_powerset.mp hβ.1 h)
            refine ⟨insert (v (s + 1) σ) β, ?_, Finset.erase_insert hnotβ⟩
            rw [Finset.mem_filter, Finset.mem_image]
            refine ⟨⟨β, hβ.1, rfl⟩, Finset.Subset.trans hβ.2.1 (Finset.subset_insert _ _), ?_⟩
            rw [Finset.card_insert_of_notMem hnotβ, hβ.2.2]; omega
        rw [heq, c3aa7_card_inter_subsets hτσ r]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ρ hρ ⟨hsub, _⟩
        rw [Finset.mem_image] at hρ
        rcases hρ with ⟨β, hβ, rfl⟩
        have hnotτ : v (s + 1) σ ∉ τ :=
          c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ τ hτ
        apply hτσ
        intro x hx
        have hx' := hsub hx
        rw [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact False.elim (hnotτ hx)
        · exact Finset.mem_powerset.mp hβ hx'
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hmap : ∀ σ ∈ (c3aa7_complex v₀ v s).filter (fun σ => τ ⊆ σ),
        σ.card - τ.card ∈ Finset.range (N + 1) := by
      intro σ hσ
      rw [Finset.mem_filter] at hσ
      have hcard := (c3aa7_top_props v₀ v hinj hne s).2.2.1 σ hσ.1
      rw [Finset.mem_range]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro j _
    have hconst : ∑ i ∈ ((c3aa7_complex v₀ v s).filter (fun σ => τ ⊆ σ)).filter (fun i => i.card - τ.card = j), (i.card - τ.card).choose r = ∑ _i ∈ ((c3aa7_complex v₀ v s).filter (fun σ => τ ⊆ σ)).filter (fun i => i.card - τ.card = j), j.choose r := Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    apply congrArg Finset.card
    ext σ
    simp only [Finset.mem_filter]
    constructor
    · intro ⟨⟨hσ, hsub⟩, hdiff⟩
      have hle : τ.card ≤ σ.card := Finset.card_le_card hsub
      exact ⟨hσ, hsub, by omega⟩
    · intro ⟨hσ, hsub, hcard⟩
      exact ⟨⟨hσ, hsub⟩, by omega⟩

private lemma c3aa7_fvec_iter {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry v)) (hne : ∀ s σ, v s σ ≠ v₀)
    {N t : ℕ} {τ : Finset V} (hτ : τ ∈ c3aa7_complex v₀ v t) :
    ∀ k : ℕ, t + k ≤ N →
      c3aa7_fvec (c3aa7_complex v₀ v (t + k)) τ =
        (c3aa7_step N)^[k] (c3aa7_fvec (c3aa7_complex v₀ v t) τ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hle
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    funext r
    rw [c3aa7_fvec_succ v₀ v hinj hne (by omega)
      (c3aa7_complex_mono v₀ v (Nat.le_add_right t k) hτ)]
    rw [ih (by omega)]

private lemma c3aa7_fvec_birth {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V)
    (hinj : Function.Injective (Function.uncurry v)) (hne : ∀ s σ, v s σ ≠ v₀)
    (s : ℕ) {σ₀ β₀ : Finset V}
    (hσ₀ : σ₀ ∈ c3aa7_complex v₀ v s) (hβ₀ : β₀ ⊆ σ₀) :
    c3aa7_fvec (c3aa7_complex v₀ v (s + 1)) (insert (v (s + 1) σ₀) β₀) =
      c3aa7_b (σ₀.card - β₀.card) := by
  funext r
  unfold c3aa7_fvec c3aa7_b
  set τ := insert (v (s + 1) σ₀) β₀
  have hnotβ₀ : v (s + 1) σ₀ ∉ β₀ := fun h =>
    c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₀ σ₀ hσ₀ (hβ₀ h)
  have hτcard : τ.card = β₀.card + 1 := Finset.card_insert_of_notMem hnotβ₀
  have hbij :
      ((c3aa7_complex v₀ v (s + 1)).filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + r)).card =
      (σ₀.powerset.filter (fun γ => β₀ ⊆ γ ∧ γ.card = β₀.card + r)).card := by
    apply Finset.card_bij (fun ρ _ => ρ.erase (v (s + 1) σ₀))
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rcases hρ with ⟨hρmem, hτsub, hρcard⟩
      rw [c3aa7_complex_succ, Finset.mem_union] at hρmem
      rcases hρmem with hρold | hρnew
      · exact False.elim (c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₀ ρ hρold
          (hτsub (Finset.mem_insert_self _ _)))
      · rw [Finset.mem_biUnion] at hρnew
        rcases hρnew with ⟨σ, hσ, hρimg⟩
        rw [Finset.mem_image] at hρimg
        rcases hρimg with ⟨γ, hγ, rfl⟩
        have hγσ : γ ⊆ σ := Finset.mem_powerset.mp hγ
        have hvmem : v (s + 1) σ₀ ∈ insert (v (s + 1) σ) γ :=
          hτsub (Finset.mem_insert_self _ _)
        rw [Finset.mem_insert] at hvmem
        have hv : v (s + 1) σ₀ = v (s + 1) σ := by
          rcases hvmem with h | h
          · exact h
          · exact False.elim (c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₀ σ hσ (hγσ h))
        have hσeq : σ₀ = σ := congrArg Prod.snd (hinj (a₁ := (s + 1, σ₀)) (a₂ := (s + 1, σ)) hv)
        subst hσeq
        have hnotγ : v (s + 1) σ₀ ∉ γ := fun h =>
          c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₀ σ₀ hσ₀ (hγσ h)
        rw [Finset.erase_insert hnotγ, Finset.mem_filter]
        refine ⟨hγ, ?_, ?_⟩
        · intro x hx
          have hx' := hτsub (Finset.mem_insert_of_mem hx)
          rw [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · exact False.elim (hnotβ₀ hx)
          · exact hx'
        · rw [Finset.card_insert_of_notMem hnotγ, hτcard] at hρcard
          omega
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      rw [Finset.mem_filter] at hρ₁ hρ₂
      have hv1 : v (s + 1) σ₀ ∈ ρ₁ := hρ₁.2.1 (Finset.mem_insert_self _ _)
      have hv2 : v (s + 1) σ₀ ∈ ρ₂ := hρ₂.2.1 (Finset.mem_insert_self _ _)
      rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
    · intro γ hγ
      rw [Finset.mem_filter] at hγ
      have hγσ : γ ⊆ σ₀ := Finset.mem_powerset.mp hγ.1
      have hnotγ : v (s + 1) σ₀ ∉ γ := fun h =>
        c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self s) σ₀ σ₀ hσ₀ (hγσ h)
      refine ⟨insert (v (s + 1) σ₀) γ, ?_, Finset.erase_insert hnotγ⟩
      rw [Finset.mem_filter]
      refine ⟨?_, Finset.insert_subset_insert _ hγ.2.1, ?_⟩
      · rw [c3aa7_complex_succ, Finset.mem_union]
        right
        rw [Finset.mem_biUnion]
        exact ⟨σ₀, hσ₀, Finset.mem_image.mpr ⟨γ, hγ.1, rfl⟩⟩
      · rw [Finset.card_insert_of_notMem hnotγ, hτcard, hγ.2.2]
        omega
  rw [hbij, c3aa7_card_inter_subsets hβ₀ r]

private lemma c3aa7_birth_exists {V : Type} [DecidableEq V] (v₀ : V) (v : ℕ → Finset V → V) :
    ∀ s : ℕ, ∀ τ ∈ c3aa7_complex v₀ v s,
      τ = {v₀} ∨ ∃ t σ₀ β₀, t < s ∧ σ₀ ∈ c3aa7_complex v₀ v t ∧ β₀ ⊆ σ₀ ∧
        τ = insert (v (t + 1) σ₀) β₀ := by
  intro s
  induction s with
  | zero =>
    intro τ hτ
    simp only [c3aa7_complex_zero, Finset.mem_singleton] at hτ
    exact Or.inl hτ
  | succ s ih =>
    intro τ hτ
    rw [c3aa7_complex_succ, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · rcases ih τ hτ with rfl | ⟨t, σ₀, β₀, ht, hσ₀, hβ₀, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, σ₀, β₀, by omega, hσ₀, hβ₀, rfl⟩
    · rw [Finset.mem_biUnion] at hτ
      rcases hτ with ⟨σ₀, hσ₀, hτ⟩
      rw [Finset.mem_image] at hτ
      rcases hτ with ⟨β₀, hβ₀, rfl⟩
      exact Or.inr ⟨s, σ₀, β₀, Nat.lt_succ_self s, hσ₀, Finset.mem_powerset.mp hβ₀, rfl⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ v₀ v hinj hne n d hn hdn
  dsimp only
  set C := c3aa7_complex v₀ v n
  set faces := C.filter (fun τ => τ.card = d + 1)
  set ud : Finset V → ℕ := fun τ => (C.filter (fun ρ => τ ⊆ ρ ∧ ρ.card = τ.card + 1)).card
  set maxVal : ℕ := (c3aa7_step n)^[n - (d + 1)] (c3aa7_b 1) 1
  set topFaces := (c3aa7_top v₀ v (d + 1)).powersetCard (d + 1)
  have htop_props := c3aa7_top_props v₀ v hinj hne (d + 1)
  have htop_d_props := c3aa7_top_props v₀ v hinj hne d
  have htop_in_faces : ∀ τ ∈ topFaces, τ ∈ faces ∧ ud τ = maxVal := by
    intro τ hτ
    rw [Finset.mem_powersetCard] at hτ
    have hτsub : τ ⊆ insert (v (d + 1) (c3aa7_top v₀ v d)) (c3aa7_top v₀ v d) := hτ.1
    have hτcard : τ.card = d + 1 := hτ.2
    by_cases hvmem : v (d + 1) (c3aa7_top v₀ v d) ∈ τ
    · set β := τ.erase (v (d + 1) (c3aa7_top v₀ v d))
      have hβsub : β ⊆ c3aa7_top v₀ v d := by
        intro x hx
        have hx1 := Finset.mem_of_mem_erase hx
        have hx2 := Finset.ne_of_mem_erase hx
        have hx3 := hτsub hx1
        rw [Finset.mem_insert] at hx3
        exact hx3.resolve_left hx2
      have hτeq : τ = insert (v (d + 1) (c3aa7_top v₀ v d)) β :=
        (Finset.insert_erase hvmem).symm
      have hβcard : β.card = d := by
        have hce : β.card = τ.card - 1 := Finset.card_erase_of_mem hvmem
        omega
      have hτd1 : τ ∈ c3aa7_complex v₀ v (d + 1) := by
        rw [c3aa7_complex_succ, Finset.mem_union]
        right
        rw [Finset.mem_biUnion]
        exact ⟨c3aa7_top v₀ v d, htop_d_props.1,
          Finset.mem_image.mpr ⟨β, Finset.mem_powerset.mpr hβsub, hτeq.symm⟩⟩
      refine ⟨Finset.mem_filter.mpr ⟨c3aa7_complex_mono v₀ v hdn hτd1, hτcard⟩, ?_⟩
      have hfv : c3aa7_fvec (c3aa7_complex v₀ v (d + 1)) τ = c3aa7_b 1 := by
        rw [hτeq, c3aa7_fvec_birth v₀ v hinj hne d htop_d_props.1 hβsub, htop_d_props.2.1, hβcard]
        simp
      have hiter := c3aa7_fvec_iter v₀ v hinj hne (N := n) hτd1 (n - (d + 1)) (by omega)
      have hadd : d + 1 + (n - (d + 1)) = n := by omega
      rw [hadd, hfv] at hiter
      exact congrFun hiter 1
    · have hτsubd : τ ⊆ c3aa7_top v₀ v d := by
        intro x hx
        have hx' := hτsub hx
        rw [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact False.elim (hvmem hx)
        · exact hx'
      have hτeq : τ = c3aa7_top v₀ v d :=
        Finset.eq_of_subset_of_card_le hτsubd (by rw [htop_d_props.2.1, hτcard])
      subst hτeq
      have hτd1 : c3aa7_top v₀ v d ∈ c3aa7_complex v₀ v (d + 1) :=
        c3aa7_complex_mono v₀ v (Nat.le_succ d) htop_d_props.1
      refine ⟨Finset.mem_filter.mpr ⟨c3aa7_complex_mono v₀ v hdn hτd1, hτcard⟩, ?_⟩
      have hfv0 : c3aa7_fvec (c3aa7_complex v₀ v d) (c3aa7_top v₀ v d) = c3aa7_b 0 := by
        funext r
        unfold c3aa7_fvec c3aa7_b
        rcases r with _ | r
        · simp only [add_zero, Nat.choose_zero_right]
          have : ((c3aa7_complex v₀ v d).filter
              (fun ρ => c3aa7_top v₀ v d ⊆ ρ ∧ ρ.card = (c3aa7_top v₀ v d).card)) =
              {c3aa7_top v₀ v d} := by
            ext ρ
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro ⟨_, hsub, hcard⟩
              exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)).symm
            · rintro rfl; exact ⟨htop_d_props.1, Finset.Subset.rfl, rfl⟩
          rw [this, Finset.card_singleton]
        · rw [Nat.choose_eq_zero_of_lt (Nat.succ_pos r), Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro ρ hρ ⟨_, hcard⟩
          have := htop_d_props.2.2.1 ρ hρ
          rw [htop_d_props.2.1] at hcard
          omega
      have hfv1 : c3aa7_fvec (c3aa7_complex v₀ v (d + 1)) (c3aa7_top v₀ v d) = c3aa7_b 1 := by
        funext r
        rw [c3aa7_fvec_succ v₀ v hinj hne (N := n) (by omega) htop_d_props.1, hfv0,
          c3aa7_step_b0]
      have hiter := c3aa7_fvec_iter v₀ v hinj hne (N := n) hτd1 (n - (d + 1)) (by omega)
      have hadd : d + 1 + (n - (d + 1)) = n := by omega
      rw [hadd, hfv1] at hiter
      exact congrFun hiter 1
  have hother_lt : ∀ τ ∈ faces, τ ∉ topFaces → ud τ < maxVal := by
    intro τ hτ hnot
    rw [Finset.mem_filter] at hτ
    rcases hτ with ⟨hτmem, hτcard⟩
    rcases c3aa7_birth_exists v₀ v n τ hτmem with rfl | ⟨t, σ₀, β₀, htn, hσ₀, hβ₀, hτeq⟩
    · exfalso
      have hd0 : d = 0 := by simp at hτcard; omega
      subst hd0
      apply hnot
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by simp⟩
      simp [c3aa7_top]
    · have hnotβ₀ : v (t + 1) σ₀ ∉ β₀ := fun h =>
        c3aa7_fresh v₀ v hinj hne (Nat.lt_succ_self t) σ₀ σ₀ hσ₀ (hβ₀ h)
      have hβcard : β₀.card = d := by
        rw [hτeq, Finset.card_insert_of_notMem hnotβ₀] at hτcard
        omega
      have hσcard_le : σ₀.card ≤ t + 1 := (c3aa7_top_props v₀ v hinj hne t).2.2.1 σ₀ hσ₀
      have hβleσ : β₀.card ≤ σ₀.card := Finset.card_le_card hβ₀
      have hdt : d ≤ t + 1 := by omega
      have hτt1 : τ ∈ c3aa7_complex v₀ v (t + 1) := by
        rw [hτeq, c3aa7_complex_succ, Finset.mem_union]
        right
        rw [Finset.mem_biUnion]
        exact ⟨σ₀, hσ₀, Finset.mem_image.mpr ⟨β₀, Finset.mem_powerset.mpr hβ₀, rfl⟩⟩
      have hfv_birth : c3aa7_fvec (c3aa7_complex v₀ v (t + 1)) τ = c3aa7_b (σ₀.card - d) := by
        rw [hτeq, c3aa7_fvec_birth v₀ v hinj hne t hσ₀ hβ₀, hβcard]
      have hiter := c3aa7_fvec_iter v₀ v hinj hne (N := n) hτt1 (n - (t + 1)) (by omega)
      have hadd : t + 1 + (n - (t + 1)) = n := by omega
      rw [hadd, hfv_birth] at hiter
      have hud_eq : ud τ = (c3aa7_step n)^[n - (t + 1)] (c3aa7_b (σ₀.card - d)) 1 :=
        congrFun hiter 1
      rw [hud_eq]
      by_cases htd : t + 1 ≤ d + 1
      · have hteq : t + 1 = d + 1 ∨ t + 1 = d := by omega
        rcases hteq with hteq | hteq
        · have ht_eq_d : t = d := by omega
          subst t
          have hσne : σ₀ ≠ c3aa7_top v₀ v d := by
            intro heq
            subst heq
            apply hnot
            rw [Finset.mem_powersetCard]
            refine ⟨?_, hτcard⟩
            rw [hτeq]
            exact Finset.insert_subset_insert _ hβ₀
          have hσlt : σ₀.card < d + 1 := by
            by_contra hge
            have hcardeq : σ₀.card = d + 1 := by omega
            exact hσne (htop_d_props.2.2.2 σ₀ hσ₀ hcardeq)
          have hzero : σ₀.card - d = 0 := by omega
          rw [hzero]
          have hle01 : ∀ r, c3aa7_b 0 r ≤ c3aa7_b 1 r := by
            intro r; unfold c3aa7_b; cases r with | zero => simp | succ r => simp
          have hlt01 : c3aa7_b 0 1 < c3aa7_b 1 1 := by decide
          exact c3aa7_step_iter_strict n (n - (d + 1)) hle01 hlt01
        · have hσeq : σ₀.card = t + 1 := by omega
          have ht1 : t + 1 = d := hteq
          have hσtop : σ₀ = c3aa7_top v₀ v t :=
            (c3aa7_top_props v₀ v hinj hne t).2.2.2 σ₀ hσ₀ hσeq
          have hβeq : β₀ = σ₀ := Finset.eq_of_subset_of_card_le hβ₀ (by omega)
          exfalso
          apply hnot
          rw [Finset.mem_powersetCard]
          refine ⟨?_, hτcard⟩
          have hτis : τ = c3aa7_top v₀ v d := by
            rw [hτeq, hβeq, hσtop]
            have : t + 1 = d := ht1
            subst this; rfl
          rw [hτis]
          exact Finset.subset_insert _ _
      · set k := (t + 1) - (d + 1)
        have hk1 : 1 ≤ k := by omega
        have hkN : k ≤ n := by omega
        have hsplit : n - (d + 1) = (n - (t + 1)) + k := by omega
        have hmle : σ₀.card - d ≤ k + 1 := by omega
        have hbm : ∀ r, c3aa7_b (σ₀.card - d) r ≤ c3aa7_b (k + 1) r := by
          intro r; exact Nat.choose_le_choose r hmle
        rcases c3aa7_b_lt_iter_b1 (N := n) k hk1 hkN with ⟨hkle, hklt⟩
        have hcomb_le : ∀ r, c3aa7_b (σ₀.card - d) r ≤ (c3aa7_step n)^[k] (c3aa7_b 1) r :=
          fun r => le_trans (hbm r) (hkle r)
        have hcomb_lt : c3aa7_b (σ₀.card - d) 1 < (c3aa7_step n)^[k] (c3aa7_b 1) 1 :=
          lt_of_le_of_lt (hbm 1) hklt
        have hfinal := c3aa7_step_iter_strict n (n - (t + 1)) hcomb_le hcomb_lt
        rw [← Function.iterate_add_apply, ← hsplit] at hfinal
        exact hfinal
  refine ⟨maxVal, ?_, ?_, ?_⟩
  · have hne_top : topFaces.Nonempty := by
      rw [Finset.powersetCard_nonempty, htop_props.2.1]; omega
    rcases hne_top with ⟨τ, hτ⟩
    exact ⟨τ, (htop_in_faces τ hτ).1, (htop_in_faces τ hτ).2⟩
  · intro τ hτ
    by_cases hmem : τ ∈ topFaces
    · exact le_of_eq (htop_in_faces τ hmem).2
    · exact le_of_lt (hother_lt τ hτ hmem)
  · have hfilt : faces.filter (fun τ => ud τ = maxVal) = topFaces := by
      ext τ
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hτ, heq⟩
        by_contra hnot
        have := hother_lt τ hτ hnot
        omega
      · intro hτ
        exact htop_in_faces τ hτ
    change (faces.filter (fun τ => ud τ = maxVal)).card = d + 2
    rw [hfilt, Finset.card_powersetCard, htop_props.2.1, Nat.choose_succ_self_right]
