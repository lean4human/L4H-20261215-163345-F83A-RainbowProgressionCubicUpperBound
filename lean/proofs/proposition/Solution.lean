import Target
import Mathlib.Tactic

/-!
Counting: the progressions of `k` terms in an interval of `N` integers are more numerous than those
that can contain two equal colors, once the number of colors is `k (k - 1) ^ 2 / 2`.
-/

/-- Progressions with `K + 1` terms below `N`, recorded by last term and difference. -/
def progs (K N : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range N).sigma fun b => Finset.Icc 1 (b / K)

theorem progs_card (K N : ℕ) (hK : 0 < K) :
    2 * K * (progs K N).card + N * K = N ^ 2 + (N % K) * (K - N % K) := by
  induction N with
  | zero => simp [progs]
  | succ N ih =>
    have h1 : (progs K (N + 1)).card = (progs K N).card + N / K := by
      simp only [progs, Finset.card_sigma, Finset.sum_range_succ, Nat.card_Icc,
        Nat.add_sub_cancel]
    rw [h1]
    have h2 := Nat.div_add_mod N K
    have h3 := Nat.mod_lt N hK
    set q := N / K
    set r := N % K
    obtain ⟨u, hu⟩ : ∃ u, K = r + 1 + u := ⟨K - (r + 1), by omega⟩
    have h4 : K - r = u + 1 := by omega
    rw [h4] at ih
    have h5 : (N + 1) % K * (K - (N + 1) % K) = (r + 1) * u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · have h6 : N + 1 = K * (q + 1) := by rw [Nat.mul_add]; omega
        have h7 : (N + 1) % K = 0 := by rw [h6]; exact Nat.mul_mod_right _ _
        rw [h7, h0]
        simp
      · have h6 : N + 1 = r + 1 + K * q := by omega
        have h7 : (N + 1) % K = r + 1 := by
          rw [h6, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [h7]
        congr 1
        omega
    rw [h5]
    have h8 : N = (r + 1 + u) * q + r := by rw [← hu]; exact h2.symm
    rw [hu] at ih ⊢
    nlinarith [ih, h8]

theorem progs_lower (K N : ℕ) (hK : 0 < K) :
    N ^ 2 ≤ 2 * K * (progs K N).card + N * K := by
  have := progs_card K N hK
  omega

/-- Ordered pairs of positions below `N` with one color. -/
def equalPairs {t : ℕ} (N : ℕ) (c : ℕ → Fin t) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun p => p.1 < p.2 ∧ c p.1 = c p.2

theorem equalPairs_card {t n : ℕ} (c : ℕ → Fin t)
    (hc : ∀ a : Fin t, ((Finset.range (t * n)).filter fun x => c x = a).card = n) :
    2 * (equalPairs (t * n) c).card + t * n ≤ t * n * n := by
  set N := t * n with hN
  let E := (Finset.range N ×ˢ Finset.range N).filter fun p : ℕ × ℕ => c p.1 = c p.2
  have hE : E.card = N * n := by
    have h1 : E.card = ∑ x ∈ Finset.range N, ((Finset.range N).filter fun y => c x = c y).card := by
      simp only [E, Finset.card_filter, Finset.sum_product]
    rw [h1, Finset.sum_congr rfl (g := fun _ => n)]
    · simp
    · intro x _
      rw [← hc (c x)]
      congr 1
      ext y
      simp [eq_comm]
  let D := (Finset.range N).image fun x => (x, x)
  let S := (equalPairs N c).image Prod.swap
  have hD : D.card = N := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
  have hS : S.card = (equalPairs N c).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have d1 : Disjoint (equalPairs N c) S := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨q, hq1, hq2⟩ := Finset.mem_image.mp hq
    have h1 := (Finset.mem_filter.mp hp).2.1
    have h2 := (Finset.mem_filter.mp hq1).2.1
    rw [← hq2] at h1
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have d2 : Disjoint (equalPairs N c ∪ S) D := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hq
    rcases Finset.mem_union.mp hp with h | h
    · have h1 := (Finset.mem_filter.mp h).2.1
      rw [← hx] at h1
      exact lt_irrefl _ h1
    · obtain ⟨q, hq1, hq2⟩ := Finset.mem_image.mp h
      have h2 := (Finset.mem_filter.mp hq1).2.1
      have h3 : q.2 = x := by rw [← hx] at hq2; exact congrArg Prod.fst hq2
      have h4 : q.1 = x := by rw [← hx] at hq2; exact congrArg Prod.snd hq2
      omega
  have hsub : equalPairs N c ∪ S ∪ D ⊆ E := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with hp | hp
      · have h := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h.1, h.2.2⟩
      · obtain ⟨q, hq1, hq2⟩ := Finset.mem_image.mp hp
        have h := Finset.mem_filter.mp hq1
        have h1 := Finset.mem_product.mp h.1
        rw [← hq2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1.2, h1.1⟩, h.2.2.symm⟩
    · obtain ⟨x, hx, hx2⟩ := Finset.mem_image.mp hp
      rw [← hx2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, hS, hD, hE] at h
  omega

/-- Pairs of positions in a progression of `k` terms. -/
def slots (k : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range k).sigma fun j => Finset.range j

theorem slots_card (k : ℕ) : (slots k).card * 2 = k * (k - 1) := by
  simp only [slots, Finset.card_sigma, Finset.card_range]
  exact Finset.sum_range_id_mul_two k

theorem few_bad {t : ℕ} (K N : ℕ) (c : ℕ → Fin t)
    (h : ∀ a d, 0 < d → a + K * d < N → ∃ i j, i < j ∧ j < K + 1 ∧ c (a + i * d) = c (a + j * d)) :
    (progs K N).card ≤ (slots (K + 1)).card * (equalPairs N c).card := by
  let T : (Σ _ : ℕ, ℕ) → Finset (Σ _ : ℕ, ℕ) := fun s => (progs K N).filter fun p =>
    c (p.1 - K * p.2 + s.2 * p.2) = c (p.1 - K * p.2 + s.1 * p.2)
  have hmem : ∀ p ∈ progs K N, 0 < p.2 ∧ K * p.2 ≤ p.1 ∧ p.1 < N := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Icc] at h2
    refine ⟨h2.1, ?_, h1⟩
    calc K * p.2 ≤ K * (p.1 / K) := Nat.mul_le_mul_left _ h2.2
      _ ≤ p.1 := Nat.mul_div_le _ _
  have hcover : progs K N ⊆ (slots (K + 1)).biUnion T := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hmem p hp
    obtain ⟨i, j, hij, hj, hcij⟩ := h (p.1 - K * p.2) p.2 h1 (by omega)
    rw [Finset.mem_biUnion]
    refine ⟨⟨j, i⟩, ?_, Finset.mem_filter.mpr ⟨hp, hcij⟩⟩
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hij⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  rintro ⟨j, i⟩ hs
  obtain ⟨hj, hij⟩ := Finset.mem_sigma.mp hs
  rw [Finset.mem_range] at hj hij
  simp only at hj hij
  apply Finset.card_le_card_of_injOn
    (fun p : (Σ _ : ℕ, ℕ) => (p.1 - K * p.2 + i * p.2, p.1 - K * p.2 + j * p.2))
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨h1, h2, h3⟩ := hmem p hp1
    have h4 : i * p.2 < j * p.2 := Nat.mul_lt_mul_of_pos_right hij h1
    have h5 : j * p.2 ≤ K * p.2 := Nat.mul_le_mul_right _ (by omega)
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_, hp2⟩)
    · exact Finset.mem_range.mpr (by simp only; omega)
    · exact Finset.mem_range.mpr (by simp only; omega)
    · simp only
      omega
  · rintro ⟨b, d⟩ hp ⟨b', d'⟩ hp' heq
    obtain ⟨h1, h2, h3⟩ := hmem _ (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
    obtain ⟨h1', h2', h3'⟩ := hmem _ (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
    simp only [Prod.mk.injEq] at heq h1 h2 h3 h1' h2' h3'
    obtain ⟨e1, e2⟩ := heq
    obtain ⟨g, rfl⟩ : ∃ g, j = i + g := ⟨j - i, by omega⟩
    have hg : 0 < g := by omega
    rw [Nat.add_mul, Nat.add_mul] at e2
    have e3 : g * d = g * d' := by omega
    have e4 : d = d' := Nat.eq_of_mul_eq_mul_left hg e3
    subst e4
    have e5 : b = b' := by omega
    subst e5
    rfl

theorem forces_large (k t : ℕ) (hk : 3 ≤ k) (ht : 2 * t = k * (k - 1) ^ 2) :
    RainbowForces k t := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at ht
  have hK : 2 ≤ K := by omega
  have ht0 : K < t := by nlinarith
  refine ⟨by omega, ?_⟩
  intro n hn c hc
  by_contra hcon
  have hbad : ∀ a d, 0 < d → a + K * d < t * n →
      ∃ i j, i < j ∧ j < K + 1 ∧ c (a + i * d) = c (a + j * d) := by
    intro a d hd hlt
    by_contra h1
    apply hcon
    refine ⟨a, d, hd, by simpa using hlt, ?_⟩
    intro i j hij hj heq
    exact h1 ⟨i, j, hij, hj, heq⟩
  have h1 := few_bad K (t * n) c hbad
  have h2 := slots_card (K + 1)
  have h3 := equalPairs_card c hc
  have h4 := progs_lower K (t * n) (by omega)
  rw [Nat.add_sub_cancel] at h2
  set S := (progs K (t * n)).card
  set E := (equalPairs (t * n) c).card
  set P := (slots (K + 1)).card
  have hN : 0 < t * n := Nat.mul_pos (by omega) hn
  have k1 : 4 * K * S ≤ (K + 1) * K ^ 2 * (2 * E) := by
    calc 4 * K * S ≤ 4 * K * (P * E) := Nat.mul_le_mul_left _ h1
      _ = K * (P * 2) * (2 * E) := by ring
      _ = (K + 1) * K ^ 2 * (2 * E) := by rw [h2]; ring
  have k2 : (K + 1) * K ^ 2 * (2 * E) + 2 * t * (t * n) ≤ 2 * (t * n) ^ 2 := by
    calc (K + 1) * K ^ 2 * (2 * E) + 2 * t * (t * n) = 2 * t * (2 * E + t * n) := by rw [ht]; ring
      _ ≤ 2 * t * (t * n * n) := Nat.mul_le_mul_left _ h3
      _ = 2 * (t * n) ^ 2 := by ring
  have k3 : t * (t * n) ≤ K * (t * n) := by nlinarith
  have k4 := Nat.le_of_mul_le_mul_right k3 hN
  omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k hk
  have heven : 2 ∣ k * (k - 1) ^ 2 := by
    obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_two, ← Nat.mul_assoc]
    apply Dvd.dvd.mul_right
    rw [Nat.mul_comm]
    exact (Nat.even_mul_succ_self K).two_dvd
  obtain ⟨t, ht⟩ := heven
  have hf := forces_large k t hk ht.symm
  have hex : ∃ u, RainbowForces k u := ⟨t, hf⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun u hu => Nat.find_min' hex hu⟩, ?_⟩
  rw [ht]
  exact Nat.mul_le_mul_left 2 (Nat.find_min' hex hf)
