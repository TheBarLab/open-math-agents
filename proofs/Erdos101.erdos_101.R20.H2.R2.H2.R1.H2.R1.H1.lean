import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1

-- Proof of Erdos101.erdos_101.R20.H2.R2.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

namespace OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1_H1Helper


open EuclideanGeometry
open scoped Classical BigOperators Finset

def dot3 (a b : Fin 3 → ℝ) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma dot3_cross3_left (u v : Fin 3 → ℝ) : dot3 (cross3 u v) u = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_cross3_right (u v : Fin 3 → ℝ) : dot3 (cross3 u v) v = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_alpha_u (u v : Fin 3 → ℝ) :
    dot3 (cross3 v (cross3 u v)) u = dot3 (cross3 u v) (cross3 u v) := by
  simp [dot3, cross3]; ring

lemma dot3_alpha_v (u v : Fin 3 → ℝ) : dot3 (cross3 v (cross3 u v)) v = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_alpha_n (u v : Fin 3 → ℝ) : dot3 (cross3 v (cross3 u v)) (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_beta_u (u v : Fin 3 → ℝ) : dot3 (cross3 (cross3 u v) u) u = 0 := by
  simp [dot3, cross3]; ring

lemma dot3_beta_v (u v : Fin 3 → ℝ) :
    dot3 (cross3 (cross3 u v) u) v = dot3 (cross3 u v) (cross3 u v) := by
  simp [dot3, cross3]; ring

lemma dot3_beta_n (u v : Fin 3 → ℝ) : dot3 (cross3 (cross3 u v) u) (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

lemma basis_expand (u v x : Fin 3 → ℝ) (i : Fin 3) :
    dot3 (cross3 u v) (cross3 u v) * x i =
      dot3 (cross3 v (cross3 u v)) x * u i +
      dot3 (cross3 (cross3 u v) u) x * v i +
      dot3 (cross3 u v) x * (cross3 u v) i := by
  fin_cases i <;> simp [dot3, cross3] <;> ring

lemma dual_expand (u v w z : Fin 3 → ℝ) :
    dot3 (cross3 u v) (cross3 u v) * dot3 w z =
      dot3 w u * dot3 (cross3 v (cross3 u v)) z +
      dot3 w v * dot3 (cross3 (cross3 u v) u) z +
      dot3 w (cross3 u v) * dot3 (cross3 u v) z := by
  simp [dot3, cross3]; ring

lemma dot3_self_pos {a : Fin 3 → ℝ} (ha : a ≠ 0) : 0 < dot3 a a := by
  have hnn : 0 ≤ a 0 * a 0 ∧ 0 ≤ a 1 * a 1 ∧ 0 ≤ a 2 * a 2 :=
    ⟨mul_self_nonneg _, mul_self_nonneg _, mul_self_nonneg _⟩
  by_contra hle
  push Not at hle
  have h0 : a 0 = 0 := mul_self_eq_zero.mp (by unfold dot3 at hle; linarith)
  have h1 : a 1 = 0 := mul_self_eq_zero.mp (by unfold dot3 at hle; linarith)
  have h2 : a 2 = 0 := mul_self_eq_zero.mp (by unfold dot3 at hle; linarith)
  apply ha; ext i; fin_cases i <;> simp [h0, h1, h2]

lemma cross3_ne_zero {a b : Fin 3 → ℝ} (hb : b ≠ 0) (hni : ∀ t : ℝ, a ≠ t • b) :
    cross3 a b ≠ 0 := by
  intro hc
  have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by simpa [cross3] using congrFun hc 0
  have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by simpa [cross3] using congrFun hc 1
  have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by simpa [cross3] using congrFun hc 2
  by_cases h0 : b 0 ≠ 0
  · apply hni (a 0 / b 0)
    ext j; simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases j
    · change a 0 = a 0 / b 0 * b 0; field_simp [h0]
    · change a 1 = a 0 / b 0 * b 1; field_simp [h0]; linarith
    · change a 2 = a 0 / b 0 * b 2; field_simp [h0]; linarith
  · push Not at h0
    by_cases h1 : b 1 ≠ 0
    · apply hni (a 1 / b 1)
      ext j; simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases j
      · change a 0 = a 1 / b 1 * b 0; field_simp [h1]; linarith
      · change a 1 = a 1 / b 1 * b 1; field_simp [h1]
      · change a 2 = a 1 / b 1 * b 2; field_simp [h1]; linarith
    · push Not at h1
      have h2 : b 2 ≠ 0 := by
        intro h2
        apply hb
        ext j; fin_cases j
        · exact h0
        · exact h1
        · exact h2
      apply hni (a 2 / b 2)
      ext j; simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases j
      · change a 0 = a 2 / b 2 * b 0; field_simp [h2]; linarith
      · change a 1 = a 2 / b 2 * b 1; field_simp [h2]; linarith
      · change a 2 = a 2 / b 2 * b 2; field_simp [h2]

lemma colinear_of_two_orth {x z w1 w2 : Fin 3 → ℝ}
    (hz : z ≠ 0) (hni : ∀ t : ℝ, x ≠ t • z) (hw2 : w2 ≠ 0)
    (h1x : dot3 w1 x = 0) (h1z : dot3 w1 z = 0)
    (h2x : dot3 w2 x = 0) (h2z : dot3 w2 z = 0) :
    ∃ t : ℝ, w1 = t • w2 := by
  let m := cross3 x z
  have hm : m ≠ 0 := cross3_ne_zero hz hni
  have hD : 0 < dot3 m m := dot3_self_pos hm
  have h1m : ∀ i : Fin 3, dot3 m m * w1 i = dot3 w1 m * m i := by
    intro i
    have h := dual_expand x z w1 (Pi.single i 1)
    have hwi : dot3 w1 (Pi.single i 1) = w1 i := by fin_cases i <;> simp [dot3]
    have hmi : dot3 m (Pi.single i 1) = m i := by fin_cases i <;> simp [dot3]
    rw [hwi, h1x, h1z, hmi] at h; linarith
  have h2m : ∀ i : Fin 3, dot3 m m * w2 i = dot3 w2 m * m i := by
    intro i
    have h := dual_expand x z w2 (Pi.single i 1)
    have hwi : dot3 w2 (Pi.single i 1) = w2 i := by fin_cases i <;> simp [dot3]
    have hmi : dot3 m (Pi.single i 1) = m i := by fin_cases i <;> simp [dot3]
    rw [hwi, h2x, h2z, hmi] at h; linarith
  have hw2m : dot3 w2 m ≠ 0 := by
    intro h0; apply hw2; ext i
    have hi := h2m i; rw [h0, zero_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hD.ne'
  refine ⟨dot3 w1 m / dot3 w2 m, ?_⟩
  ext i; simp only [Pi.smul_apply, smul_eq_mul]
  have h1i := h1m i; have h2i := h2m i
  have hmul : dot3 m m * (dot3 w2 m * w1 i) = dot3 m m * (dot3 w1 m * w2 i) := by
    calc dot3 m m * (dot3 w2 m * w1 i)
        = dot3 w2 m * (dot3 m m * w1 i) := by ring
      _ = dot3 w2 m * (dot3 w1 m * m i) := by rw [h1i]
      _ = dot3 w1 m * (dot3 w2 m * m i) := by ring
      _ = dot3 w1 m * (dot3 m m * w2 i) := by rw [← h2i]
      _ = dot3 m m * (dot3 w1 m * w2 i) := by ring
  have hcross : dot3 w2 m * w1 i = dot3 w1 m * w2 i := mul_left_cancel₀ hD.ne' hmul
  field_simp [hw2m]; linarith

lemma dot3_add (a b c : Fin 3 → ℝ) : dot3 (a + b) c = dot3 a c + dot3 b c := by
  simp [dot3]; ring

lemma dot3_sub (a b c : Fin 3 → ℝ) : dot3 (a - b) c = dot3 a c - dot3 b c := by
  simp [dot3]; ring

lemma dot3_smul (t : ℝ) (a c : Fin 3 → ℝ) : dot3 (t • a) c = t * dot3 a c := by
  simp [dot3]; ring

def lift (p : ℝ²) : Fin 3 → ℝ := ![p 0, p 1, 1]

lemma lift_inj : Function.Injective lift := by
  intro p q h
  have h0 : p 0 = q 0 := by have := congrFun h 0; simpa [lift] using this
  have h1 : p 1 = q 1 := by have := congrFun h 1; simpa [lift] using this
  ext i; fin_cases i <;> assumption

lemma lift_ne_zero (p : ℝ²) : lift p ≠ 0 := by
  intro h; have := congrFun h 2; simp [lift] at this

lemma lift_proj_indep {p q : ℝ²} (hpq : p ≠ q) (t : ℝ) : lift p ≠ t • lift q := by
  intro h
  have h2 : (1 : ℝ) = t * 1 := by have := congrFun h 2; simpa [lift] using this
  have ht : t = 1 := by linarith
  rw [ht, one_smul] at h
  exact hpq (lift_inj h)

lemma mem_line_iff_dot3_cross3 {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ dot3 (cross3 (lift p) (lift q)) (lift r) = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, lift, dot3, cross3]
    ring
  · intro h0
    simp [lift, dot3, cross3] at h0
    have hdet : (r 0 - p 0) * (q 1 - p 1) = (r 1 - p 1) * (q 0 - p 0) := by linarith
    by_cases hx : q 0 - p 0 ≠ 0
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i; fin_cases i
      · change (AffineMap.lineMap p q ((r 0 - p 0) / (q 0 - p 0))) 0 = r 0
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hx]; ring
      · change (AffineMap.lineMap p q ((r 0 - p 0) / (q 0 - p 0))) 1 = r 1
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hx]; linarith
    · push Not at hx
      have hy : q 1 - p 1 ≠ 0 := by
        intro hy; apply hpq; ext i; fin_cases i
        · change p 0 = q 0; linarith
        · change p 1 = q 1; linarith
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      ext i; fin_cases i
      · change (AffineMap.lineMap p q ((r 1 - p 1) / (q 1 - p 1))) 0 = r 0
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hrx : r 0 - p 0 = 0 := by
          have : (r 0 - p 0) * (q 1 - p 1) = 0 := by rw [hdet, hx, mul_zero]
          exact (mul_eq_zero.mp this).resolve_right hy
        rw [hx, mul_zero]; linarith
      · change (AffineMap.lineMap p q ((r 1 - p 1) / (q 1 - p 1))) 1 = r 1
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hy]; ring

lemma card_filter_line_le_four {S : Finset ℝ²} (hNC : NonCollinearFor 5 (S : Set ℝ²))
    (p q : ℝ²) : (S.filter (fun r => r ∈ line[ℝ, p, q])).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ (S.filter (fun r => r ∈ line[ℝ, p, q])).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  apply hNC (U : Set ℝ²)
    (Finset.coe_subset.mpr (hUsub.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by simpa using hUcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, fun r hr => ?_⟩
  have hrmem : r ∈ line[ℝ, p, q] := (Finset.mem_filter.mp (hUsub (Finset.mem_coe.mp hr))).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrmem
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩

theorem two_center_chart :
    ∀ S T : Finset ℝ², ∀ u v : ℝ²,
      NonCollinearFor 5 (S : Set ℝ²) →
      u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
      (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x]) →
      ∃ P T' L : Finset (ℝ × ℝ),
        P.card ≤ S.card ∧
        S.card ≤ P.card + 4 ∧
        T' ⊆ P ∧
        T.card ≤ T'.card + 4 ∧
        (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
        (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
        (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
        (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
        (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
        (∀ p ∈ T',
          (P.filter (fun q => q.1 = p.1)).card = 3 ∧
          (P.filter (fun q => q.2 = p.2)).card = 3) := by
  intro S T u0 v0 hNC hu0S hv0S hu0v0 hTS hT
  -- Lift S, T, and L₄(S) into projective space (Fin 3 → ℝ)
  let V : Finset (Fin 3 → ℝ) := S.image lift
  let Slift : Finset (Fin 3 → ℝ) := T.image lift
  let u : Fin 3 → ℝ := lift u0
  let v : Fin 3 → ℝ := lift v0
  have hVcard : V.card = S.card := Finset.card_image_of_injective S lift_inj
  have hScard : Slift.card = T.card := Finset.card_image_of_injective T lift_inj
  have huV : u ∈ V := Finset.mem_image_of_mem lift hu0S
  have hvV : v ∈ V := Finset.mem_image_of_mem lift hv0S
  have huv : u ≠ v := fun h => hu0v0 (lift_inj h)
  have hSV : Slift ⊆ V := Finset.image_subset_image hTS
  have hVnz : ∀ x ∈ V, x ≠ 0 := by
    rintro _ hx; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx; exact lift_ne_zero p
  have hVproj : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∀ t : ℝ, x ≠ t • y := by
    intro x hx y hy hxy t
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    exact lift_proj_indep (fun h => hxy (congrArg lift h)) t
  have hV4 : ∀ w : Fin 3 → ℝ, w ≠ 0 → (V.filter (fun x => dot3 w x = 0)).card ≤ 4 := by
    intro w hw
    have himg : V.filter (fun x => dot3 w x = 0) = (S.filter (fun p => dot3 w (lift p) = 0)).image lift := by
      ext x; simp only [V, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h0⟩; exact ⟨p, ⟨hp, h0⟩, rfl⟩
      · rintro ⟨p, ⟨hp, h0⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, h0⟩
    rw [himg, Finset.card_image_of_injective _ lift_inj]
    by_cases h2 : (S.filter (fun p => dot3 w (lift p) = 0)).card ≤ 1
    · omega
    · push Not at h2
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
      have hpw : dot3 w (lift p) = 0 := (Finset.mem_filter.mp hp).2
      have hqw : dot3 w (lift q) = 0 := (Finset.mem_filter.mp hq).2
      have hsub : S.filter (fun r => dot3 w (lift r) = 0) ⊆ S.filter (fun r => r ∈ line[ℝ, p, q]) := by
        intro r hr
        obtain ⟨hrS, hrw⟩ := Finset.mem_filter.mp hr
        refine Finset.mem_filter.mpr ⟨hrS, (mem_line_iff_dot3_cross3 hpq).mpr ?_⟩
        let m := cross3 (lift p) (lift q)
        have hm : m ≠ 0 := cross3_ne_zero (lift_ne_zero q) (lift_proj_indep hpq)
        obtain ⟨t, ht⟩ := colinear_of_two_orth (lift_ne_zero q) (lift_proj_indep hpq) hm
          hpw hqw (dot3_cross3_left _ _) (dot3_cross3_right _ _)
        have ht0 : t ≠ 0 := by intro h; rw [h, zero_smul] at ht; exact hw ht
        rw [ht, dot3_smul] at hrw
        exact (mul_eq_zero.mp hrw).resolve_left ht0
      exact (Finset.card_le_card hsub).trans (card_filter_line_le_four hNC p q)
  -- Finite set of 4-point lines and their homogeneous normal vectors W
  let L4 : Finset (AffineSubspace ℝ ℝ²) :=
    (S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).filter
      (fun ℓ => ℓ ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hL4_iff : ∀ ℓ : AffineSubspace ℝ ℝ², ℓ ∈ L4 ↔ ℓ ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro ℓ
    simp only [L4, Finset.mem_filter, Finset.mem_image, Finset.mem_offDiag, and_iff_right_iff_imp]
    rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
    exact ⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩
  have hL4_ncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = L4.card := by
    have heq : linesWithPointsFor 4 (S : Set ℝ²) = (L4 : Set (AffineSubspace ℝ ℝ²)) := by
      ext ℓ; exact (hL4_iff ℓ).symm
    rw [heq, Set.ncard_coe_finset]
  have hL4_rep : ∀ ℓ : AffineSubspace ℝ ℝ², ℓ ∈ L4 →
      ∃ p q : ℝ², p ≠ q ∧ ℓ = line[ℝ, p, q] := by
    intro ℓ hℓ
    obtain ⟨⟨p, _, q, _, hpq, hline⟩, _⟩ := (hL4_iff ℓ).mp hℓ
    exact ⟨p, q, hpq, hline.symm⟩
  let lineVec : AffineSubspace ℝ ℝ² → (Fin 3 → ℝ) := fun ℓ =>
    if h : ℓ ∈ L4 then
      let p := (hL4_rep ℓ h).choose
      let q := (hL4_rep ℓ h).choose_spec.choose
      cross3 (lift p) (lift q)
    else 0
  have hlineVec_prop : ∀ ℓ ∈ L4,
      lineVec ℓ ≠ 0 ∧ (∀ r : ℝ², dot3 (lineVec ℓ) (lift r) = 0 ↔ r ∈ ℓ) := by
    intro ℓ hℓ
    have hd : lineVec ℓ =
        cross3 (lift (hL4_rep ℓ hℓ).choose) (lift (hL4_rep ℓ hℓ).choose_spec.choose) := by
      simp [lineVec, hℓ]
    obtain ⟨hpq, hline⟩ := (hL4_rep ℓ hℓ).choose_spec.choose_spec
    rw [hd]
    refine ⟨cross3_ne_zero (lift_ne_zero _) (lift_proj_indep hpq), fun r => ?_⟩
    have hmem : r ∈ ℓ ↔ r ∈ line[ℝ, (hL4_rep ℓ hℓ).choose, (hL4_rep ℓ hℓ).choose_spec.choose] :=
      iff_of_eq (congrArg (fun L : AffineSubspace ℝ ℝ² => r ∈ L) hline)
    rw [hmem, mem_line_iff_dot3_cross3 hpq]
  have hlineVec_inj : Set.InjOn lineVec (L4 : Set (AffineSubspace ℝ ℝ²)) := by
    intro ℓ1 hℓ1 ℓ2 hℓ2 heq
    have h1 := (hlineVec_prop ℓ1 hℓ1).2
    have h2 := (hlineVec_prop ℓ2 hℓ2).2
    ext r; rw [← h1 r, ← h2 r, heq]
  let W : Finset (Fin 3 → ℝ) := L4.image lineVec
  have hWcard : W.card = L4.card := Finset.card_image_of_injOn hlineVec_inj
  have hW4 : ∀ w ∈ W, w ≠ 0 ∧ (V.filter (fun x => dot3 w x = 0)).card = 4 := by
    intro w hw
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hne, hiff⟩ := hlineVec_prop ℓ hℓ
    refine ⟨hne, ?_⟩
    have himg : V.filter (fun x => dot3 (lineVec ℓ) x = 0) = (S.filter (fun r => r ∈ ℓ)).image lift := by
      ext x; simp only [V, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, h0⟩; exact ⟨r, ⟨hr, (hiff r).mp h0⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hmem⟩, rfl⟩; exact ⟨⟨r, hr, rfl⟩, (hiff r).mpr hmem⟩
    rw [himg, Finset.card_image_of_injective _ lift_inj]
    have h4 : ((ℓ : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := ((hL4_iff ℓ).mp hℓ).2
    have hset : ((S.filter (fun r => r ∈ ℓ) : Finset ℝ²) : Set ℝ²) = (ℓ : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext r; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset, h4]
  have hWproj : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2 := by
    intro w1 hw1 w2 hw2 hne t hsc
    obtain ⟨ℓ1, hℓ1, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨ℓ2, hℓ2, rfl⟩ := Finset.mem_image.mp hw2
    have h1ne := (hlineVec_prop ℓ1 hℓ1).1
    have ht0 : t ≠ 0 := by intro h; rw [h, zero_smul] at hsc; exact h1ne hsc
    have hℓeq : ℓ1 = ℓ2 := by
      ext r
      rw [← (hlineVec_prop ℓ1 hℓ1).2 r, ← (hlineVec_prop ℓ2 hℓ2).2 r, hsc, dot3_smul]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_left ht0, fun h => by rw [h, mul_zero]⟩
    exact hne (congrArg lineVec hℓeq)
  have hSconn : ∀ x ∈ Slift,
      (∃ w ∈ W, dot3 w u = 0 ∧ dot3 w x = 0) ∧
      (∃ w ∈ W, dot3 w v = 0 ∧ dot3 w x = 0) := by
    intro x hx
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, hux4, hvx4, _⟩ := hT p hpT
    have huxL4 : line[ℝ, u0, p] ∈ L4 := (hL4_iff _).mpr hux4
    have hvxL4 : line[ℝ, v0, p] ∈ L4 := (hL4_iff _).mpr hvx4
    refine ⟨⟨lineVec line[ℝ, u0, p], Finset.mem_image_of_mem lineVec huxL4,
        ((hlineVec_prop _ huxL4).2 u0).mpr (left_mem_affineSpan_pair ℝ u0 p),
        ((hlineVec_prop _ huxL4).2 p).mpr (right_mem_affineSpan_pair ℝ u0 p)⟩,
      ⟨lineVec line[ℝ, v0, p], Finset.mem_image_of_mem lineVec hvxL4,
        ((hlineVec_prop _ hvxL4).2 v0).mpr (left_mem_affineSpan_pair ℝ v0 p),
        ((hlineVec_prop _ hvxL4).2 p).mpr (right_mem_affineSpan_pair ℝ v0 p)⟩⟩
  -- Projective-to-affine chart sending u, v to horizontal/vertical infinity
  let n : Fin 3 → ℝ := cross3 u v
  let α : Fin 3 → ℝ := cross3 v n
  let β : Fin 3 → ℝ := cross3 n u
  let D2 : ℝ := dot3 n n
  have hn_ne : n ≠ 0 := cross3_ne_zero (hVnz v hvV) (hVproj u huV v hvV huv)
  have hD2 : 0 < D2 := dot3_self_pos hn_ne
  let Vinf : Finset (Fin 3 → ℝ) := V.filter (fun x => dot3 n x = 0)
  have hVinf_le4 : Vinf.card ≤ 4 := hV4 n hn_ne
  have hu_inf : u ∈ Vinf := Finset.mem_filter.mpr ⟨huV, dot3_cross3_left u v⟩
  have hv_inf : v ∈ Vinf := Finset.mem_filter.mpr ⟨hvV, dot3_cross3_right u v⟩
  let Vaff : Finset (Fin 3 → ℝ) := V \ Vinf
  let Saff : Finset (Fin 3 → ℝ) := Slift \ Vinf
  have hVaff_nz : ∀ x ∈ Vaff, dot3 n x ≠ 0 := by
    intro x hx h0
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h0⟩)
  let φ : (Fin 3 → ℝ) → ℝ × ℝ := fun x => (dot3 α x / dot3 n x, dot3 β x / dot3 n x)
  have hφ_inj : Set.InjOn φ (Vaff : Set (Fin 3 → ℝ)) := by
    intro x hx y hy hxy
    have hnx : dot3 n x ≠ 0 := hVaff_nz x hx
    have hny : dot3 n y ≠ 0 := hVaff_nz y hy
    have h1 : dot3 α x / dot3 n x = dot3 α y / dot3 n y := congrArg Prod.fst hxy
    have h2 : dot3 β x / dot3 n x = dot3 β y / dot3 n y := congrArg Prod.snd hxy
    let c : ℝ := dot3 n x / dot3 n y
    have hα : dot3 α x = c * dot3 α y := by dsimp [c]; field_simp [hnx, hny] at h1 ⊢; linarith
    have hβ : dot3 β x = c * dot3 β y := by dsimp [c]; field_simp [hnx, hny] at h2 ⊢; linarith
    have hγ : dot3 n x = c * dot3 n y := by dsimp [c]; field_simp [hny]
    have hscale : x = c • y := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]
      have hx' := basis_expand u v x i; have hy' := basis_expand u v y i
      have hmul : D2 * x i = D2 * (c * y i) := by
        calc D2 * x i
            = dot3 α x * u i + dot3 β x * v i + dot3 n x * n i := hx'
          _ = c * (dot3 α y * u i + dot3 β y * v i + dot3 n y * n i) := by rw [hα, hβ, hγ]; ring
          _ = c * (D2 * y i) := by rw [← hy']
          _ = D2 * (c * y i) := by ring
      exact mul_left_cancel₀ hD2.ne' hmul
    by_contra hne
    exact hVproj x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hne c hscale
  let P : Finset (ℝ × ℝ) := Vaff.image φ
  let T' : Finset (ℝ × ℝ) := Saff.image φ
  let Wgood : Finset (Fin 3 → ℝ) := W.filter (fun w => ∀ z ∈ Vinf, dot3 w z ≠ 0)
  let ψ : (Fin 3 → ℝ) → ℝ × ℝ := fun w => (-(dot3 w u) / dot3 w v, -(dot3 w n) / dot3 w v)
  let L : Finset (ℝ × ℝ) := Wgood.image ψ
  have hWgood_wv : ∀ w ∈ Wgood, dot3 w v ≠ 0 :=
    fun w hw => (Finset.mem_filter.mp hw).2 v hv_inf
  have hWgood_eq : ∀ w ∈ Wgood, ∀ x ∈ Vaff,
      dot3 w x = 0 ↔ (φ x).2 = (ψ w).1 * (φ x).1 + (ψ w).2 := by
    intro w hw x hx
    have hnx : dot3 n x ≠ 0 := hVaff_nz x hx
    have hwv : dot3 w v ≠ 0 := hWgood_wv w hw
    have hexp := dual_expand u v w x
    dsimp [φ, ψ]
    constructor
    · intro hwx; rw [hwx, mul_zero] at hexp; field_simp [hnx, hwv]; linarith
    · intro hline
      have hlin2 : dot3 w v * dot3 β x = -(dot3 w u * dot3 α x) - dot3 w n * dot3 n x := by
        have h := congrArg (fun r : ℝ => r * (dot3 w v * dot3 n x)) hline
        have hl : dot3 β x / dot3 n x * (dot3 w v * dot3 n x) = dot3 w v * dot3 β x := by
          field_simp [hnx]
        have hr : (-(dot3 w u) / dot3 w v * (dot3 α x / dot3 n x) + -(dot3 w n) / dot3 w v) *
            (dot3 w v * dot3 n x) = -(dot3 w u * dot3 α x) - dot3 w n * dot3 n x := by
          field_simp [hnx, hwv]; ring
        linarith
      have hz : D2 * dot3 w x = 0 := by linarith
      exact (mul_eq_zero.mp hz).resolve_left hD2.ne'
  have hψ_inj : Set.InjOn ψ (Wgood : Set (Fin 3 → ℝ)) := by
    intro w1 hw1 w2 hw2 hψeq
    have hw1v : dot3 w1 v ≠ 0 := hWgood_wv w1 hw1
    have hw2v : dot3 w2 v ≠ 0 := hWgood_wv w2 hw2
    have h1 : -(dot3 w1 u) / dot3 w1 v = -(dot3 w2 u) / dot3 w2 v := congrArg Prod.fst hψeq
    have h2 : -(dot3 w1 n) / dot3 w1 v = -(dot3 w2 n) / dot3 w2 v := congrArg Prod.snd hψeq
    let t : ℝ := dot3 w1 v / dot3 w2 v
    have htu : dot3 w1 u = t * dot3 w2 u := by dsimp [t]; field_simp [hw1v, hw2v] at h1 ⊢; linarith
    have htv : dot3 w1 v = t * dot3 w2 v := by dsimp [t]; field_simp [hw2v]
    have htn : dot3 w1 n = t * dot3 w2 n := by dsimp [t]; field_simp [hw1v, hw2v] at h2 ⊢; linarith
    have hscale : w1 = t • w2 := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]
      have hd1 := dual_expand u v w1 (Pi.single i 1)
      have hd2 := dual_expand u v w2 (Pi.single i 1)
      have hw1i : dot3 w1 (Pi.single i 1) = w1 i := by fin_cases i <;> simp [dot3]
      have hw2i : dot3 w2 (Pi.single i 1) = w2 i := by fin_cases i <;> simp [dot3]
      rw [hw1i] at hd1; rw [hw2i] at hd2
      have hmul : D2 * w1 i = D2 * (t * w2 i) := by
        calc D2 * w1 i
            = dot3 w1 u * dot3 α (Pi.single i 1) + dot3 w1 v * dot3 β (Pi.single i 1) +
                dot3 w1 n * dot3 n (Pi.single i 1) := hd1
          _ = t * (dot3 w2 u * dot3 α (Pi.single i 1) + dot3 w2 v * dot3 β (Pi.single i 1) +
                dot3 w2 n * dot3 n (Pi.single i 1)) := by rw [htu, htv, htn]; ring
          _ = t * (D2 * w2 i) := by rw [← hd2]
          _ = D2 * (t * w2 i) := by ring
      exact mul_left_cancel₀ hD2.ne' hmul
    by_contra hne
    exact hWproj w1 (Finset.mem_filter.mp hw1).1 w2 (Finset.mem_filter.mp hw2).1 hne t hscale
  have hP_card : P.card = Vaff.card := Finset.card_image_of_injOn hφ_inj
  have hSaff_sub : Saff ⊆ Vaff := Finset.sdiff_subset_sdiff hSV Finset.Subset.rfl
  have hT'_card : T'.card = Saff.card := Finset.card_image_of_injOn (hφ_inj.mono hSaff_sub)
  have hL_card : L.card = Wgood.card := Finset.card_image_of_injOn hψ_inj
  refine ⟨P, T', L, ?_, ?_, Finset.image_subset_image hSaff_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP_card, ← hVcard]; exact Finset.card_le_card Finset.sdiff_subset
  · rw [hP_card, ← hVcard]
    have hsum : Vaff.card + Vinf.card = V.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  · rw [hT'_card, ← hScard]
    have hsub : Slift ∩ Vinf ⊆ Vinf := Finset.inter_subset_right
    have hsum : Saff.card + (Slift ∩ Vinf).card = Slift.card := by
      rw [Finset.card_sdiff_add_card_inter]
    have hle : (Slift ∩ Vinf).card ≤ 4 := (Finset.card_le_card hsub).trans hVinf_le4
    omega
  · -- Global line loss bound: |L₄(S)| ≤ |L| + 4 * |S|
    rw [hL4_ncard, ← hWcard, hL_card, ← hVcard]
    have hsplit : (W \ Wgood).card + Wgood.card = W.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hbad_sub : W \ Wgood ⊆ Vinf.biUnion (fun z => W.filter (fun w => dot3 w z = 0)) := by
      intro w hw
      obtain ⟨hwW, hnotgood⟩ := Finset.mem_sdiff.mp hw
      have hex : ∃ z ∈ Vinf, dot3 w z = 0 := by
        by_contra hall; push Not at hall
        exact hnotgood (Finset.mem_filter.mpr ⟨hwW, hall⟩)
      obtain ⟨z, hz, h0⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨hwW, h0⟩⟩
    have hdeg_le : ∀ z ∈ Vinf, (W.filter (fun w => dot3 w z = 0)).card ≤ V.card := by
      intro z hz
      have hzV : z ∈ V := (Finset.mem_filter.mp hz).1
      let Wz := W.filter (fun w => dot3 w z = 0)
      have hex_y : ∀ w : {y // y ∈ Wz}, ∃ x ∈ V, x ≠ z ∧ dot3 w.1 x = 0 := by
        intro w
        have hwW : w.1 ∈ W := (Finset.mem_filter.mp w.2).1
        have h4 := (hW4 w.1 hwW).2
        have hpos : 0 < ((V.filter (fun x => dot3 w.1 x = 0)).erase z).card := by
          have hmem : z ∈ V.filter (fun x => dot3 w.1 x = 0) :=
            Finset.mem_filter.mpr ⟨hzV, (Finset.mem_filter.mp w.2).2⟩
          rw [Finset.card_erase_of_mem hmem, h4]; decide
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        obtain ⟨hxz, hxflt⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxV, hwx⟩ := Finset.mem_filter.mp hxflt
        exact ⟨x, hxV, hxz, hwx⟩
      choose gy hgyV hgy_ne hgy_orth using hex_y
      have hle : Wz.attach.card ≤ V.card := by
        refine Finset.card_le_card_of_injOn gy (fun w _ => hgyV w) ?_
        intro w1 _ w2 _ heq
        have hw1W : w1.1 ∈ W := (Finset.mem_filter.mp w1.2).1
        have hw2W : w2.1 ∈ W := (Finset.mem_filter.mp w2.2).1
        have h1z : dot3 w1.1 z = 0 := (Finset.mem_filter.mp w1.2).2
        have h2z : dot3 w2.1 z = 0 := (Finset.mem_filter.mp w2.2).2
        have h2y : dot3 w2.1 (gy w1) = 0 := heq ▸ hgy_orth w2
        obtain ⟨t, ht⟩ := colinear_of_two_orth (hVnz z hzV)
          (hVproj (gy w1) (hgyV w1) z hzV (hgy_ne w1)) (hW4 w2.1 hw2W).1
          (hgy_orth w1) h1z h2y h2z
        by_contra hne
        exact hWproj w1.1 hw1W w2.1 hw2W (fun h => hne (Subtype.ext h)) t ht
      rwa [Finset.card_attach] at hle
    have hbad_le : (W \ Wgood).card ≤ 4 * V.card := by
      calc (W \ Wgood).card
          ≤ (Vinf.biUnion (fun z => W.filter (fun w => dot3 w z = 0))).card :=
            Finset.card_le_card hbad_sub
        _ ≤ ∑ z ∈ Vinf, (W.filter (fun w => dot3 w z = 0)).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ Vinf, V.card := Finset.sum_le_sum hdeg_le
        _ = Vinf.card * V.card := by simp
        _ ≤ 4 * V.card := Nat.mul_le_mul_right V.card hVinf_le4
    omega
  · -- Vertical cap ≤ 3
    intro a
    let wa : Fin 3 → ℝ := α - a • n
    have hwa_ne : wa ≠ 0 := by
      intro h0
      have hdot : dot3 wa u = 0 := by rw [h0]; simp [dot3]
      have hval : dot3 wa u = D2 := by
        dsimp [wa]; rw [dot3_sub, dot3_smul, dot3_alpha_u, dot3_cross3_left]; ring
      linarith
    have hv_in : v ∈ V.filter (fun x => dot3 wa x = 0) := by
      refine Finset.mem_filter.mpr ⟨hvV, ?_⟩
      dsimp [wa]; rw [dot3_sub, dot3_smul, dot3_alpha_v, dot3_cross3_right]; ring
    have hcard_le : (P.filter (fun p => p.1 = a)).card ≤
        ((V.filter (fun x => dot3 wa x = 0)).erase v).card := by
      have himg : P.filter (fun p => p.1 = a) = (Vaff.filter (fun x => (φ x).1 = a)).image φ := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩
        · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h⟩
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hxaff, hxa⟩ := Finset.mem_filter.mp hx
      have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
      have hxv : x ≠ v := fun h => (Finset.mem_sdiff.mp hxaff).2 (h ▸ hv_inf)
      refine Finset.mem_erase.mpr ⟨hxv, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxaff).1, ?_⟩⟩
      dsimp [wa]; rw [dot3_sub, dot3_smul]; dsimp [φ] at hxa
      have := (div_eq_iff hnx).mp hxa; linarith
    have hle4 : (V.filter (fun x => dot3 wa x = 0)).card ≤ 4 := hV4 wa hwa_ne
    rw [Finset.card_erase_of_mem hv_in] at hcard_le; omega
  · -- Horizontal cap ≤ 3
    intro b
    let wb : Fin 3 → ℝ := β - b • n
    have hwb_ne : wb ≠ 0 := by
      intro h0
      have hdot : dot3 wb v = 0 := by rw [h0]; simp [dot3]
      have hval : dot3 wb v = D2 := by
        dsimp [wb]; rw [dot3_sub, dot3_smul, dot3_beta_v, dot3_cross3_right]; ring
      linarith
    have hu_in : u ∈ V.filter (fun x => dot3 wb x = 0) := by
      refine Finset.mem_filter.mpr ⟨huV, ?_⟩
      dsimp [wb]; rw [dot3_sub, dot3_smul, dot3_beta_u, dot3_cross3_left]; ring
    have hcard_le : (P.filter (fun p => p.2 = b)).card ≤
        ((V.filter (fun x => dot3 wb x = 0)).erase u).card := by
      have himg : P.filter (fun p => p.2 = b) = (Vaff.filter (fun x => (φ x).2 = b)).image φ := by
        ext p; simp only [P, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩
        · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h⟩
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hxaff, hxb⟩ := Finset.mem_filter.mp hx
      have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
      have hxu : x ≠ u := fun h => (Finset.mem_sdiff.mp hxaff).2 (h ▸ hu_inf)
      refine Finset.mem_erase.mpr ⟨hxu, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxaff).1, ?_⟩⟩
      dsimp [wb]; rw [dot3_sub, dot3_smul]; dsimp [φ] at hxb
      have := (div_eq_iff hnx).mp hxb; linarith
    have hle4 : (V.filter (fun x => dot3 wb x = 0)).card ≤ 4 := hV4 wb hwb_ne
    rw [Finset.card_erase_of_mem hu_in] at hcard_le; omega
  · -- Affine line cap ≤ 4
    intro l
    let wl : Fin 3 → ℝ := l.1 • α - β + l.2 • n
    have hwl_ne : wl ≠ 0 := by
      intro h0
      have hdot : dot3 wl v = 0 := by rw [h0]; simp [dot3]
      have hval : dot3 wl v = -D2 := by
        dsimp [wl]
        rw [dot3_add, dot3_sub, dot3_smul, dot3_smul, dot3_alpha_v, dot3_beta_v, dot3_cross3_right]
        ring
      linarith
    have himg : P.filter (fun p => p.2 = l.1 * p.1 + l.2) =
        (Vaff.filter (fun x => (φ x).2 = l.1 * (φ x).1 + l.2)).image φ := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, h⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, h⟩
    rw [himg, Finset.card_image_of_injOn (hφ_inj.mono (Finset.filter_subset _ _))]
    have hsub : Vaff.filter (fun x => (φ x).2 = l.1 * (φ x).1 + l.2) ⊆
        V.filter (fun x => dot3 wl x = 0) := by
      intro x hx
      obtain ⟨hxaff, hxl⟩ := Finset.mem_filter.mp hx
      have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxaff).1, ?_⟩
      dsimp [wl]; rw [dot3_add, dot3_sub, dot3_smul, dot3_smul]; dsimp [φ] at hxl
      have hmul := congrArg (fun r : ℝ => r * dot3 n x) hxl
      have h1 : dot3 β x / dot3 n x * dot3 n x = dot3 β x := div_mul_cancel₀ _ hnx
      have h2 : (l.1 * (dot3 α x / dot3 n x) + l.2) * dot3 n x =
          l.1 * dot3 α x + l.2 * dot3 n x := by field_simp [hnx]
      linarith
    exact (Finset.card_le_card hsub).trans (hV4 wl hwl_ne)
  · -- Lines in L have exactly 4 points
    intro l hl
    obtain ⟨w, hwgood, rfl⟩ := Finset.mem_image.mp hl
    have hwW : w ∈ W := (Finset.mem_filter.mp hwgood).1
    have himg : P.filter (fun p => p.2 = (ψ w).1 * p.1 + (ψ w).2) =
        (V.filter (fun x => dot3 w x = 0)).image φ := by
      ext p; simp only [P, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hxaff, rfl⟩, hpl⟩
        exact ⟨x, ⟨(Finset.mem_sdiff.mp hxaff).1, (hWgood_eq w hwgood x hxaff).mpr hpl⟩, rfl⟩
      · rintro ⟨x, ⟨hxV, hwx⟩, rfl⟩
        have hxaff : x ∈ Vaff :=
          Finset.mem_sdiff.mpr ⟨hxV, fun hxinf => (Finset.mem_filter.mp hwgood).2 x hxinf hwx⟩
        exact ⟨⟨x, hxaff, rfl⟩, (hWgood_eq w hwgood x hxaff).mp hwx⟩
    have hsub_aff : V.filter (fun x => dot3 w x = 0) ⊆ Vaff := by
      intro x hx; obtain ⟨hxV, hwx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxV, fun hxinf => (Finset.mem_filter.mp hwgood).2 x hxinf hwx⟩
    rw [himg, Finset.card_image_of_injOn (hφ_inj.mono hsub_aff)]
    exact (hW4 w hwW).2
  · -- Every p ∈ T' has 3 points in its column and 3 in its row
    intro p hp
    obtain ⟨x, hxSaff, rfl⟩ := Finset.mem_image.mp hp
    have hxS : x ∈ Slift := (Finset.mem_sdiff.mp hxSaff).1
    have hxaff : x ∈ Vaff := hSaff_sub hxSaff
    have hnx : dot3 n x ≠ 0 := hVaff_nz x hxaff
    obtain ⟨⟨wu, hwuW, hwuu, hwux⟩, ⟨wv, hwvW, hwvv, hwvx⟩⟩ := hSconn x hxS
    refine ⟨?_, ?_⟩
    · -- Column count = 3 using wv through v and x
      have hwvu : dot3 wv u ≠ 0 := by
        intro h0
        have hwvn : dot3 wv n = 0 := by
          have hexp := dual_expand u v wv x
          rw [hwvx, mul_zero, h0, hwvv, zero_mul, zero_mul, zero_add, zero_add] at hexp
          exact (mul_eq_zero.mp hexp.symm).resolve_right hnx
        apply (hW4 wv hwvW).1
        ext i
        have hd := dual_expand u v wv (Pi.single i 1)
        have hwi : dot3 wv (Pi.single i 1) = wv i := by fin_cases i <;> simp [dot3]
        rw [hwi, h0, hwvv, hwvn, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left hD2.ne'
      have hcol_eq : ∀ z ∈ Vaff, dot3 wv z = 0 ↔ (φ z).1 = (φ x).1 := by
        intro z hz
        have hnz : dot3 n z ≠ 0 := hVaff_nz z hz
        have ex := dual_expand u v wv x; have ez := dual_expand u v wv z
        rw [hwvx, mul_zero, hwvv, zero_mul, add_zero] at ex
        rw [hwvv, zero_mul, add_zero] at ez
        dsimp [φ]
        constructor
        · intro hwvz; rw [hwvz, mul_zero] at ez; rw [div_eq_div_iff hnz hnx]
          have h1 : dot3 wv u * (dot3 α z * dot3 n x - dot3 α x * dot3 n z) = 0 := by
            linear_combination dot3 n x * ez.symm - dot3 n z * ex.symm
          linarith [(mul_eq_zero.mp h1).resolve_left hwvu]
        · intro hdiv
          have hcross : dot3 α z * dot3 n x = dot3 α x * dot3 n z := (div_eq_div_iff hnz hnx).mp hdiv
          have h1 : D2 * dot3 n x * dot3 wv z = 0 := by
            linear_combination dot3 n x * ez - dot3 n z * ex + dot3 wv u * hcross
          exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hD2.ne' hnx)
      have hsub_aff : (V.filter (fun z => dot3 wv z = 0)).erase v ⊆ Vaff := by
        intro z hz
        obtain ⟨hzv, hzflt⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzV, hwvz⟩ := Finset.mem_filter.mp hzflt
        refine Finset.mem_sdiff.mpr ⟨hzV, fun hzinf => ?_⟩
        have hnz : dot3 n z = 0 := (Finset.mem_filter.mp hzinf).2
        have ez := dual_expand u v wv z
        rw [hwvz, mul_zero, hwvv, zero_mul, add_zero, hnz, mul_zero, add_zero] at ez
        have hαz : dot3 α z = 0 := (mul_eq_zero.mp ez.symm).resolve_left hwvu
        have hscale : z = (dot3 β z / D2) • v := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul]
          have hb := basis_expand u v z i
          rw [hαz, zero_mul, zero_add, hnz, zero_mul, add_zero] at hb
          field_simp [hD2.ne']; linarith
        exact hVproj z hzV v hvV hzv (dot3 β z / D2) hscale
      have himg : P.filter (fun q => q.1 = (φ x).1) =
          ((V.filter (fun z => dot3 wv z = 0)).erase v).image φ := by
        ext q; simp only [P, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨z, hzaff, rfl⟩, hqz⟩
          have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hzaff).2 (h ▸ hv_inf)
          exact ⟨z, ⟨hzv, (Finset.mem_sdiff.mp hzaff).1, (hcol_eq z hzaff).mpr hqz⟩, rfl⟩
        · rintro ⟨z, ⟨hzv, hzV, hwvz⟩, rfl⟩
          have hzaff : z ∈ Vaff := hsub_aff (Finset.mem_erase.mpr ⟨hzv, Finset.mem_filter.mpr ⟨hzV, hwvz⟩⟩)
          exact ⟨⟨z, hzaff, rfl⟩, (hcol_eq z hzaff).mp hwvz⟩
      have hv_mem : v ∈ V.filter (fun z => dot3 wv z = 0) := Finset.mem_filter.mpr ⟨hvV, hwvv⟩
      have hcard4 : (V.filter (fun z => dot3 wv z = 0)).card = 4 := (hW4 wv hwvW).2
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono hsub_aff),
        Finset.card_erase_of_mem hv_mem, hcard4]
    · -- Row count = 3 using wu through u and x
      have hwuv : dot3 wu v ≠ 0 := by
        intro h0
        have hwun : dot3 wu n = 0 := by
          have hexp := dual_expand u v wu x
          rw [hwux, mul_zero, hwuu, h0, zero_mul, zero_mul, zero_add, zero_add] at hexp
          exact (mul_eq_zero.mp hexp.symm).resolve_right hnx
        apply (hW4 wu hwuW).1
        ext i
        have hd := dual_expand u v wu (Pi.single i 1)
        have hwi : dot3 wu (Pi.single i 1) = wu i := by fin_cases i <;> simp [dot3]
        rw [hwi, hwuu, h0, hwun, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at hd
        exact (mul_eq_zero.mp hd).resolve_left hD2.ne'
      have hrow_eq : ∀ z ∈ Vaff, dot3 wu z = 0 ↔ (φ z).2 = (φ x).2 := by
        intro z hz
        have hnz : dot3 n z ≠ 0 := hVaff_nz z hz
        have ex := dual_expand u v wu x; have ez := dual_expand u v wu z
        rw [hwux, mul_zero, hwuu, zero_mul, zero_add] at ex
        rw [hwuu, zero_mul, zero_add] at ez
        dsimp [φ]
        constructor
        · intro hwuz; rw [hwuz, mul_zero] at ez; rw [div_eq_div_iff hnz hnx]
          have h1 : dot3 wu v * (dot3 β z * dot3 n x - dot3 β x * dot3 n z) = 0 := by
            linear_combination dot3 n x * ez.symm - dot3 n z * ex.symm
          linarith [(mul_eq_zero.mp h1).resolve_left hwuv]
        · intro hdiv
          have hcross : dot3 β z * dot3 n x = dot3 β x * dot3 n z := (div_eq_div_iff hnz hnx).mp hdiv
          have h1 : D2 * dot3 n x * dot3 wu z = 0 := by
            linear_combination dot3 n x * ez - dot3 n z * ex + dot3 wu v * hcross
          exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hD2.ne' hnx)
      have hsub_aff : (V.filter (fun z => dot3 wu z = 0)).erase u ⊆ Vaff := by
        intro z hz
        obtain ⟨hzu, hzflt⟩ := Finset.mem_erase.mp hz
        obtain ⟨hzV, hwuz⟩ := Finset.mem_filter.mp hzflt
        refine Finset.mem_sdiff.mpr ⟨hzV, fun hzinf => ?_⟩
        have hnz : dot3 n z = 0 := (Finset.mem_filter.mp hzinf).2
        have ez := dual_expand u v wu z
        rw [hwuz, mul_zero, hwuu, zero_mul, zero_add, hnz, mul_zero, add_zero] at ez
        have hβz : dot3 β z = 0 := (mul_eq_zero.mp ez.symm).resolve_left hwuv
        have hscale : z = (dot3 α z / D2) • u := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul]
          have hb := basis_expand u v z i
          rw [hβz, zero_mul, add_zero, hnz, zero_mul, add_zero] at hb
          field_simp [hD2.ne']; linarith
        exact hVproj z hzV u huV hzu (dot3 α z / D2) hscale
      have himg : P.filter (fun q => q.2 = (φ x).2) =
          ((V.filter (fun z => dot3 wu z = 0)).erase u).image φ := by
        ext q; simp only [P, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨z, hzaff, rfl⟩, hqz⟩
          have hzu : z ≠ u := fun h => (Finset.mem_sdiff.mp hzaff).2 (h ▸ hu_inf)
          exact ⟨z, ⟨hzu, (Finset.mem_sdiff.mp hzaff).1, (hrow_eq z hzaff).mpr hqz⟩, rfl⟩
        · rintro ⟨z, ⟨hzu, hzV, hwuz⟩, rfl⟩
          have hzaff : z ∈ Vaff := hsub_aff (Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨hzV, hwuz⟩⟩)
          exact ⟨⟨z, hzaff, rfl⟩, (hrow_eq z hzaff).mp hwuz⟩
      have hu_mem : u ∈ V.filter (fun z => dot3 wu z = 0) := Finset.mem_filter.mpr ⟨huV, hwuu⟩
      have hcard4 : (V.filter (fun z => dot3 wu z = 0)).card = 4 := (hW4 wu hwuW).2
      rw [himg, Finset.card_image_of_injOn (hφ_inj.mono hsub_aff),
        Finset.card_erase_of_mem hu_mem, hcard4]


end OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1_H1Helper.two_center_chart
