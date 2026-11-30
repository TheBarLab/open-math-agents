import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1

-- Proof of OpenQuantumProblem35.ame_8_4_open.R1.H1.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of Single-Ququart $\mathbb{Z}/4\mathbb{Z}$ Weyl to 2-Qubit $\mathbb{F}_2^2$-Pauli Basis Expansion

We prove `OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H1`: every single-ququart
$\mathbb{Z}/4\mathbb{Z}$ Heisenberg–Weyl matrix expands explicitly in the orthogonal 16-element
2-qubit Pauli basis with coefficients `c u v = (1 / 4) * ∑ s, ∑ t, W(a, b; s, t) * P(u, v; s, t)`,
preserving both the identity (`(0, 0)`) and the 15-dimensional traceless subspace (`(a, b) ≠ (0, 0)`).
-/

namespace OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H1

open scoped BigOperators

def bitXor4 (x u : Fin 4) : Fin 4 :=
  ⟨((x.1 / 2 + u.1 / 2) % 2) * 2 + (x.1 % 2 + u.1 % 2) % 2, by omega⟩

def bitDot4 (v x : Fin 4) : ℕ :=
  (v.1 / 2) * (x.1 / 2) + (v.1 % 2) * (x.1 % 2)

noncomputable def weyl4 (a b x y : Fin 4) : ℂ :=
  if y = ⟨(x.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩ then
    Complex.exp (2 * Real.pi * Complex.I * ((b.1 * x.1 : ℕ) : ℂ) / (4 : ℂ))
  else 0

def pauli4 (u v x y : Fin 4) : ℂ :=
  if y = bitXor4 x u then (-1 : ℂ) ^ bitDot4 v x else 0

lemma exp_two_pi_I_div_four_pow (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (4 : ℂ)) = Complex.I ^ k := by
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (4 : ℂ)) = Complex.I := by
    have harg : (2 * Real.pi * Complex.I / (4 : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h2 : (2 * Real.pi * Complex.I * (k : ℂ) / (4 : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I / (4 : ℂ)) := by ring
  rw [h2, Complex.exp_nat_mul, h1]

lemma bitXor4_eq_iff (a b c : Fin 4) : b = bitXor4 a c ↔ c = bitXor4 a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma bitXor4_self_cancel (x t : Fin 4) : bitXor4 x (bitXor4 x t) = t := by
  fin_cases x <;> fin_cases t <;> decide

lemma bitXor4_zero_right (x : Fin 4) : bitXor4 x 0 = x := by
  fin_cases x <;> decide

lemma bitDot4_zero_left (x : Fin 4) : bitDot4 0 x = 0 := by
  fin_cases x <;> decide

lemma pauli_v_orth (s x : Fin 4) :
    (1 / 4 : ℂ) * ∑ v : Fin 4, (-1 : ℂ) ^ bitDot4 v s * (-1 : ℂ) ^ bitDot4 v x =
      if s = x then 1 else 0 := by
  fin_cases s <;> fin_cases x <;>
    simp only [Fin.sum_univ_four, bitDot4, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num

lemma pauli4_completeness (s t x y : Fin 4) :
    (1 / 4 : ℂ) * ∑ u : Fin 4, ∑ v : Fin 4, pauli4 u v s t * pauli4 u v x y =
      if s = x ∧ t = y then 1 else 0 := by
  rw [Finset.sum_eq_single (bitXor4 s t)]
  · have hst : t = bitXor4 s (bitXor4 s t) := (bitXor4_self_cancel s t).symm
    by_cases hxy : y = bitXor4 x (bitXor4 s t)
    · have hterm : ∀ v : Fin 4,
          pauli4 (bitXor4 s t) v s t * pauli4 (bitXor4 s t) v x y =
            (-1 : ℂ) ^ bitDot4 v s * (-1 : ℂ) ^ bitDot4 v x := by
        intro v
        dsimp only [pauli4]
        rw [if_pos hst, if_pos hxy]
      simp_rw [hterm]
      rw [pauli_v_orth s x]
      by_cases hsx : s = x
      · subst hsx
        have hty : t = y := by rw [hxy, bitXor4_self_cancel]
        simp only [hty, and_self, ↓reduceIte]
      · simp only [hsx, false_and, ↓reduceIte]
    · have hterm : ∀ v : Fin 4,
          pauli4 (bitXor4 s t) v s t * pauli4 (bitXor4 s t) v x y = 0 := by
        intro v
        simp only [pauli4, hxy, ↓reduceIte, mul_zero]
      simp_rw [hterm]
      have hnot : ¬ (s = x ∧ t = y) := by
        rintro ⟨rfl, rfl⟩
        exact hxy (bitXor4_self_cancel s t).symm
      simp only [Finset.sum_const_zero, mul_zero, hnot, ↓reduceIte]
  · intro u _ hune
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne : t ≠ bitXor4 s u := fun h => hune ((bitXor4_eq_iff s t u).mp h)
    simp only [pauli4, hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma weyl4_trace_zero {a b : Fin 4} (hab : a.1 ≠ 0 ∨ b.1 ≠ 0) :
    ∑ s : Fin 4, weyl4 a b s s = 0 := by
  by_cases ha : a.1 = 0
  · have hb : b.1 ≠ 0 := hab.resolve_left (not_not.mpr ha)
    have hterm : ∀ s : Fin 4, weyl4 a b s s = Complex.I ^ (b.1 * s.1) := by
      intro s
      have hself : s = ⟨(s.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext; simp only [ha, add_zero, Nat.mod_eq_of_lt s.2]
      dsimp only [weyl4]
      rw [if_pos hself]
      exact exp_two_pi_I_div_four_pow (b.1 * s.1)
    simp_rw [hterm]
    have h3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    have h4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have h6 : Complex.I ^ 6 = -1 := by
      calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    have h9 : Complex.I ^ 9 = Complex.I := by
      calc Complex.I ^ 9 = (Complex.I ^ 2) ^ 4 * Complex.I := by ring
        _ = Complex.I := by rw [Complex.I_sq]; ring
    fin_cases b
    · exact absurd rfl hb
    · rw [Fin.sum_univ_four]
      change Complex.I ^ (1 * 0) + Complex.I ^ (1 * 1) + Complex.I ^ (1 * 2) + Complex.I ^ (1 * 3) = 0
      rw [show (1 * 0 : ℕ) = 0 by decide, show (1 * 1 : ℕ) = 1 by decide,
          show (1 * 2 : ℕ) = 2 by decide, show (1 * 3 : ℕ) = 3 by decide,
          pow_zero, pow_one, Complex.I_sq, h3]
      ring
    · rw [Fin.sum_univ_four]
      change Complex.I ^ (2 * 0) + Complex.I ^ (2 * 1) + Complex.I ^ (2 * 2) + Complex.I ^ (2 * 3) = 0
      rw [show (2 * 0 : ℕ) = 0 by decide, show (2 * 1 : ℕ) = 2 by decide,
          show (2 * 2 : ℕ) = 4 by decide, show (2 * 3 : ℕ) = 6 by decide,
          pow_zero, Complex.I_sq, h4, h6]
      ring
    · rw [Fin.sum_univ_four]
      change Complex.I ^ (3 * 0) + Complex.I ^ (3 * 1) + Complex.I ^ (3 * 2) + Complex.I ^ (3 * 3) = 0
      rw [show (3 * 0 : ℕ) = 0 by decide, show (3 * 1 : ℕ) = 3 by decide,
          show (3 * 2 : ℕ) = 6 by decide, show (3 * 3 : ℕ) = 9 by decide,
          pow_zero, h3, h6, h9]
      ring
  · refine Finset.sum_eq_zero fun s _ => ?_
    have hne : s ≠ ⟨(s.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
      fin_cases a <;> fin_cases s <;> first | exact absurd rfl ha | decide
    simp only [weyl4, hne, ↓reduceIte]

lemma pauli4_trace_zero {u v : Fin 4} (huv : u.1 ≠ 0 ∨ v.1 ≠ 0) :
    ∑ s : Fin 4, pauli4 u v s s = 0 := by
  by_cases hu : u.1 = 0
  · have hv : v.1 ≠ 0 := huv.resolve_left (not_not.mpr hu)
    have hu0 : u = 0 := Fin.ext hu
    subst hu0
    have hterm : ∀ s : Fin 4, pauli4 0 v s s = (-1 : ℂ) ^ bitDot4 v s := fun s => by
      simp only [pauli4, bitXor4_zero_right, ↓reduceIte]
    simp_rw [hterm]
    fin_cases v
    · exact absurd rfl hv
    · rw [Fin.sum_univ_four]; simp only [bitDot4]; norm_num
    · rw [Fin.sum_univ_four]; simp only [bitDot4]; norm_num
    · rw [Fin.sum_univ_four]; simp only [bitDot4]; norm_num
  · refine Finset.sum_eq_zero fun s _ => ?_
    have hne : s ≠ bitXor4 s u := by
      fin_cases u <;> fin_cases s <;> first | exact absurd rfl hu | decide
    simp only [pauli4, hne, ↓reduceIte]

theorem weyl4_pauli4_basis_expansion :
    OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H1 := by
  intro a b
  let c : Fin 4 → Fin 4 → ℂ := fun u v =>
    (1 / 4 : ℂ) * ∑ s : Fin 4, ∑ t : Fin 4, weyl4 a b s t * pauli4 u v s t
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hab
    dsimp only [c]
    have hinner : ∀ s : Fin 4, ∑ t : Fin 4, weyl4 a b s t * pauli4 0 0 s t = weyl4 a b s s := by
      intro s
      rw [Finset.sum_eq_single s]
      · simp only [pauli4, bitXor4_zero_right, bitDot4_zero_left, ↓reduceIte, pow_zero, mul_one]
      · intro t _ hts
        simp only [pauli4, bitXor4_zero_right, hts, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ s) h
    simp_rw [hinner]
    rw [weyl4_trace_zero hab, mul_zero]
  · intro ha hb u v huv
    dsimp only [c]
    have hinner : ∀ s : Fin 4, ∑ t : Fin 4, weyl4 a b s t * pauli4 u v s t = pauli4 u v s s := by
      intro s
      have hself : s = ⟨(s.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
        apply Fin.ext; simp only [ha, add_zero, Nat.mod_eq_of_lt s.2]
      rw [Finset.sum_eq_single s]
      · dsimp only [weyl4]
        rw [if_pos hself, hb]
        simp
      · intro t _ hts
        have hne : t ≠ ⟨(s.1 + a.1) % 4, Nat.mod_lt _ (by decide)⟩ := by
          rw [← hself]; exact hts
        simp only [weyl4, hne, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ s) h
    simp_rw [hinner]
    rw [pauli4_trace_zero huv, mul_zero]
  · intro x y
    change weyl4 a b x y = ∑ u : Fin 4, ∑ v : Fin 4, c u v * pauli4 u v x y
    dsimp only [c]
    have hswap :
        ∑ u : Fin 4, ∑ v : Fin 4,
          ((1 / 4 : ℂ) * ∑ s : Fin 4, ∑ t : Fin 4, weyl4 a b s t * pauli4 u v s t) * pauli4 u v x y =
        ∑ s : Fin 4, ∑ t : Fin 4,
          weyl4 a b s t *
            ((1 / 4 : ℂ) * ∑ u : Fin 4, ∑ v : Fin 4, pauli4 u v s t * pauli4 u v x y) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ u : Fin 4, ∑ v : Fin 4, ∑ s : Fin 4, ∑ t : Fin 4,
            (1 / 4 : ℂ) * (weyl4 a b s t * pauli4 u v s t) * pauli4 u v x y
            = ∑ u : Fin 4, ∑ s : Fin 4, ∑ v : Fin 4, ∑ t : Fin 4,
                (1 / 4 : ℂ) * (weyl4 a b s t * pauli4 u v s t) * pauli4 u v x y := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ s : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4, ∑ t : Fin 4,
              (1 / 4 : ℂ) * (weyl4 a b s t * pauli4 u v s t) * pauli4 u v x y := Finset.sum_comm
        _ = ∑ s : Fin 4, ∑ u : Fin 4, ∑ t : Fin 4, ∑ v : Fin 4,
              (1 / 4 : ℂ) * (weyl4 a b s t * pauli4 u v s t) * pauli4 u v x y := by
              refine Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ s : Fin 4, ∑ t : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
              (1 / 4 : ℂ) * (weyl4 a b s t * pauli4 u v s t) * pauli4 u v x y := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
        _ = ∑ s : Fin 4, ∑ t : Fin 4, ∑ u : Fin 4, ∑ v : Fin 4,
              weyl4 a b s t * ((1 / 4 : ℂ) * (pauli4 u v s t * pauli4 u v x y)) := by
              refine Finset.sum_congr rfl fun s _ =>
                Finset.sum_congr rfl fun t _ =>
                  Finset.sum_congr rfl fun u _ =>
                    Finset.sum_congr rfl fun v _ => by ring
    rw [hswap]
    simp_rw [pauli4_completeness]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp only [and_self, ↓reduceIte, mul_one]
      · intro t _ hty
        have hne : ¬ (x = x ∧ t = y) := fun h => hty h.2
        rw [if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro s _ hsx
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : ¬ (s = x ∧ t = y) := fun h => hsx h.1
      rw [if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h

end OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H1

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H1 :=
  OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H1.weyl4_pauli4_basis_expansion
