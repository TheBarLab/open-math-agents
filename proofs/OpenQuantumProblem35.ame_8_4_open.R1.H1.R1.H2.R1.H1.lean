import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1

-- Proof of OpenQuantumProblem35.ame_8_4_open.R1.H1.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of the 16-Qubit Pauli–Parseval Purity Identity

We prove `OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1.H1`: for every normalized
8-ququart state `ψ : StateVector 8 4`,
$$\sum_{u, v : \mathrm{Config}\,8\,4} \|E(\psi; u, v)\|^2 = 4^8.$$

The proof embeds the identity into `ℂ` via `‖z‖² = z * star z`, applies Walsh–Hadamard character
orthogonality over `v : Config 8 4` to collapse the diagonal `x = y`, and uses the involution
`u ↦ x ⊕ u` on `Config 8 4` together with `‖ψ‖² = 1`.
-/

namespace OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1_H1

open scoped BigOperators
open OpenQuantumProblem35

def bitXor4 (x u : Fin 4) : Fin 4 :=
  ⟨((x.1 / 2 + u.1 / 2) % 2) * 2 + (x.1 % 2 + u.1 % 2) % 2, by omega⟩

def bitDot4 (v x : Fin 4) : ℕ :=
  (v.1 / 2) * (x.1 / 2) + (v.1 % 2) * (x.1 % 2)

lemma bitXor4_invol (x u : Fin 4) : bitXor4 x (bitXor4 x u) = u := by
  fin_cases x <;> fin_cases u <;> decide

lemma bitXor4_config_bijective (x : Config 8 4) :
    Function.Bijective (fun u : Config 8 4 => fun j : Fin 8 => bitXor4 (x j) (u j)) := by
  refine Function.Involutive.bijective ?_
  intro u
  funext j
  exact bitXor4_invol (x j) (u j)

lemma walsh_orth_1d (x y : Fin 4) :
    ∑ v : Fin 4, (-1 : ℂ) ^ bitDot4 v x * (-1 : ℂ) ^ bitDot4 v y =
      if x = y then (4 : ℂ) else 0 := by
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_four, bitDot4] <;> norm_num

lemma walsh_orth_8d (x y : Config 8 4) :
    ∑ v : Config 8 4,
      (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (x j)) *
        (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (y j)) =
      if x = y then (4 : ℂ) ^ 8 else 0 := by
  have hcomb : ∀ v : Config 8 4,
      (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (x j)) *
        (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (y j)) =
      ∏ j : Fin 8, ((-1 : ℂ) ^ bitDot4 (v j) (x j) * (-1 : ℂ) ^ bitDot4 (v j) (y j)) :=
    fun v => Finset.prod_mul_distrib.symm
  simp_rw [hcomb]
  rw [← Fintype.prod_sum (fun (j : Fin 8) (v : Fin 4) =>
    (-1 : ℂ) ^ bitDot4 v (x j) * (-1 : ℂ) ^ bitDot4 v (y j))]
  simp_rw [walsh_orth_1d]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j : Fin 8, x j ≠ y j := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

lemma star_neg_one_pow (k : ℕ) : star ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
  rw [star_pow, star_neg, star_one]

def pauliExp (ψ : StateVector 8 4) (u v : Config 8 4) : ℂ :=
  ∑ x : Config 8 4,
    star (ψ x) *
      (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (x j)) *
      ψ (fun j => bitXor4 (x j) (u j))

lemma pauliExp_mul_star (ψ : StateVector 8 4) (u v : Config 8 4) :
    pauliExp ψ u v * star (pauliExp ψ u v) =
    ∑ x : Config 8 4, ∑ y : Config 8 4,
      (star (ψ x) * ψ (fun j => bitXor4 (x j) (u j)) *
        ψ y * star (ψ (fun j => bitXor4 (y j) (u j)))) *
      ((∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (x j)) *
        (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (y j))) := by
  unfold pauliExp
  rw [star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul, star_mul, star_star, star_prod]
  simp_rw [star_neg_one_pow]
  ring

lemma pauliExp_sum_v (ψ : StateVector 8 4) (u : Config 8 4) :
    ∑ v : Config 8 4, pauliExp ψ u v * star (pauliExp ψ u v) =
    (4 : ℂ) ^ 8 * ∑ x : Config 8 4,
      ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ) := by
  calc
    ∑ v : Config 8 4, pauliExp ψ u v * star (pauliExp ψ u v)
        = ∑ v : Config 8 4, ∑ x : Config 8 4, ∑ y : Config 8 4,
            (star (ψ x) * ψ (fun j => bitXor4 (x j) (u j)) *
              ψ y * star (ψ (fun j => bitXor4 (y j) (u j)))) *
            ((∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (x j)) *
              (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (y j))) :=
          Finset.sum_congr rfl fun v _ => pauliExp_mul_star ψ u v
    _ = ∑ x : Config 8 4, ∑ v : Config 8 4, ∑ y : Config 8 4,
            (star (ψ x) * ψ (fun j => bitXor4 (x j) (u j)) *
              ψ y * star (ψ (fun j => bitXor4 (y j) (u j)))) *
            ((∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (x j)) *
              (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (y j))) := Finset.sum_comm
    _ = ∑ x : Config 8 4, ∑ y : Config 8 4, ∑ v : Config 8 4,
            (star (ψ x) * ψ (fun j => bitXor4 (x j) (u j)) *
              ψ y * star (ψ (fun j => bitXor4 (y j) (u j)))) *
            ((∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (x j)) *
              (∏ j : Fin 8, (-1 : ℂ) ^ bitDot4 (v j) (y j))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x : Config 8 4, ∑ y : Config 8 4,
            (star (ψ x) * ψ (fun j => bitXor4 (x j) (u j)) *
              ψ y * star (ψ (fun j => bitXor4 (y j) (u j)))) *
            (if x = y then (4 : ℂ) ^ 8 else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, walsh_orth_8d x y]
    _ = (4 : ℂ) ^ 8 * ∑ x : Config 8 4,
          ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte]
            have hx1 : ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have hx2 : ψ (fun j => bitXor4 (x j) (u j)) *
                star (ψ (fun j => bitXor4 (x j) (u j))) =
                ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc
              star (ψ x) * ψ (fun j => bitXor4 (x j) (u j)) *
                  ψ x * star (ψ (fun j => bitXor4 (x j) (u j))) * (4 : ℂ) ^ 8
                  = (4 : ℂ) ^ 8 * ((ψ x * star (ψ x)) *
                      (ψ (fun j => bitXor4 (x j) (u j)) *
                        star (ψ (fun j => bitXor4 (x j) (u j))))) := by ring
              _ = (4 : ℂ) ^ 8 * (((‖ψ x‖ ^ 2 : ℝ) : ℂ) *
                    ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ)) := by rw [hx1, hx2]
          · intro y _ hyx
            have hne : x ≠ y := hyx.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h

lemma pauliExp_parseval_real (ψ : StateVector 8 4) (hnorm : IsNormalized ψ) :
    ∑ u : Config 8 4, ∑ v : Config 8 4, ‖pauliExp ψ u v‖ ^ 2 = (4 ^ 8 : ℝ) := by
  apply Complex.ofReal_injective
  have hnorm_c : ∑ x : Config 8 4, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum]
    rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq] at hnorm
    simp [hnorm]
  have hsq_eq : ∀ u v : Config 8 4,
      ((‖pauliExp ψ u v‖ ^ 2 : ℝ) : ℂ) = pauliExp ψ u v * star (pauliExp ψ u v) := by
    intro u v
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    ((∑ u : Config 8 4, ∑ v : Config 8 4, ‖pauliExp ψ u v‖ ^ 2 : ℝ) : ℂ)
        = ∑ u : Config 8 4, ∑ v : Config 8 4, ((‖pauliExp ψ u v‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          exact Finset.sum_congr rfl fun u _ => Complex.ofReal_sum _ _
    _ = ∑ u : Config 8 4, ∑ v : Config 8 4, pauliExp ψ u v * star (pauliExp ψ u v) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsq_eq u v
    _ = ∑ u : Config 8 4,
          (4 : ℂ) ^ 8 * ∑ x : Config 8 4,
            ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun u _ => pauliExp_sum_v ψ u
    _ = (4 : ℂ) ^ 8 * ∑ u : Config 8 4, ∑ x : Config 8 4,
            ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.mul_sum]
    _ = (4 : ℂ) ^ 8 * ∑ x : Config 8 4, ∑ u : Config 8 4,
            ((‖ψ x‖ ^ 2 : ℝ) : ℂ) * ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.sum_comm]
    _ = (4 : ℂ) ^ 8 * ∑ x : Config 8 4, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]
          have hbij :
              ∑ u : Config 8 4, ((‖ψ (fun j => bitXor4 (x j) (u j))‖ ^ 2 : ℝ) : ℂ) =
              ∑ y : Config 8 4, ((‖ψ y‖ ^ 2 : ℝ) : ℂ) :=
            Fintype.sum_bijective _ (bitXor4_config_bijective x) _ _ fun _ => rfl
          rw [hbij, hnorm_c, mul_one]
    _ = ((4 ^ 8 : ℝ) : ℂ) := by
          rw [hnorm_c, mul_one]
          push_cast
          rfl

theorem pauli_parseval_purity_identity :
    OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1.H1 := by
  intro ψ hnorm
  refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_).trans
    (pauliExp_parseval_real ψ hnorm)
  have hE :
      (∑ x : Config 8 4,
        star (ψ x) *
          (∏ j : Fin 8, (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) *
          ψ (fun j => ⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩)) =
      pauliExp ψ u v := by
    unfold pauliExp
    exact Finset.sum_congr rfl fun x _ => rfl
  rw [hE]

end OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1.H1 :=
  OMA.P_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1_H1.pauli_parseval_purity_identity
