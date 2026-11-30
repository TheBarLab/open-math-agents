import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1

-- Reduction OpenQuantumProblem35.ame_8_4_open.R1.H1.R1.H2.R1 of step OpenQuantumProblem35.ame_8_4_open.R1.H1.R1.H2
-- Credit: @TheBarLab

/-!
# Shor–Laflamme / Pauli–Parseval Extremal Energy Reduction for $\mathrm{AME}(8, 4)$

We reduce `OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H2` (vanishing of all
$\sum_{w=1}^4 \binom{8}{w} 15^w = 3{,}781{,}260$ nontrivial 16-qubit Pauli moments of ququart-block
weight $1 \le w \le 4$) losslessly to a single scalar extremal energy inequality (`H2`):

* **`H1` (16-qubit Pauli–Parseval purity identity; Shor–Laflamme 1997 / Scott 2004)**:
  For every normalized 8-ququart state `ψ : StateVector 8 4`, the total squared Pauli energy is
  exact:
  $$\sum_{u, v : \mathrm{Config}\,8\,4} \left| E(\psi; u, v) \right|^2 = 4^8 = 65536.$$
* **`H2` (Single-inequality high-weight Pauli energy variational criterion)**:
  There exists a normalized 8-ququart state `ψ` whose high-weight ($w \ge 5$) Pauli energy satisfies
  $$\sum_{\substack{u, v : \mathrm{Config}\,8\,4 \\ \mathrm{wt}(u, v) \ge 5}} \left| E(\psi; u, v) \right|^2 \ge 4^8 - 1 = 65535.$$
* **`main`**: Evaluates the weight-0 identity term $|E(\psi; 0, 0)|^2 = 1$ from `IsNormalized ψ`,
  combines `H1` and `H2` to force every low-weight ($1 \le w \le 4$) squared norm to vanish, and
  concludes `E(ψ; u, v) = 0`.
-/

namespace OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1

open scoped BigOperators
open OpenQuantumProblem35

/-- 16-qubit Pauli–Parseval purity identity: for every normalized 8-ququart state `ψ`,
the squared norms of all `4^16` 2-qubit-per-ququart Pauli expectation values sum to `4^8`. -/
def H1 : Prop :=
  ∀ ψ : StateVector 8 4, IsNormalized ψ →
    ∑ u : Config 8 4, ∑ v : Config 8 4,
      ‖∑ x : Config 8 4,
        star (ψ x) *
          (∏ j : Fin 8, (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) *
          ψ (fun j => ⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩)‖ ^ 2 =
      (4 ^ 8 : ℝ)

/-- Single-inequality high-weight Pauli energy variational formulation of `AME(8, 4)` (100%
equivalent to `R1.H1.R1.H2`): there exists a normalized 8-ququart state `ψ` whose squared Pauli
expectations of ququart-block weight `≥ 5` achieve at least `4^8 - 1 = 65535`. -/
def H2 : Prop :=
  ∃ ψ : StateVector 8 4,
    IsNormalized ψ ∧
    (4 ^ 8 - 1 : ℝ) ≤
      ∑ u : Config 8 4, ∑ v : Config 8 4,
        if 5 ≤ (Finset.univ.filter fun j : Fin 8 => (u j).1 ≠ 0 ∨ (v j).1 ≠ 0).card then
          ‖∑ x : Config 8 4,
            star (ψ x) *
              (∏ j : Fin 8, (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) *
              ψ (fun j => ⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩)‖ ^ 2
        else 0

lemma pauli_zero_eq_one {ψ : StateVector 8 4} (hnorm : IsNormalized ψ)
    (u v : Config 8 4) (hu : ∀ j, u j = 0) (hv : ∀ j, v j = 0) :
    ∑ x : Config 8 4,
      star (ψ x) *
        (∏ j : Fin 8, (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) *
        ψ (fun j => ⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩) = 1 := by
  have hshift : ∀ x : Config 8 4,
      (fun j : Fin 8 =>
        (⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩ : Fin 4)) = x := by
    intro x
    funext j
    have hxj := (x j).2
    have huj : (u j).1 = 0 := by rw [hu j]; rfl
    apply Fin.ext
    dsimp only
    omega
  have hterm : ∀ x : Config 8 4,
      star (ψ x) *
        (∏ j : Fin 8, (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) *
        ψ (fun j => ⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩) =
      ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [hshift x]
    have hprod : (∏ j : Fin 8,
        (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) = 1 := by
      refine Finset.prod_eq_one fun j _ => ?_
      have hvj : (v j).1 = 0 := by rw [hv j]; rfl
      simp [hvj]
    rw [hprod, mul_one, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc
    ∑ x : Config 8 4,
        star (ψ x) *
          (∏ j : Fin 8, (-1 : ℂ) ^ (((v j).1 / 2) * ((x j).1 / 2) + ((v j).1 % 2) * ((x j).1 % 2))) *
          ψ (fun j => ⟨(((x j).1 / 2 + (u j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (u j).1 % 2) % 2, by omega⟩)
        = ∑ x : Config 8 4, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun x _ => hterm x
    _ = 1 := by
          rw [← Complex.ofReal_sum]
          rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq] at hnorm
          simp [hnorm]

lemma sum_double_ite_single {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (u₀ : α) (v₀ : β) (c : ℝ) :
    ∑ a : α, ∑ b : β, (if a = u₀ ∧ b = v₀ then c else 0) = c := by
  rw [Finset.sum_eq_single u₀]
  · rw [Finset.sum_eq_single v₀]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro h; exact absurd (Finset.mem_univ u₀) h

lemma eq_zero_of_ite_energy_split₂ {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (P : α → β → Prop) [DecidableRel P] (u₀ : α) (v₀ : β) (C : ℝ)
    (hnn : ∀ a b, 0 ≤ f a b) (htot : ∑ a : α, ∑ b : β, f a b = C)
    (h0_not : ¬ P u₀ v₀) (h0_val : f u₀ v₀ = 1)
    (hhi : C - 1 ≤ ∑ a : α, ∑ b : β, if P a b then f a b else 0)
    {u : α} {v : β} (huv_not : ¬ P u v) (huv_ne : u ≠ u₀ ∨ v ≠ v₀) : f u v = 0 := by
  classical
  have hpoint : ∀ a : α, ∀ b : β,
      (if a = u₀ ∧ b = v₀ then f u₀ v₀ else 0) +
      (if a = u ∧ b = v then f u v else 0) +
      (if P a b then f a b else 0) ≤ f a b := by
    intro a b
    by_cases h1 : a = u₀ ∧ b = v₀
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬ (a = u ∧ b = v) := by
        rintro ⟨rfl, rfl⟩
        exact huv_ne.elim (fun h => h rfl) (fun h => h rfl)
      simp [h2, h0_not]
    · by_cases h2 : a = u ∧ b = v
      · rcases h2 with ⟨rfl, rfl⟩
        simp [h1, huv_not]
      · by_cases h3 : P a b
        · simp [h1, h2, h3]
        · simp [h1, h2, h3, hnn a b]
  have hle :
      ∑ a : α, ∑ b : β,
        ((if a = u₀ ∧ b = v₀ then f u₀ v₀ else 0) +
         (if a = u ∧ b = v then f u v else 0) +
         (if P a b then f a b else 0)) ≤
      ∑ a : α, ∑ b : β, f a b :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpoint a b
  simp_rw [Finset.sum_add_distrib] at hle
  rw [sum_double_ite_single u₀ v₀ (f u₀ v₀), sum_double_ite_single u v (f u v)] at hle
  have hfq_nn : 0 ≤ f u v := hnn u v
  linarith

theorem main : H1 → H2 → OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1.H2 := by
  rintro hparseval ⟨ψ, hnorm, hhigh⟩
  refine ⟨ψ, hnorm, fun u v hwt1 hwt4 => ?_⟩
  let P : Config 8 4 → Config 8 4 → Prop := fun a b =>
    5 ≤ (Finset.univ.filter fun j : Fin 8 => (a j).1 ≠ 0 ∨ (b j).1 ≠ 0).card
  let E : Config 8 4 → Config 8 4 → ℂ := fun a b =>
    ∑ x : Config 8 4,
      star (ψ x) *
        (∏ j : Fin 8, (-1 : ℂ) ^ (((b j).1 / 2) * ((x j).1 / 2) + ((b j).1 % 2) * ((x j).1 % 2))) *
        ψ (fun j => ⟨(((x j).1 / 2 + (a j).1 / 2) % 2) * 2 + ((x j).1 % 2 + (a j).1 % 2) % 2, by omega⟩)
  let z : Config 8 4 := fun _ => 0
  have htot : ∑ a : Config 8 4, ∑ b : Config 8 4, ‖E a b‖ ^ 2 = (4 ^ 8 : ℝ) := by
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_).trans
      (hparseval ψ hnorm)
    exact congrArg (· ^ 2) (congrArg norm (Finset.sum_congr rfl fun x _ => rfl))
  have hhi : (4 ^ 8 - 1 : ℝ) ≤ ∑ a : Config 8 4, ∑ b : Config 8 4, if P a b then ‖E a b‖ ^ 2 else 0 := by
    refine hhigh.trans_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    refine if_congr Iff.rfl ?_ rfl
    exact congrArg (· ^ 2) (congrArg norm (Finset.sum_congr rfl fun x _ => rfl))
  have hz_wt : (Finset.univ.filter fun j : Fin 8 => (z j).1 ≠ 0 ∨ (z j).1 ≠ 0).card = 0 := by
    simp [z]
  have h0_not : ¬ P z z := by dsimp only [P]; omega
  have h0_val : ‖E z z‖ ^ 2 = 1 := by
    have hE0 : E z z = 1 := by
      dsimp only [E]
      exact (Finset.sum_congr rfl fun x _ => rfl).trans
        (pauli_zero_eq_one hnorm z z (fun _ => rfl) (fun _ => rfl))
    rw [hE0]
    norm_num
  have huv_not : ¬ P u v := by
    dsimp only [P]
    have : (Finset.univ.filter fun j : Fin 8 => (u j).1 ≠ 0 ∨ (v j).1 ≠ 0).card ≤ 4 := hwt4
    omega
  have huv_ne : u ≠ z ∨ v ≠ z := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    have : 1 ≤ (Finset.univ.filter fun j : Fin 8 => (z j).1 ≠ 0 ∨ (z j).1 ≠ 0).card := hwt1
    omega
  have hf0 : ‖E u v‖ ^ 2 = 0 :=
    eq_zero_of_ite_energy_split₂ (fun a b => ‖E a b‖ ^ 2) P z z (4 ^ 8 : ℝ)
      (fun _ _ => sq_nonneg _) htot h0_not h0_val hhi huv_not huv_ne
  have hEuv : E u v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hf0)
  dsimp only [E] at hEuv
  exact (Finset.sum_congr rfl fun x _ => rfl).trans hEuv

end OMA.R_OpenQuantumProblem35_ame_8_4_open_R1_H1_R1_H2_R1
