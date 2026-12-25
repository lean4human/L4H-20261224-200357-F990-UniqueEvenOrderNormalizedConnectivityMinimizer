import Target
import ConeProof.ConeScalar

namespace Cone

theorem candidate_connected (s : ℕ) : (balancedTwoCliqueCone s).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  let hub : Fin (2*s+2) := ⟨0, by omega⟩
  refine ⟨hub, fun j => ?_⟩
  by_cases hj : hub = j
  · rw [← hj]
  · exact (show (balancedTwoCliqueCone s).Adj hub j from ⟨hj, Or.inl rfl⟩).reachable

theorem complement_disconnected (s : ℕ) : ¬(balancedTwoCliqueCone s)ᶜ.Connected := by
  let hub : Fin (2*s+2) := ⟨0, by omega⟩
  let v : Fin (2*s+2) := ⟨1, by omega⟩
  have ne : hub ≠ v := by
    intro eq
    have h : (0 : ℕ) = 1 := congrArg Fin.val eq
    omega
  have empty : (balancedTwoCliqueCone s)ᶜ.neighborSet hub = ∅ := by
    ext j
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.compl_adj, Set.mem_empty_iff_false]
    exact ⟨fun ⟨hne,hn⟩ => hn ⟨hne, Or.inl rfl⟩, False.elim⟩
  intro h
  exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty ne empty (h hub v)

theorem candidate_pair_eq_gap (s : ℕ) :
    normalizedPair (balancedTwoCliqueCone s) = normalizedGap (balancedTwoCliqueCone s) := by
  have hz : normalizedGap (balancedTwoCliqueCone s)ᶜ = 0 := by
    unfold normalizedGap
    exact ite_eq_right (complement_disconnected s)
  simp [normalizedPair, hz]

theorem finite_wrong_pair_impossible {α : Type*} [Fintype α] [DecidableEq α] {i j : α}
    (hne : i ≠ j) (hN : 3 ≤ Fintype.card α) (z : α → ℝ) (hi : 0 < z i) (hj : 0 < z j)
    (sq : (∑ k, z k ^ 2) = 1)
    (wrong : (Fintype.card α : ℝ)-2/((Fintype.card α : ℝ)+1)+4*z i*z j ≤ (∑ k, z k)^2) :
    False := by
  let rest := ((Finset.univ : Finset α).erase i).erase j
  have mem_i : i ∈ (Finset.univ : Finset α) := Finset.mem_univ i
  have mem_j : j ∈ (Finset.univ : Finset α).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  have size : rest.card+2 = Fintype.card α := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem mem_j, Finset.card_erase_of_mem mem_i, Finset.card_univ]
    omega
  have sizeR : (rest.card : ℝ) = (Fintype.card α : ℝ)-2 := by
    have h : (rest.card : ℝ)+2 = (Fintype.card α : ℝ) := by exact_mod_cast size
    linarith
  have partition (f : α → ℝ) :
      (∑ k ∈ rest, f k) + f i + f j = ∑ k, f k := by
    have h₁ := Finset.sum_erase_add _ f mem_j
    have h₂ := Finset.sum_erase_add _ f mem_i
    dsimp [rest]
    linarith
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq rest (fun _ => (1 : ℝ)) z
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sizeR] at cauchy
  have hNR : (3 : ℝ) ≤ Fintype.card α := by exact_mod_cast hN
  apply wrong_pair_impossible hNR hi hj ((partition (fun k => z k^2)).trans sq) cauchy
  rwa [partition z]

theorem centered_sign_cauchy {α : Type*} [Fintype α] [Nonempty α] (y : α → ℝ)
    (hy : (∑ i, y i) = 0) (hy2 : (∑ i, y i^2) = 1) :
    (∑ i, |y i|)^2 ≤ (Fintype.card α : ℝ) -
      (∑ i, if 0 < y i then (1 : ℝ) else -1)^2 / (Fintype.card α : ℝ) := by
  let N : ℝ := Fintype.card α
  let σ : α → ℝ := fun i => if 0 < y i then 1 else -1
  let d := ∑ i, σ i
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos (α := α)
  have dot : (∑ i, (σ i-d/N)*y i) = ∑ i, |y i| := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ←Finset.mul_sum, hy, mul_zero, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < y i
    · simp [σ, hi, abs_of_nonneg hi.le]
    · simp [σ, hi, abs_of_nonpos (le_of_not_gt hi)]
  have sign_sq (i : α) : (σ i)^2 = 1 := by
    dsimp [σ]
    split <;> norm_num
  have coeff : (∑ i, (σ i-d/N)^2) = N-d^2/N := by
    calc
      _ = ∑ i, ((σ i)^2-(2*(d/N))*σ i+(d/N)^2) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = N-2*(d/N)*d+N*(d/N)^2 := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.mul_sum,
          sign_sq, N, d, nsmul_eq_mul]
      _ = _ := by
        field_simp [hN.ne']
        ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => σ i-d/N) y
  rw [dot, coeff, hy2, mul_one] at h
  exact h

end Cone
