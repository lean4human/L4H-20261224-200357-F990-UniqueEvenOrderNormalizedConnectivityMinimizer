import ConeProof.ConeFinalReduction

open scoped BigOperators
open Finset

namespace Cone

/-- Weighted Cauchy inequality for one unrestricted term and a finite block. -/
theorem weighted_block_cauchy {V : Type*} (s : Finset V) (x : V → ℝ) (a b : ℝ)
    (positive : 0 ≤ b) :
    b*(a+∑ v ∈ s, x v)^2 ≤
      ((s.card : ℝ)+b)*(a^2+b*∑ v ∈ s, x v^2) := by
  by_cases empty : s = ∅
  · subst s
    simp
  · let size : ℝ := s.card
    let sum := ∑ v ∈ s, x v
    let norm := ∑ v ∈ s, x v^2
    have size_pos : 0 < size := by
      dsimp [size]
      exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty empty))
    have cs : sum^2 ≤ size*norm := sq_sum_le_card_mul_sum_sq
    have correction := mul_nonneg (mul_nonneg positive (by linarith : 0 ≤ size+b)) (sub_nonneg.mpr cs)
    have term : 0 ≤ size*((size+b)*(a^2+b*norm)-b*(a+sum)^2) := by
      nlinarith only [correction,sq_nonneg (size*a-b*sum)]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right term size_pos)

theorem finite_pair_energy {V : Type*} (s : Finset V) (x : V → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (x i-x j)^2)/2 =
      (s.card : ℝ)*(∑ i ∈ s, x i^2)-(∑ i ∈ s, x i)^2 := by
  have point (i j : V) : (x i-x j)^2 = x i^2 + x j^2 - (2*x i)*x j := by ring
  simp_rw [point,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← sum_mul]
  simp only [← mul_sum]
  ring

theorem neighbor_pair_energy {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℝ) (a : V) :
    by classical exact
      (∑ i ∈ G.neighborFinset a, ∑ j ∈ G.neighborFinset a, (x i-x j)^2)/2 =
      (G.degree a : ℝ)*(∑ i ∈ G.neighborFinset a, (x i-x a)^2) -
        (∑ i ∈ G.neighborFinset a, (x a-x i))^2 := by
  classical
  let shifted (i : V) := x i-x a
  have equal : (∑ i ∈ G.neighborFinset a, ∑ j ∈ G.neighborFinset a, (x i-x j)^2) =
      ∑ i ∈ G.neighborFinset a, ∑ j ∈ G.neighborFinset a, (shifted i-shifted j)^2 := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [shifted]
    ring
  rw [equal,finite_pair_energy,G.card_neighborFinset_eq_degree]
  congr 1
  rw [show (∑ i ∈ G.neighborFinset a, shifted i) = -(∑ i ∈ G.neighborFinset a, (x a-x i)) by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [shifted]
    ring]
  ring

end Cone
