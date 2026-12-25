import ConeProof.ConeSquareLocal

open scoped BigOperators
open Finset

namespace Cone

def twoHopOnly {V : Type*} (G : SimpleGraph V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ¬ G.Adj i j ∧ ∃ k, G.Adj i k ∧ G.Adj j k
  symm := ⟨fun _ _ ⟨ne,absent,k,left,right⟩ =>
    ⟨ne.symm,fun edge => absent edge.symm,k,right,left⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem common_neighbor_energy {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → ℝ) :
    by
      classical
      exact (∑ i, ∑ j, ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ)*(x i-x j)^2) =
        ∑ k, ∑ i ∈ G.neighborFinset k, ∑ j ∈ G.neighborFinset k, (x i-x j)^2 := by
  classical
  let term i j k := if G.Adj i k ∧ G.Adj j k then (x i-x j)^2 else 0
  have left (i j : V) :
      ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ)*(x i-x j)^2 = ∑ k, term i j k := by
    have inter : (univ.filter fun k => G.Adj i k ∧ G.Adj j k) = G.neighborFinset i ∩ G.neighborFinset j := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_inter,G.mem_neighborFinset]
    unfold term
    rw [← sum_filter,inter,sum_const,nsmul_eq_mul]
  have right (k : V) : (∑ i, ∑ j, term i j k) =
      ∑ i ∈ G.neighborFinset k, ∑ j ∈ G.neighborFinset k, (x i-x j)^2 := by
    have rewrite (i j : V) : term i j k =
      if G.Adj k i then (if G.Adj k j then (x i-x j)^2 else 0) else 0 := by
      unfold term
      rw [G.adj_comm i k,G.adj_comm j k]
      by_cases a : G.Adj k i <;> by_cases b : G.Adj k j <;> simp [a,b]
    have inner (i : V) : (∑ j, term i j k) =
      if G.Adj k i then (∑ j ∈ G.neighborFinset k, (x i-x j)^2) else 0 := by
      simp only [rewrite]
      split
      · next _ => simp only [← sum_filter,← G.neighborFinset_eq_filter]
      · next _ => simp only [sum_const_zero]
    simp only [inner,← sum_filter,← G.neighborFinset_eq_filter]
  simp only [left]
  calc
    _ = ∑ i, ∑ k, ∑ j, term i j k := by
      apply sum_congr rfl
      intro i _
      exact sum_comm
    _ = ∑ k, ∑ i, ∑ j, term i j k := sum_comm
    _ = _ := by simp only [right]

theorem square_energy_without_dominating_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (x : V → ℝ)
    (sparse : by classical exact ∀ i j, G.Adj i j →
      (G.neighborFinset i ∪ G.neighborFinset j).card ≤ Fintype.card V-1) :
    edgeEnergy (twoHopOnly G) x ≤ ((Fintype.card V : ℝ)-1)*edgeEnergy G x := by
  classical
  let N : ℝ := Fintype.card V
  let D (i : V) : ℝ := G.degree i
  let d i j := (x i-x j)^2
  let C (i j : V) : ℝ := (G.neighborFinset i ∩ G.neighborFinset j).card
  let adjW i j := if G.Adj i j then C i j*d i j else 0
  let second i j := if (twoHopOnly G).Adj i j then d i j else 0
  have point (i j : V) : second i j+adjW i j ≤ C i j*d i j := by
    by_cases e : G.Adj i j
    · have no : ¬(twoHopOnly G).Adj i j := fun h => h.2.1 e
      simp [e,no,second,adjW]
    · by_cases e₂ : (twoHopOnly G).Adj i j
      · obtain ⟨k,hi,hj⟩ := e₂.2.2
        have nonempty : (G.neighborFinset i ∩ G.neighborFinset j).Nonempty :=
          ⟨k,mem_inter.mpr ⟨(G.mem_neighborFinset i k).mpr hi,(G.mem_neighborFinset j k).mpr hj⟩⟩
        have c1 : 1 ≤ C i j := by dsimp [C]; exact_mod_cast card_pos.mpr nonempty
        simpa [e,e₂,second,adjW,one_mul] using mul_le_mul_of_nonneg_right c1 (sq_nonneg (x i-x j))
      · simp only [e,e₂,second,adjW,ite_false,add_zero]
        exact mul_nonneg (by dsimp [C]; positivity) (sq_nonneg (x i-x j))
  have total_point :
      (∑ i, ∑ j, second i j)+(∑ i, ∑ j, adjW i j) ≤ ∑ i, ∑ j, C i j*d i j := by
    simp only [← sum_add_distrib]
    exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => point i j))
  have distributed : (∑ i, ∑ j, C i j*d i j) ≤
      ∑ i, ∑ j, if G.Adj i j then (D i+D j)*d i j else 0 := by
    have common := common_neighbor_energy G x
    change (∑ i, ∑ j, C i j*d i j) = _ at common
    rw [common]
    have rowBound (i : V) :
        (∑ u ∈ G.neighborFinset i, ∑ v ∈ G.neighborFinset i, d u v) ≤
          2*(D i*∑ j ∈ G.neighborFinset i, d j i) := by
      have h := neighbor_pair_energy G x i
      change (∑ u ∈ G.neighborFinset i, ∑ v ∈ G.neighborFinset i, d u v)/2 =
        D i*(∑ j ∈ G.neighborFinset i, d j i)-(∑ j ∈ G.neighborFinset i, (x i-x j))^2 at h
      linarith only [h,sq_nonneg (∑ j ∈ G.neighborFinset i, (x i-x j))]
    refine (sum_le_sum (fun i _ => rowBound i)).trans (le_of_eq ?_)
    have sym (i j : V) : d j i = d i j := by dsimp [d]; ring
    have swap : (∑ i, ∑ j, if G.Adj i j then D j*d i j else 0) =
        ∑ i, ∑ j, if G.Adj i j then D i*d i j else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [G.adj_comm j i,sym]
    have eq (i j : V) : (if G.Adj i j then (D i+D j)*d i j else 0) =
        (if G.Adj i j then D i*d i j else 0)+(if G.Adj i j then D j*d i j else 0) := by
      by_cases e : G.Adj i j <;> simp [e,add_mul]
    simp only [eq,sum_add_distrib,swap,← mul_sum,sym]
    simp only [← sum_filter,← G.neighborFinset_eq_filter,mul_sum]
    ring_nf
    simp only [← sum_mul]
  have weighted :
      (∑ i, ∑ j, if G.Adj i j then (D i+D j)*d i j else 0) ≤
        (N-1)*(∑ i, ∑ j, if G.Adj i j then d i j else 0)+∑ i, ∑ j, adjW i j := by
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases edge : G.Adj i j
    · have add := card_union_add_card_inter (G.neighborFinset i) (G.neighborFinset j)
      rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at add
      have bound_nat := sparse i j edge
      have ord : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
      have cardReal : ((G.neighborFinset i ∪ G.neighborFinset j).card : ℝ) ≤ N-1 := by
        have cast := (show ((G.neighborFinset i ∪ G.neighborFinset j).card : ℝ) ≤
          ((Fintype.card V-1 : ℕ) : ℝ) by exact_mod_cast bound_nat)
        rw [Nat.cast_sub ord,Nat.cast_one] at cast
        exact cast
      have addReal : ((G.neighborFinset i ∪ G.neighborFinset j).card : ℝ)+C i j = D i+D j := by
        dsimp [C,D]
        exact_mod_cast add
      have bound : D i+D j ≤ N-1+C i j := by linarith only [cardReal,addReal]
      simpa only [edge,ite_true,adjW,add_mul] using mul_le_mul_of_nonneg_right bound (sq_nonneg (x i-x j))
    · simp [edge,adjW]
  change (∑ i, ∑ j, second i j)/2 ≤ (N-1)*((∑ i, ∑ j, if G.Adj i j then d i j else 0)/2)
  linarith only [total_point,distributed,weighted]

end Cone
