import ConeProof.ConeSquareNoDominating

open scoped BigOperators
open Finset

namespace Cone

def graphSquare {V : Type*} (G : SimpleGraph V) : SimpleGraph V :=
  G ⊔ twoHopOnly G

noncomputable def farVertices {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ w, (graphSquare G)ᶜ.Adj v w

private theorem square_adj {V : Type*} {G : SimpleGraph V} {i j : V} :
    (graphSquare G).Adj i j ↔ G.Adj i j ∨ (i ≠ j ∧ ∃ k, G.Adj i k ∧ G.Adj j k) := by
  classical
  change (G.Adj i j ∨ (i ≠ j ∧ ¬ G.Adj i j ∧ ∃ k, G.Adj i k ∧ G.Adj j k)) ↔ _
  by_cases e : G.Adj i j <;> simp [e]

theorem square_energy_split {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    edgeEnergy (graphSquare G) x = edgeEnergy G x + edgeEnergy (twoHopOnly G) x := by
  classical
  have point (i j : V) :
      (if (graphSquare G).Adj i j then (x i-x j)^2 else 0) =
      (if G.Adj i j then (x i-x j)^2 else 0) +
      (if (twoHopOnly G).Adj i j then (x i-x j)^2 else 0) := by
    by_cases e : G.Adj i j
    · have no : ¬ (twoHopOnly G).Adj i j := fun h => h.2.1 e
      simp [graphSquare,e,no]
    · simp [graphSquare,e]
  unfold edgeEnergy
  simp only [point,sum_add_distrib]
  ring

theorem far_vertices_disjoint {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Disjoint (farVertices G) (farVertices Gᶜ) := by
  classical
  apply disjoint_left.mpr
  intro i inG inC
  obtain ⟨j,farG⟩ := (mem_filter.mp inG).2
  obtain ⟨k,farC⟩ := (mem_filter.mp inC).2
  have ⟨neC,notSquare⟩ := (SimpleGraph.compl_adj _ _ _).mp farC
  have noEdge : ¬ Gᶜ.Adj i k := fun e => notSquare (square_adj.mpr (.inl e))
  have noCommon (w : V) : ¬ (Gᶜ.Adj i w ∧ Gᶜ.Adj k w) := fun h =>
    notSquare (square_adj.mpr (.inr ⟨neC,w,h⟩))
  have dom := dominating_of_compl_separation neC noEdge noCommon
  have ⟨neG,notG⟩ := (SimpleGraph.compl_adj _ _ _).mp farG
  apply notG
  apply square_adj.mpr
  rcases dom.2 j with rfl | rfl | near | near
  · exact False.elim (neG rfl)
  · exact Or.inl dom.1
  · exact Or.inl near.symm
  · exact Or.inr ⟨neG,k,dom.1,near⟩

private theorem energy_bound_by_support {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Finset V) (inside : ∀ i j, G.Adj i j → i ∈ s ∧ j ∈ s) (x : V → ℝ) :
    edgeEnergy G x ≤ (s.card : ℝ)*(∑ i, x i^2) := by
  classical
  let term i j := if G.Adj i j then (x i-x j)^2 else 0
  have point (i j : V) : term i j ≤ if i ∈ s then (if j ∈ s then (x i-x j)^2 else 0) else 0 := by
    by_cases e : G.Adj i j
    · obtain ⟨hi,hj⟩ := inside i j e
      simp [term,e,hi,hj]
    · simp only [term,e,ite_false]
      split
      · split <;> positivity
      · exact le_rfl
  have sumPoint : (∑ i, ∑ j, term i j) ≤ ∑ i, ∑ j,
      if i ∈ s then (if j ∈ s then (x i-x j)^2 else 0) else 0 :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => point i j))
  have row (i : V) : (∑ j, if i ∈ s then (if j ∈ s then (x i-x j)^2 else 0) else 0) =
      if i ∈ s then (∑ j ∈ s, (x i-x j)^2) else 0 := by
    by_cases h : i ∈ s
    · simp only [h,ite_true,← sum_filter,filter_mem_eq_inter,univ_inter]
    · simp only [h,ite_false,sum_const_zero]
  simp only [row,← sum_filter,filter_mem_eq_inter,univ_inter] at sumPoint
  calc
    edgeEnergy G x ≤ (∑ i ∈ s, ∑ j ∈ s, (x i-x j)^2)/2 :=
      div_le_div_of_nonneg_right sumPoint (by norm_num)
    _ ≤ _ := by
      rw [finite_pair_energy]
      exact (sub_le_self _ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg (x i)))
          (by positivity))

theorem square_energy_lower {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V → ℝ) (mean : (∑ i, x i) = 0) :
    ((Fintype.card V : ℝ)-(farVertices G).card)*(∑ i, x i^2) ≤ edgeEnergy (graphSquare G) x := by
  classical
  have bound := energy_bound_by_support ((graphSquare G)ᶜ) (farVertices G)
    (fun i j edge => ⟨mem_filter.mpr ⟨mem_univ _,j,edge⟩,
      mem_filter.mpr ⟨mem_univ _,i,edge.symm⟩⟩) x
  have eq := energy_complement (graphSquare G) x
  rw [mean,zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero] at eq
  linarith only [bound,eq]

theorem ordinary_sum_of_square_energy_bound {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V)
    (bound : ∀ (H : SimpleGraph V) (x : V → ℝ),
      edgeEnergy (graphSquare H) x ≤ (Fintype.card V : ℝ)*edgeEnergy H x) :
    1 ≤ ordinaryGap G+ordinaryGap Gᶜ := by
  classical
  obtain ⟨x,mx,ux,eg,_⟩ := ordinaryGap_attained G
  obtain ⟨y,my,uy,ec,_⟩ := ordinaryGap_attained Gᶜ
  have g := (square_energy_lower G x mx).trans (bound G x)
  have c := (square_energy_lower Gᶜ y my).trans (bound Gᶜ y)
  rw [ux,mul_one,← eg] at g
  rw [uy,mul_one,← ec] at c
  have cardBound := card_le_card (subset_univ (farVertices G ∪ farVertices Gᶜ))
  rw [card_union_of_disjoint (far_vertices_disjoint G),card_univ] at cardBound
  have cardCast : ((farVertices G).card : ℝ)+(farVertices Gᶜ).card ≤ Fintype.card V := by
    exact_mod_cast cardBound
  have size : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  apply le_of_mul_le_mul_left _ size
  nlinarith only [g,c,cardCast]

end Cone
