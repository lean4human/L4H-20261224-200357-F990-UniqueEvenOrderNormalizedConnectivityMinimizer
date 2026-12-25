import ConeProof.ConeCandidateBound

open scoped BigOperators
open Finset

namespace Cone

private theorem complete_energy_on {V : Type*} (s : Finset V) (f : V → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (f i-f j)^2)/2 =
      (s.card : ℝ)*(∑ i ∈ s, f i^2)-(∑ i ∈ s, f i)^2 := by
  have point (i j : V) : (f i-f j)^2 = f i^2 + f j^2 - (2*f i)*f j := by ring
  simp_rw [point, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    ← sum_mul]
  simp only [← mul_sum]
  ring

theorem energy_complement {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) :
    edgeEnergy G f + edgeEnergy Gᶜ f =
      (Fintype.card V : ℝ)*(∑ i, f i^2)-(∑ i, f i)^2 := by
  classical
  have point (i j : V) :
      (if G.Adj i j then (f i-f j)^2 else 0) +
        (if Gᶜ.Adj i j then (f i-f j)^2 else 0) = (f i-f j)^2 := by
    by_cases same : i=j
    · subst j
      simp
    · by_cases edge : G.Adj i j
      · have no : ¬Gᶜ.Adj i j := fun h => (SimpleGraph.compl_adj _ _ _).mp h |>.2 edge
        simp [edge,no]
      · have yes : Gᶜ.Adj i j := (SimpleGraph.compl_adj _ _ _).mpr ⟨same,edge⟩
        simp [edge,yes]
  have full := complete_energy_on (univ : Finset V) f
  simp only [card_univ] at full
  rw [← full]
  calc
    edgeEnergy G f + edgeEnergy Gᶜ f =
        (∑ i, ∑ j, ((if G.Adj i j then (f i-f j)^2 else 0) +
          (if Gᶜ.Adj i j then (f i-f j)^2 else 0)))/2 := by
      unfold edgeEnergy
      simp only [sum_add_distrib]
      ring
    _ = _ := by simp only [point]

private theorem energy_le_card_component {V : Type*} [Fintype V]
    (G : SimpleGraph V) (f : V → ℝ) (k : ℕ)
    (size : by classical exact ∀ c, (univ.filter fun v : V => G.connectedComponentMk v = c).card ≤ k) :
    edgeEnergy G f ≤ (k : ℝ)*(∑ i, f i^2) := by
  classical
  let component c := univ.filter fun v : V => G.connectedComponentMk v = c
  let row i := ∑ j ∈ component (G.connectedComponentMk i), (f i-f j)^2
  have row_le (i : V) : (∑ j, if G.Adj i j then (f i-f j)^2 else 0) ≤ row i := by
    unfold row component
    rw [sum_filter]
    apply sum_le_sum
    intro j _
    by_cases edge : G.Adj i j
    · simp [edge, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj edge).symm]
    · simp [edge]
      split <;> positivity
  have split_row : (∑ i, row i) =
      ∑ c : G.ConnectedComponent, ∑ i ∈ component c, ∑ j ∈ component c, (f i-f j)^2 := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := G.connectedComponentMk)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro i member
    change i ∈ component c at member
    have value := (mem_filter.mp member).2
    simp [row,value]
  have split_norm : (∑ i, f i^2) = ∑ c : G.ConnectedComponent, ∑ i ∈ component c, f i^2 :=
    (sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := G.connectedComponentMk)
      (fun _ _ => mem_univ _) (fun i => f i^2)).symm
  calc
    edgeEnergy G f ≤ (∑ i, row i)/2 := by
      unfold edgeEnergy
      exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => row_le i)) (by norm_num)
    _ = ∑ c : G.ConnectedComponent, (∑ i ∈ component c, ∑ j ∈ component c, (f i-f j)^2)/2 := by
      rw [split_row, sum_div]
    _ ≤ (k : ℝ)*(∑ i, f i^2) := by
      rw [split_norm, mul_sum]
      apply sum_le_sum
      intro c _
      rw [complete_energy_on]
      have n : ((component c).card : ℝ) ≤ k := by exact_mod_cast size c
      have nonnegative : 0 ≤ ∑ i ∈ component c, f i^2 :=
        sum_nonneg (fun i _ => sq_nonneg (f i))
      exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right n nonnegative)

theorem ordinary_gap_ge_two_of_disconnected_complement {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (disconnected : ¬ Gᶜ.Connected)
    (neighbor : ∀ v, ∃ w, Gᶜ.Adj v w)
    (f : Fin n → ℝ) (mean : (∑ i, f i) = 0) :
    2 * (∑ i, f i^2) ≤ edgeEnergy G f := by
  classical
  have card_bound (c : Gᶜ.ConnectedComponent) :
      (univ.filter fun v : Fin n => Gᶜ.connectedComponentMk v = c).card ≤ n-2 := by
    obtain ⟨a, ha⟩ : ∃ a : Fin n, Gᶜ.connectedComponentMk a ≠ c := by
      by_contra! all
      apply disconnected
      let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine ⟨?_⟩
      intro v w
      exact SimpleGraph.ConnectedComponent.exact ((all v).trans (all w).symm)
    obtain ⟨b, ab⟩ := neighbor a
    have hb : Gᶜ.connectedComponentMk b ≠ c := by
      rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ab]
      exact ha
    let s := univ.filter fun v : Fin n => Gᶜ.connectedComponentMk v = c
    have subset : ({a,b} : Finset (Fin n)) ⊆ univ \ s := by
      intro i mem
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl
      · simp [s,ha]
      · simp [s,hb]
    have atLeast := card_le_card subset
    have sum := card_sdiff_add_card_eq_card (subset_univ s)
    simp only [card_univ,Fintype.card_fin] at sum
    have aby : a ∉ ({b} : Finset (Fin n)) := by simp [ab.ne]
    rw [card_insert_of_notMem aby, card_singleton] at atLeast
    change s.card ≤ n-2
    omega
  have h := energy_le_card_component Gᶜ f (n-2) card_bound
  have identity := energy_complement G f
  rw [Fintype.card_fin,mean,zero_pow (by decide : (2 : ℕ) ≠ 0),sub_zero] at identity
  rw [Nat.cast_sub hn, Nat.cast_ofNat] at h
  linarith only [h,identity]

theorem balanced_cone_strict_below_disconnected_complement {s : ℕ} (hs : 1 ≤ s)
    {G : SimpleGraph (Fin (2*s+2))} (connected : G.Connected)
    (disconnected : ¬ Gᶜ.Connected) (neighbor : ∀ v, ∃ w, Gᶜ.Adj v w) :
    normalizedPair (balancedTwoCliqueCone s) < normalizedPair G := by
  have hn : 2 ≤ 2*s+2 := by omega
  have hnR : (2 : ℝ) ≤ (2*s+2 : ℕ) := by exact_mod_cast hn
  have ordinary := normalized_gap_bound hn G connected 2 (by norm_num) (by linarith)
    (fun f mean => ordinary_gap_ge_two_of_disconnected_complement hn disconnected neighbor f mean)
  have new : 4 / ((2*(s : ℝ)+1)+1) ≤ normalizedGap G := by
    push_cast at ordinary
    convert ordinary using 1
    ring
  have excess := non_cone_excess (N := 2*(s : ℝ)+1) (by
    have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith)
  have gapForm : gapBound (2*(s : ℝ)+1) 2 = 4/(2*(s : ℝ)+1+1) := by
    unfold gapBound
    have den : 2*(s : ℝ)+1-1+2 = 2*(s : ℝ)+1+1 := by ring
    rw [den]
    norm_num
  rw [gapForm] at excess
  have cone := balanced_cone_at_most_threshold hs
  have eq : normalizedPair G = normalizedGap G := by
    unfold normalizedPair
    have gone : normalizedGap Gᶜ = 0 := by
      unfold normalizedGap
      exact ite_eq_right disconnected
    rw [gone,add_zero]
  rw [eq]
  exact cone.trans_lt (excess.trans_le new)

end Cone
