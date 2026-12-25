import ConeProof.ConeSquareDecompose
import ConeProof.ConeSquareImplication

open scoped BigOperators
open Finset

namespace Cone

private theorem two_hop_bound_at_universal_vertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hub : V) (full : ∀ v, v ≠ hub → G.Adj hub v) (x : V → ℝ) :
    edgeEnergy (twoHopOnly G) x ≤ ((Fintype.card V : ℝ) - 1) * edgeEnergy G x := by
  classical
  let A := twoHopOnly G
  let y (v : offHub hub) := x v.val - x hub
  have off_hub {i j : V} (edge : A.Adj i j) : i ≠ hub ∧ j ≠ hub := by
    constructor
    · rintro rfl
      exact edge.2.1 (full j edge.1.symm)
    · rintro rfl
      exact edge.2.1 (full i edge.1).symm
  have included : A ≤ supportLift (fun v => v ≠ hub) (⊤ : SimpleGraph (offHub hub)) := by
    intro i j edge
    obtain ⟨hi,hj⟩ := off_hub edge
    exact ⟨hi,hj, fun same => edge.1 (congrArg Subtype.val same)⟩
  have point (i j : V) :
      (if A.Adj i j then (x i - x j)^2 else 0) ≤
      (if (supportLift (fun v => v ≠ hub) (⊤ : SimpleGraph (offHub hub))).Adj i j
        then (x i - x j)^2 else 0) := by
    by_cases edge : A.Adj i j
    · simp [edge, included edge]
    · rw [ite_eq_right edge]
      split <;> positivity
  have bound : edgeEnergy A x ≤ edgeEnergy (⊤ : SimpleGraph (offHub hub)) (fun v => x v.val) := by
    rw [← energy_supportLift (fun v => v ≠ hub)]
    unfold edgeEnergy
    exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => sum_le_sum (fun j _ => point i j))) (by norm_num)
  have pairs : edgeEnergy (⊤ : SimpleGraph (offHub hub)) (fun v => x v.val) =
      (∑ i : offHub hub, ∑ j : offHub hub, (y i - y j)^2) / 2 := by
    unfold edgeEnergy
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases same : i = j
    · subst j
      simp
    · have adjacent : (⊤ : SimpleGraph (offHub hub)).Adj i j := same
      rw [ite_eq_left adjacent]
      dsimp [y]
      ring
  have smaller : ((Fintype.card (offHub hub) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have h : Fintype.card (offHub hub) < Fintype.card V := Fintype.card_subtype_lt (x := hub) (by simp)
    have cast : ((Fintype.card (offHub hub) : ℕ) : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast h
    linarith only [cast]
  have terms : 0 ≤ ∑ v : offHub hub, y v ^ 2 := sum_nonneg (fun v _ => sq_nonneg (y v))
  have graph : (∑ v : offHub hub, y v ^ 2) ≤ edgeEnergy G x := by
    rw [cone_energy_split G hub full]
    apply le_add_of_nonneg_left
    unfold edgeEnergy
    positivity
  calc
    edgeEnergy A x ≤ edgeEnergy (⊤ : SimpleGraph (offHub hub)) (fun v => x v.val) := bound
    _ ≤ (Fintype.card (offHub hub) : ℝ) * (∑ v, y v ^ 2) := by
      rw [pairs, finite_pair_energy univ]
      simp only [card_univ]
      exact sub_le_self _ (sq_nonneg _)
    _ ≤ ((Fintype.card V : ℝ) - 1) * edgeEnergy G x :=
      (mul_le_mul_of_nonneg_right smaller terms).trans
        (mul_le_mul_of_nonneg_left graph (le_trans (by positivity) smaller))

private theorem universal_if_no_exclusive {V : Type*} {G : SimpleGraph V} {p q : V}
    (dom : DominatingEdge G p q) (no : ¬ ∃ v, v ≠ q ∧ G.Adj p v ∧ ¬ G.Adj q v) :
    ∀ v, v ≠ q → G.Adj q v := by
  intro v ne
  by_contra absent
  apply no
  refine ⟨v, ne, ?_, absent⟩
  rcases dom.2 v with rfl | rfl | atP | atQ
  · exact False.elim (absent dom.1.symm)
  · exact False.elim (ne rfl)
  · exact atP.symm
  · exact False.elim (absent atQ.symm)

private theorem reverse_dominating {V : Type*} {G : SimpleGraph V} {p q : V}
    (dom : DominatingEdge G p q) : DominatingEdge G q p :=
  ⟨dom.1.symm, fun v => by have h := dom.2 v; tauto⟩

universe u

private theorem two_hop_bound_by_order (n : ℕ) :
    ∀ (V : Type u) [Fintype V], Fintype.card V = n → (G : SimpleGraph V) → (x : V → ℝ) →
      edgeEnergy (twoHopOnly G) x ≤ ((Fintype.card V : ℝ) - 1) * edgeEnergy G x := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst count G x
    by_cases has_dom : ∃ p q, DominatingEdge G p q
    · obtain ⟨p, q, dom⟩ := has_dom
      by_cases pa : ∃ v, v ≠ q ∧ G.Adj p v ∧ ¬ G.Adj q v
      · by_cases qa : ∃ v, v ≠ p ∧ G.Adj q v ∧ ¬ G.Adj p v
        · have edge_case (i j : V) (edge : DominatingEdge G i j)
              (a : ∃ v, v ≠ j ∧ G.Adj i v ∧ ¬ G.Adj j v)
              (b : ∃ v, v ≠ i ∧ G.Adj j v ∧ ¬ G.Adj i v) (ordered : x j ≤ x i) :
              edgeEnergy (twoHopOnly G) x ≤ ((Fintype.card V : ℝ) - 1) * edgeEnergy G x := by
            let W := {v : V // awayTwo i j v}
            have lt : Fintype.card W < Fintype.card V :=
              Fintype.card_subtype_lt (x := i) (by simp [awayTwo])
            let H := remainingGraph G i j
            let y (v : W) := x v.val
            have tail := ih (Fintype.card W) (lt.trans_eq count) W rfl H y
            have incident := incident_dominating_energy_bound G edge x ordered a b
            have base : 0 ≤ edgeEnergy H y := by unfold edgeEnergy; positivity
            have real_lt : (Fintype.card W : ℝ) ≤ Fintype.card V := by exact_mod_cast lt.le
            have scale := mul_le_mul_of_nonneg_right (sub_le_sub_right real_lt 1) base
            have energy := energy_hub_decompose G i j x
            have cover := twoHop_energy_decompose edge x
            change edgeEnergy G x = edgeEnergy (incidentOnly G i j) x + edgeEnergy H y at energy
            change edgeEnergy (twoHopOnly G) x ≤ edgeEnergy (twoHopOnly (incidentOnly G i j)) x +
              edgeEnergy (twoHopOnly H) y at cover
            rw [energy, mul_add]
            linarith only [tail, incident, cover, scale]
          rcases le_total (x q) (x p) with ordered | ordered
          · exact edge_case p q dom pa qa ordered
          · exact edge_case q p (reverse_dominating dom) qa pa ordered
        · exact two_hop_bound_at_universal_vertex G p (universal_if_no_exclusive (reverse_dominating dom) qa) x
      · exact two_hop_bound_at_universal_vertex G q (universal_if_no_exclusive dom pa) x
    · apply square_energy_without_dominating_edges G x
      intro p q edge
      have proper : G.neighborFinset p ∪ G.neighborFinset q ⊂ univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
        intro all
        apply has_dom
        refine ⟨p,q,edge, fun v => ?_⟩
        have member : v ∈ G.neighborFinset p ∪ G.neighborFinset q := by rw [all]; exact mem_univ v
        rcases mem_union.mp member with left | right
        · exact .inr (.inr (.inl ((G.mem_neighborFinset p v).mp left).symm))
        · exact .inr (.inr (.inr ((G.mem_neighborFinset q v).mp right).symm))
      have lt := card_lt_card proper
      rw [card_univ] at lt
      omega

theorem square_energy_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℝ) :
    edgeEnergy (graphSquare G) x ≤ (Fintype.card V : ℝ) * edgeEnergy G x := by
  rw [square_energy_split]
  have bound := two_hop_bound_by_order (Fintype.card V) V rfl G x
  linarith only [bound]

theorem ordinary_laplacian_sum {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) : 1 ≤ ordinaryGap G + ordinaryGap Gᶜ :=
  ordinary_sum_of_square_energy_bound G square_energy_bound

end Cone
