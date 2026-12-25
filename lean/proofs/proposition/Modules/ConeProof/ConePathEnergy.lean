import ConeProof.ConeDiameter

open scoped BigOperators
open Finset

namespace Cone

noncomputable def differenceOnEdge {V : Type*} (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => (f u - f v)^2, fun _ _ => by ring⟩

@[simp] theorem differenceOnEdge_mk {V : Type*} (f : V → ℝ) (u v : V) :
    differenceOnEdge f s(u, v) = (f u - f v)^2 := rfl

theorem energy_eq_edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) :
    edgeEnergy G f = by classical exact ∑ e ∈ G.edgeFinset, differenceOnEdge f e := by
  classical
  let together : G.Dart ≃ (Σ v : V, G.neighborSet v) :=
    { toFun d := ⟨d.fst, d.snd, d.adj⟩
      invFun s := ⟨(s.1, s.2.val), s.2.property⟩
      left_inv := by intro d; cases d; rfl
      right_inv := by intro s; cases s; rfl }
  have orient :
      (∑ d : G.Dart, differenceOnEdge f d.edge) =
        ∑ i : V, ∑ j : V, if G.Adj i j then (f i - f j)^2 else 0 := by
    calc
      _ = ∑ s : (Σ v : V, G.neighborSet v), (f s.1 - f s.2.val)^2 :=
        Fintype.sum_equiv together _ _ (fun d => by cases d; rfl)
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl
        intro i _
        rw [← sum_filter, ← G.neighborFinset_eq_filter]
        exact (sum_subtype (G.neighborFinset i) (fun j => G.mem_neighborFinset i j)
          (fun j : V => (f i - f j)^2)).symm
  have unorient :
      (∑ d : G.Dart, differenceOnEdge f d.edge) =
        ∑ e ∈ G.edgeFinset, 2 * differenceOnEdge f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := G.edgeFinset)
      (g := SimpleGraph.Dart.edge) (fun d _ => G.mem_edgeFinset.mpr d.edge_mem)]
    apply sum_congr rfl
    intro e member
    calc
      _ = ∑ _ ∈ (univ.filter fun d : G.Dart => d.edge = e), differenceOnEdge f e := by
        apply sum_congr rfl
        intro d hit
        rw [(mem_filter.mp hit).2]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp member)]
        norm_num
  unfold edgeEnergy
  rw [← orient, unorient, ← mul_sum]
  ring

private theorem walk_difference_sum {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    {u v : V} (p : G.Walk u v) :
    (p.darts.map fun d => f d.fst - f d.snd).sum = f u - f v := by
  induction p with
  | nil => simp
  | cons e p ih =>
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
      ring

private theorem walk_square_sum {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    {u v : V} (p : G.Walk u v) :
    ((p.darts.map fun d => f d.fst - f d.snd).map (·^2)).sum =
      (p.edges.map (differenceOnEdge f)).sum := by
  rw [SimpleGraph.Walk.edges_eq_map_darts, List.map_map, List.map_map]
  congr 2

theorem path_energy_inequality {V : Type*} [Fintype V] {G : SimpleGraph V} (f : V → ℝ)
    {u v : V} (p : G.Walk u v) (path : p.IsPath) :
    (f u - f v)^2 ≤ (p.length : ℝ) * edgeEnergy G f := by
  classical
  let differences : List ℝ := p.darts.map fun d => f d.fst - f d.snd
  have sq := Multiset.sq_sum_le_card_mul_sum_sq (differences : Multiset ℝ)
  change differences.sum^2 ≤ (differences.length : ℝ) * (differences.map (·^2)).sum at sq
  have hlen : differences.length = p.length := by simp [differences]
  rw [hlen, walk_difference_sum, walk_square_sum] at sq
  have bound : (p.edges.map (differenceOnEdge f)).sum ≤ edgeEnergy G f := by
    rw [energy_eq_edge_sum]
    rw [← List.sum_toFinset (differenceOnEdge f) path.isTrail.edges_nodup]
    apply sum_le_sum_of_subset_of_nonneg
    · intro e mem
      exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp mem))
    · intro e _ _
      induction e with
      | _ u v => simp [sq_nonneg]
  exact sq.trans (mul_le_mul_of_nonneg_left bound (by positivity))

theorem ordinary_diameter_bound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (connected : G.Connected) {d : ℕ} (distance : ∀ a b, G.dist a b ≤ d)
    (f : V → ℝ) (mean : (∑ i, f i) = 0) :
    4 * (∑ i, f i^2) ≤ (Fintype.card V : ℝ) * d * edgeEnergy G f := by
  classical
  obtain ⟨a, _, lo⟩ := Finset.exists_min_image univ f univ_nonempty
  obtain ⟨b, _, hi⟩ := Finset.exists_max_image univ f univ_nonempty
  obtain ⟨p, path, dist⟩ := connected.exists_path_of_dist a b
  have edge_nonneg : 0 ≤ edgeEnergy G f := by
    unfold edgeEnergy
    positivity
  have length_le : (p.length : ℝ) ≤ d := by
    exact_mod_cast (dist ▸ distance a b : p.length ≤ d)
  have range := path_energy_inequality f p path
  have product : (f b-f a)^2 ≤ (d : ℝ) * edgeEnergy G f := by
    rw [← neg_sub, neg_sq]
    exact range.trans (mul_le_mul_of_nonneg_right length_le edge_nonneg)
  calc
    _ ≤ (Fintype.card V : ℝ) * (f b-f a)^2 :=
      midpoint_range_bound f a b (fun i => lo i (mem_univ _)) (fun i => hi i (mem_univ _)) mean
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left product (by positivity)

theorem complement_has_two_steps {V : Type*} {G : SimpleGraph V}
    {u v : V} (long : 3 < G.dist u v) {a b : V} (distinct : a ≠ b) :
    Gᶜ.Adj a b ∨ ∃ w, Gᶜ.Adj a w ∧ Gᶜ.Adj b w := by
  by_contra! no
  obtain ⟨p, short⟩ := dominating_walks
    (dominating_of_compl_separation distinct no.1 (fun w h => no.2 w h.1 h.2)) u v
  exact (not_le.mpr long) ((G.dist_le p).trans short)

theorem normalized_gap_diameter_bound {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    {G : SimpleGraph (Fin n)} (connected : G.Connected) (distance : ∀ a b, G.dist a b ≤ d) :
    2 * (4 / ((n : ℝ) * d)) / ((n : ℝ) - 2 + 4 / ((n : ℝ) * d)) ≤ normalizedGap G := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have scale : 0 < (n : ℝ) * d := mul_pos (by linarith) hd'
  let μ : ℝ := 4 / ((n : ℝ) * d)
  have positive : 0 < μ := div_pos (by norm_num) scale
  apply normalized_gap_bound hn G connected μ positive.le (by linarith)
  intro f mean
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have bound := ordinary_diameter_bound connected distance f mean
  rw [Fintype.card_fin] at bound
  dsimp [μ]
  rw [div_mul_eq_mul_div, div_le_iff₀ scale]
  simpa [mul_comm (edgeEnergy G f)] using bound

end Cone
