import ConeProof.ConeUniversalRigidity
import ConeProof.ConeOrderFour

open scoped BigOperators
open Finset

namespace Cone

private noncomputable def rayleighValues {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℝ := by
  classical
  exact { z | ∃ f : Fin n → ℝ, (∑ i, (G.degree i : ℝ)*f i) = 0 ∧
    0 < degreeNorm G f ∧ z = edgeEnergy G f / degreeNorm G f }

private theorem rayleigh_subset_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    rayleighValues G ⊆ rayleighValues H := by
  classical
  rintro z ⟨f,zero,norm,rfl⟩
  let g := f ∘ e.symm
  have transfer (i : Fin n) : g (e i) = f i := by simp [g]
  have degree (i : Fin n) : H.degree (e i) = G.degree i := by
    let toNeighbors : G.neighborSet i ≃ H.neighborSet (e i) :=
      { toFun v := ⟨e v.val, e.map_rel_iff.mpr v.property⟩
        invFun v := ⟨e.symm v.val, by
          apply e.map_rel_iff.mp
          have h : H.Adj (e i) v.val := v.property
          simpa only [e.apply_symm_apply] using h⟩
        left_inv := fun v => Subtype.ext (e.symm_apply_apply v.val)
        right_inv := fun v => Subtype.ext (e.apply_symm_apply v.val) }
    simpa only [SimpleGraph.card_neighborSet_eq_degree] using (Fintype.card_congr toNeighbors).symm
  have mean : (∑ i, (G.degree i : ℝ)*f i) = ∑ i, (H.degree i : ℝ)*g i :=
    Fintype.sum_equiv e.toEquiv _ _ (fun i => by
      change _ = (H.degree (e i) : ℝ)*g (e i)
      rw [degree,transfer])
  have weighted : degreeNorm G f = degreeNorm H g := by
    unfold degreeNorm
    apply Fintype.sum_equiv e.toEquiv
    intro i
    change _ = (H.degree (e i) : ℝ)*(g (e i))^2
    rw [degree,transfer]
  have energy : edgeEnergy G f = edgeEnergy H g := by
    unfold edgeEnergy
    congr 1
    apply Fintype.sum_equiv e.toEquiv
    intro i
    apply Fintype.sum_equiv e.toEquiv
    intro j
    change (if G.Adj i j then (f i-f j)^2 else 0) =
      (if H.Adj (e i) (e j) then (g (e i)-g (e j))^2 else 0)
    by_cases edge : G.Adj i j
    · simp [edge,e.map_rel_iff.mpr edge,transfer]
    · have hEdge : ¬H.Adj (e i) (e j) := fun h => edge (e.map_rel_iff.mp h)
      simp [edge,hEdge]
  exact ⟨g,mean ▸ zero,weighted ▸ norm,by rw [weighted,energy]⟩

theorem normalizedGap_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    normalizedGap G = normalizedGap H := by
  classical
  have equal := Set.Subset.antisymm (rayleigh_subset_of_iso e) (rayleigh_subset_of_iso e.symm)
  by_cases connected : G.Connected
  · have connected' := e.connected_iff.mp connected
    unfold normalizedGap
    rw [ite_eq_left connected,ite_eq_left connected']
    change sInf (rayleighValues G) = sInf (rayleighValues H)
    rw [equal]
  · have disconnected' : ¬H.Connected := fun h => connected (e.connected_iff.mpr h)
    unfold normalizedGap
    rw [ite_eq_right connected,ite_eq_right disconnected']

theorem normalizedPair_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    normalizedPair G = normalizedPair H := by
  let c : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        change Hᶜ.Adj (e a) (e b) ↔ Gᶜ.Adj a b
        rw [SimpleGraph.compl_adj,SimpleGraph.compl_adj,e.map_rel_iff]
        exact and_congr (not_congr e.injective.eq_iff) Iff.rfl }
  unfold normalizedPair
  rw [normalizedGap_iso e, normalizedGap_iso c]

theorem full_target_of_ordinary_laplacian_sum
    (ordinary_sum : ∀ (n : ℕ) (_ : 6 ≤ n) (G : SimpleGraph (Fin n)),
      G.Connected → Gᶜ.Connected → 1 ≤ ordinaryGap G + ordinaryGap Gᶜ) :
    ∀ s : ℕ, 1 ≤ s → (balancedTwoCliqueCone s).Connected ∧
      ∀ G : SimpleGraph (Fin (2 * s + 2)), G.Connected →
        normalizedPair (balancedTwoCliqueCone s) ≤ normalizedPair G ∧
        (normalizedPair G = normalizedPair (balancedTwoCliqueCone s) ↔
          Nonempty (G ≃g balancedTwoCliqueCone s)) := by
  intro s hs
  let B := balancedTwoCliqueCone s
  refine ⟨candidate_connected s,?_⟩
  intro G connected
  have only (low : normalizedPair G ≤ normalizedPair B) : Nonempty (G ≃g B) := by
    by_cases complement : Gᶜ.Connected
    · have hs2 : 2 ≤ s := by
        by_contra! h
        have one : s=1 := by omega
        subst s
        exact (not_lt_of_ge low) (balanced_cone_strict_below_both_connected_order_four connected complement)
      by_cases largeG : ∃ a b, 3 < G.dist a b
      · obtain ⟨a,b,d⟩ := largeG
        exact False.elim ((not_lt_of_ge low) (balanced_cone_strict_below_large_diameter hs connected complement d))
      · by_cases largeC : ∃ a b, 3 < Gᶜ.dist a b
        · obtain ⟨a,b,d⟩ := largeC
          have cc : Gᶜᶜ.Connected := by simpa using connected
          have strict := balanced_cone_strict_below_large_diameter hs complement cc d
          have flip : normalizedPair Gᶜ = normalizedPair G := by unfold normalizedPair; rw [compl_compl,add_comm]
          rw [flip] at strict
          exact False.elim ((not_lt_of_ge low) strict)
        · have dG (a b : Fin (2*s+2)) : G.dist a b ≤ 3 :=
            le_of_not_gt (fun h => largeG ⟨a,b,h⟩)
          have dC (a b : Fin (2*s+2)) : Gᶜ.dist a b ≤ 3 :=
            le_of_not_gt (fun h => largeC ⟨a,b,h⟩)
          have strict := balanced_cone_strict_below_short_diameters hs2 connected complement dG dC
            (ordinary_sum (2*s+2) (by omega) G connected complement)
          exact False.elim ((not_lt_of_ge low) strict)
    · by_cases isolated : ∃ h, Gᶜ.IsIsolated h
      · obtain ⟨h,empty⟩ := isolated
        have full : ∀ i, i ≠ h → G.Adj h i := by
          intro i notHub
          by_contra no
          exact empty i ((SimpleGraph.compl_adj G h i).mpr ⟨notHub.symm,no⟩)
        have vanishes : normalizedGap Gᶜ = 0 := by
          unfold normalizedGap
          exact ite_eq_right complement
        have pairG : normalizedPair G = normalizedGap G := by
          unfold normalizedPair
          rw [vanishes,add_zero]
        rw [pairG] at low
        exact universal_rigidity_below_threshold hs G connected h full
          (low.trans (balanced_cone_at_most_threshold hs))
      · have neighborhood (v : Fin (2*s+2)) : ∃ w, Gᶜ.Adj v w := by
          by_contra! no
          exact isolated ⟨v,no⟩
        exact False.elim ((not_lt_of_ge low)
          (balanced_cone_strict_below_disconnected_complement hs connected complement neighborhood))
  have le : normalizedPair B ≤ normalizedPair G := by
    by_contra! strict
    obtain ⟨e⟩ := only strict.le
    exact (ne_of_lt strict) (normalizedPair_iso e)
  exact ⟨le,fun eq => only eq.le,fun ⟨e⟩ => normalizedPair_iso e⟩

end Cone
