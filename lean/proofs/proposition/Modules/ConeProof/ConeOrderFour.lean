import ConeProof.ConeSmallDiameter

open scoped BigOperators
open Finset

namespace Cone

private def edgeIndex (i j : Fin 4) : Fin 6 :=
  let a := min i.val j.val
  let b := max i.val j.val
  if a = 0 then
    if b = 1 then 0 else if b = 2 then 1 else 2
  else if a = 1 then
    if b = 2 then 3 else 4
  else 5

private def fourGraph (pattern : Fin 6 → Bool) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ pattern (edgeIndex i j) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [edgeIndex,min_comm,max_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (pattern : Fin 6 → Bool) : DecidableRel (fourGraph pattern).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private def shortWalks (G : SimpleGraph (Fin 4)) : Prop :=
  ∀ u v, u = v ∨ G.Adj u v ∨ (∃ a, G.Adj u a ∧ G.Adj a v) ∨
    ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v

private instance (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Decidable (shortWalks G) :=
  inferInstanceAs (Decidable (∀ u v : Fin 4, u = v ∨ G.Adj u v ∨
    (∃ a, G.Adj u a ∧ G.Adj a v) ∨ ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v))

private def isFourPath (G : SimpleGraph (Fin 4)) : Prop :=
  ∃ ordering : Fin 4 → Fin 4, Function.Injective ordering ∧
    ∀ i j, G.Adj (ordering i) (ordering j) ↔ i.val+1=j.val ∨ j.val+1=i.val

private instance (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Decidable (isFourPath G) :=
  inferInstanceAs (Decidable (∃ ordering : Fin 4 → Fin 4, Function.Injective ordering ∧
    ∀ i j, G.Adj (ordering i) (ordering j) ↔ i.val+1=j.val ∨ j.val+1=i.val))

private theorem classify_four_patterns :
    ∀ pattern : Fin 6 → Bool, shortWalks (fourGraph pattern) → shortWalks (fourGraph pattern)ᶜ →
      isFourPath (fourGraph pattern) := by
  decide +kernel

private def pairAt : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

private theorem pairAt_edgeIndex :
    ∀ i j : Fin 4, i ≠ j → pairAt (edgeIndex i j) = (i,j) ∨ pairAt (edgeIndex i j) = (j,i) := by
  decide +kernel

private theorem four_pattern_rep (G : SimpleGraph (Fin 4)) :
    ∃ pattern, fourGraph pattern = G := by
  classical
  let pattern := fun k => decide (G.Adj (pairAt k).1 (pairAt k).2)
  refine ⟨pattern, ?_⟩
  ext i j
  by_cases same : i = j
  · subst j
    simp
  · change (i ≠ j ∧ decide (G.Adj (pairAt (edgeIndex i j)).1 (pairAt (edgeIndex i j)).2) = true) ↔ G.Adj i j
    rcases pairAt_edgeIndex i j same with eq|eq
    · simp [same,eq]
    · simp [same,eq,G.adj_comm j i]

private theorem connected_shortWalks {G : SimpleGraph (Fin 4)} (connected : G.Connected) :
    shortWalks G := by
  intro u v
  obtain ⟨path, isPath, _⟩ := connected.exists_path_of_dist u v
  have length : path.length < 4 := by simpa using isPath.length_lt
  cases path with
  | nil => exact .inl rfl
  | cons edge tail =>
    cases tail with
    | nil => exact .inr (.inl edge)
    | cons e tail =>
      cases tail with
      | nil => exact .inr (.inr (.inl ⟨_,edge,e⟩))
      | cons f tail =>
        cases tail with
        | nil => exact .inr (.inr (.inr ⟨_,_,edge,e,f⟩))
        | cons g tail =>
          simp only [SimpleGraph.Walk.length_cons] at length
          omega

private theorem fourPath_of_both_connected {G : SimpleGraph (Fin 4)}
    (h : G.Connected) (c : Gᶜ.Connected) : isFourPath G := by
  obtain ⟨pattern,rfl⟩ := four_pattern_rep G
  exact classify_four_patterns pattern (connected_shortWalks h) (connected_shortWalks c)

private theorem fourPath_energy {G : SimpleGraph (Fin 4)} (path : isFourPath G)
    (f : Fin 4 → ℝ) (mean : (∑ i, f i) = 0) :
    (7/12 : ℝ)*(∑ i, f i^2) ≤ edgeEnergy G f := by
  classical
  obtain ⟨order, inj, edge⟩ := path
  let reordered : Fin 4 ≃ Fin 4 := Equiv.ofBijective order
    ⟨inj, Finite.surjective_of_injective inj⟩
  let y i := f (order i)
  have sum_y : (∑ i, y i) = 0 := by
    rw [← mean]
    exact Fintype.sum_equiv reordered y f (fun _ => rfl)
  have norm_y : (∑ i, y i^2) = ∑ i, f i^2 :=
    Fintype.sum_equiv reordered _ _ (fun _ => rfl)
  have energy_y : edgeEnergy G f =
      (∑ i : Fin 4, ∑ j : Fin 4, if i.val+1=j.val ∨ j.val+1=i.val then (y i-y j)^2 else 0)/2 := by
    unfold edgeEnergy
    congr 1
    apply (Fintype.sum_equiv reordered _ _ ?_).symm
    intro i
    apply Fintype.sum_equiv reordered _ _ ?_
    intro j
    change (if i.val+1=j.val ∨ j.val+1=i.val then (y i-y j)^2 else 0) =
      (if G.Adj (order i) (order j) then (y i-y j)^2 else 0)
    by_cases h : i.val+1=j.val ∨ j.val+1=i.val
    · simp [h,(edge i j).mpr h]
    · have no : ¬ G.Adj (order i) (order j) := fun e => h ((edge i j).mp e)
      simp [h,no]
  rw [← norm_y,energy_y]
  simp [Fin.sum_univ_succ] at sum_y ⊢
  nlinarith only [sq_nonneg (y 1-y 2-(7/10 : ℝ)*(y 0-y 1+y 2-y 3)),
    sq_nonneg (y 0-y 1-y 2+y 3), sq_nonneg (y 0-y 1+y 2-y 3),
    congrArg (fun z => z^2) sum_y]

theorem balanced_cone_strict_below_both_connected_order_four
    {G : SimpleGraph (Fin 4)} (h : G.Connected) (c : Gᶜ.Connected) :
    normalizedPair (balancedTwoCliqueCone 1) < normalizedPair G := by
  have hc : (Gᶜ)ᶜ.Connected := by simpa using h
  have b₁ := normalized_gap_bound (n := 4) (by decide) G h (7/12)
    (by norm_num) (by norm_num) (fourPath_energy (fourPath_of_both_connected h c))
  have b₂ := normalized_gap_bound (n := 4) (by decide) Gᶜ c (7/12)
    (by norm_num) (by norm_num) (fourPath_energy (fourPath_of_both_connected c hc))
  norm_num at b₁ b₂
  apply (balanced_cone_at_most_threshold (s := 1) (by decide)).trans_lt
  unfold normalizedPair
  norm_num [threshold]
  linarith

end Cone
