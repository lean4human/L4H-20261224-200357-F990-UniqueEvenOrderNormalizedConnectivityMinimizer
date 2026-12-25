import ConeProof.ConeDominatingBound

open scoped BigOperators
open Finset

namespace Cone

def supportLift {V : Type*} (P : V → Prop) (H : SimpleGraph { v // P v }) : SimpleGraph V where
  Adj i j := ∃ (hi : P i) (hj : P j), H.Adj ⟨i,hi⟩ ⟨j,hj⟩
  symm := ⟨fun _ _ ⟨hi,hj,edge⟩ => ⟨hj,hi,edge.symm⟩⟩
  loopless := ⟨fun v ⟨hi,_,edge⟩ => H.loopless.irrefl ⟨v,hi⟩ edge⟩

private theorem sum_on_subtype {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P]
    (f : V → ℝ) : (∑ v : {v // P v}, f v.val) = ∑ v, if P v then f v else 0 := by
  classical
  rw [← sum_filter]
  exact (sum_subtype _ (fun v => by simp) _).symm

theorem energy_supportLift {V : Type*} [Fintype V] (P : V → Prop) [DecidablePred P]
    (H : SimpleGraph {v // P v}) (x : V → ℝ) :
    edgeEnergy (supportLift P H) x = edgeEnergy H (fun v => x v.val) := by
  classical
  let full i j := if (supportLift P H).Adj i j then (x i-x j)^2 else 0
  let sub (i j : {v // P v}) := if H.Adj i j then (x i.val-x j.val)^2 else 0
  have row (i : V) : (∑ j, full i j) = if hi : P i then ∑ j : {v // P v}, sub ⟨i,hi⟩ j else 0 := by
    by_cases hi : P i
    · rw [dite_eq_left hi]
      let f j := full i j
      have each (j : {v // P v}) : sub ⟨i,hi⟩ j = f j.val := by
        have relation : (supportLift P H).Adj i j.val ↔ H.Adj ⟨i,hi⟩ j := by
          constructor
          · rintro ⟨_,_,edge⟩
            exact edge
          · exact fun e => ⟨hi,j.property,e⟩
        change (if H.Adj ⟨i,hi⟩ j then (x i-x j.val)^2 else 0) =
          (if (supportLift P H).Adj i j.val then (x i-x j.val)^2 else 0)
        by_cases edge : H.Adj ⟨i,hi⟩ j
        · simp [edge, relation.mpr edge]
        · have no : ¬(supportLift P H).Adj i j.val := fun e => edge (relation.mp e)
          simp [edge,no]
      rw [sum_congr rfl (fun j _ => each j),sum_on_subtype P f]
      apply sum_congr rfl
      intro j _
      by_cases hj : P j
      · simp [hj,f]
      · have absent : ¬ (supportLift P H).Adj i j := fun h => by obtain ⟨_,k,_⟩ := h; exact hj k
        simp [hj,full,absent]
    · rw [dite_eq_right hi]
      have absent (j : V) : ¬ (supportLift P H).Adj i j := fun h => by
        obtain ⟨k,_,_⟩ := h
        exact hi k
      simp [full,absent]
  change (∑ i, ∑ j, full i j)/2 = (∑ i, ∑ j, sub i j)/2
  congr 1
  have restriction : (∑ i : {v // P v}, ∑ j, sub i j) = ∑ i : {v // P v}, ∑ j, full i.val j := by
    apply sum_congr rfl
    intro i _
    rw [row, dite_eq_left i.property]
  rw [restriction, sum_on_subtype P (fun i => ∑ j, full i j)]
  apply sum_congr rfl
  intro i _
  by_cases hi : P i
  · rw [ite_eq_left hi,row,dite_eq_left hi]
  · rw [ite_eq_right hi,row,dite_eq_right hi]

theorem lift_twoHopOnly {V : Type*} (P : V → Prop) (H : SimpleGraph {v // P v}) :
    twoHopOnly (supportLift P H) = supportLift P (twoHopOnly H) := by
  ext i j
  constructor
  · rintro ⟨ne,no,w,⟨hi,hw,e⟩,⟨hj,_,f⟩⟩
    refine ⟨hi,hj,?_,?_,⟨w,hw⟩,e,f⟩
    · exact fun eq => ne (congrArg Subtype.val eq)
    · exact fun adj => no ⟨hi,hj,adj⟩
  · rintro ⟨hi,hj,ne,no,w,e,f⟩
    refine ⟨?_,?_,w.val,⟨hi,w.property,e⟩,⟨hj,w.property,f⟩⟩
    · exact fun eq => ne (Subtype.ext eq)
    · exact fun ⟨_,_,edge⟩ => no edge

def awayTwo {V : Type*} (p q : V) (v : V) : Prop := v ≠ p ∧ v ≠ q

noncomputable def remainingGraph {V : Type*} (G : SimpleGraph V) (p q : V) :
    SimpleGraph {v // awayTwo p q v} := G.induce {v | awayTwo p q v}

theorem energy_hub_decompose {V : Type*} [Fintype V] (G : SimpleGraph V) (p q : V) (x : V → ℝ) :
    by classical exact (edgeEnergy G x =
      edgeEnergy (incidentOnly G p q) x + edgeEnergy (remainingGraph G p q) (fun v => x v.val)) := by
  classical
  rw [← energy_supportLift (awayTwo p q) (remainingGraph G p q) x]
  have point (i j : V) :
      (if G.Adj i j then (x i-x j)^2 else 0) =
        (if (incidentOnly G p q).Adj i j then (x i-x j)^2 else 0) +
        (if (supportLift (awayTwo p q) (remainingGraph G p q)).Adj i j then (x i-x j)^2 else 0) := by
    by_cases e : G.Adj i j
    · by_cases center : i=p ∨ i=q ∨ j=p ∨ j=q
      · have yes : (incidentOnly G p q).Adj i j := ⟨e,center⟩
        have no : ¬(supportLift (awayTwo p q) (remainingGraph G p q)).Adj i j := by
          intro h
          obtain ⟨hi,hj,_⟩ := h
          unfold awayTwo at hi hj
          tauto
        simp [e,yes,no]
      · have hi : awayTwo p q i := by unfold awayTwo; tauto
        have hj : awayTwo p q j := by unfold awayTwo; tauto
        have no : ¬(incidentOnly G p q).Adj i j := fun h => center h.2
        have yes : (supportLift (awayTwo p q) (remainingGraph G p q)).Adj i j := ⟨hi,hj,e⟩
        simp [e,yes,no]
    · have no : ¬(incidentOnly G p q).Adj i j := fun h => e h.1
      have other : ¬(supportLift (awayTwo p q) (remainingGraph G p q)).Adj i j := fun ⟨_,_,h⟩ => e h
      simp [e,no,other]
  unfold edgeEnergy
  simp only [point,sum_add_distrib]
  ring

private theorem twoHop_center {V : Type*} {G : SimpleGraph V} {p q j : V}
    (dom : DominatingEdge G p q) (h : (twoHopOnly G).Adj p j) :
    (twoHopOnly (incidentOnly G p q)).Adj p j := by
  have ne := h.1
  have no := h.2.1
  have edge : G.Adj j q := by
    rcases dom.2 j with rfl | rfl | close | close
    · exact False.elim (ne rfl)
    · exact False.elim (no dom.1)
    · exact False.elim (no close.symm)
    · exact close
  exact ⟨ne,fun h => no h.1,q,⟨dom.1,.inl rfl⟩,⟨edge,.inr (.inr (.inr rfl))⟩⟩

private theorem incidentOnly_swap {V : Type*} (G : SimpleGraph V) (p q : V) :
    incidentOnly G p q = incidentOnly G q p := by
  ext a b
  change (G.Adj a b ∧ (a=p ∨ a=q ∨ b=p ∨ b=q)) ↔
    (G.Adj a b ∧ (a=q ∨ a=p ∨ b=q ∨ b=p))
  tauto

theorem twoHop_hub_cover {V : Type*} {G : SimpleGraph V} {p q i j : V}
    (dom : DominatingEdge G p q) (edge : (twoHopOnly G).Adj i j) :
    (twoHopOnly (incidentOnly G p q)).Adj i j ∨
      (supportLift (awayTwo p q) (twoHopOnly (remainingGraph G p q))).Adj i j := by
  by_cases ip : i=p
  · subst i
    exact .inl (twoHop_center dom edge)
  by_cases iq : i=q
  · subst i
    have reversed : DominatingEdge G q p := ⟨dom.1.symm,fun v => by have h := dom.2 v; tauto⟩
    exact .inl ((incidentOnly_swap G q p) ▸ twoHop_center reversed edge)
  by_cases jp : j=p
  · subst j
    exact .inl (twoHop_center dom edge.symm).symm
  by_cases jq : j=q
  · subst j
    have reversed : DominatingEdge G q p := ⟨dom.1.symm,fun v => by have h := dom.2 v; tauto⟩
    exact .inl (((incidentOnly_swap G q p) ▸ twoHop_center reversed edge.symm) :
      (twoHopOnly (incidentOnly G p q)).Adj q i).symm
  obtain ⟨ne,no,k,left,right⟩ := edge
  by_cases kp : k=p
  · subst k
    exact .inl ⟨ne,fun h => no h.1,p,⟨left,.inr (.inr (.inl rfl))⟩,⟨right,.inr (.inr (.inl rfl))⟩⟩
  by_cases kq : k=q
  · subst k
    exact .inl ⟨ne,fun h => no h.1,q,⟨left,.inr (.inr (.inr rfl))⟩,⟨right,.inr (.inr (.inr rfl))⟩⟩
  exact .inr ⟨⟨ip,iq⟩,⟨jp,jq⟩,fun eq => ne (congrArg Subtype.val eq),no,
    ⟨k,kp,kq⟩,left,right⟩

theorem twoHop_energy_decompose {V : Type*} [Fintype V] {G : SimpleGraph V}
    {p q : V} (dom : DominatingEdge G p q) (x : V → ℝ) :
    by classical exact (edgeEnergy (twoHopOnly G) x ≤
      edgeEnergy (twoHopOnly (incidentOnly G p q)) x +
        edgeEnergy (twoHopOnly (remainingGraph G p q)) (fun v => x v.val)) := by
  classical
  rw [← energy_supportLift (awayTwo p q) (twoHopOnly (remainingGraph G p q)) x]
  let A := twoHopOnly (incidentOnly G p q)
  let B := supportLift (awayTwo p q) (twoHopOnly (remainingGraph G p q))
  have point (i j : V) :
      (if (twoHopOnly G).Adj i j then (x i-x j)^2 else 0) ≤
        (if A.Adj i j then (x i-x j)^2 else 0)+(if B.Adj i j then (x i-x j)^2 else 0) := by
    by_cases e : (twoHopOnly G).Adj i j
    · rcases twoHop_hub_cover dom e with h|h
      · have yes : A.Adj i j := h
        rw [ite_eq_left e,ite_eq_left yes]
        exact le_add_of_nonneg_right (by split <;> positivity)
      · have yes : B.Adj i j := h
        rw [ite_eq_left e,ite_eq_left yes]
        exact le_add_of_nonneg_left (by split <;> positivity)
    · rw [ite_eq_right e]
      exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  have total : (∑ i, ∑ j, if (twoHopOnly G).Adj i j then (x i-x j)^2 else 0) ≤
      ∑ i, ∑ j, ((if A.Adj i j then (x i-x j)^2 else 0)+(if B.Adj i j then (x i-x j)^2 else 0)) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => point i j))
  unfold edgeEnergy
  rw [← add_div]
  simp only [sum_add_distrib] at total
  exact div_le_div_of_nonneg_right total (by norm_num)

end Cone
