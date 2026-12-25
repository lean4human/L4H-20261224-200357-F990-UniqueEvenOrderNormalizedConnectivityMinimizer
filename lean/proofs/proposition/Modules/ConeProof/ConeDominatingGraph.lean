import ConeProof.ConeDominatingResidual

open scoped BigOperators
open Finset

namespace Cone

def incidentOnly {V : Type*} (G : SimpleGraph V) (p q : V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ (i=p ∨ i=q ∨ j=p ∨ j=q)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

private theorem incident_two_hop_is_classified {V : Type*} {G : SimpleGraph V} {p q i j : V}
    (edge : G.Adj p q) (h : (twoHopOnly (incidentOnly G p q)).Adj i j) :
    (G.Adj p i ∧ G.Adj p j) ∨ (G.Adj q i ∧ G.Adj q j) := by
  obtain ⟨ne,notIncident,k,hi,hj⟩ := h
  by_cases kp : k=p
  · subst k
    exact .inl ⟨hi.1.symm,hj.1.symm⟩
  by_cases kq : k=q
  · subst k
    exact .inr ⟨hi.1.symm,hj.1.symm⟩
  have ci : i=p ∨ i=q := by have part := hi.2; tauto
  have cj : j=p ∨ j=q := by have part := hj.2; tauto
  rcases ci with rfl|rfl <;> rcases cj with rfl|rfl
  · exact False.elim (ne rfl)
  · exact False.elim (notIncident ⟨edge,.inl rfl⟩)
  · exact False.elim (notIncident ⟨edge.symm,.inr (.inl rfl)⟩)
  · exact False.elim (ne rfl)

theorem incident_energy_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    {p q : V} (edge : G.Adj p q) (x : V → ℝ) :
    by classical exact edgeEnergy (incidentOnly G p q) x =
      (∑ i ∈ G.neighborFinset p, (x p-x i)^2)+(∑ i ∈ G.neighborFinset q, (x q-x i)^2)-(x p-x q)^2 := by
  classical
  let d i j := (x i-x j)^2
  let incidence i j := if G.Adj i j then d i j else 0
  let hit i j := if i=p ∨ i=q then incidence i j else 0
  let duplicate i j := if i=p ∧ j=q ∨ i=q ∧ j=p then d p q else 0
  have symmetric (i j : V) : incidence j i = incidence i j := by
    unfold incidence
    rw [G.adj_comm j i]
    by_cases e : G.Adj i j
    · simp [e,d]; ring
    · simp [e]
  have identity (i j : V) :
      (if (incidentOnly G p q).Adj i j then d i j else 0) =
        hit i j+hit j i-duplicate i j := by
    by_cases ip : i=p
    · subst i
      by_cases jp : j=p
      · subst j
        simp [hit,incidence,duplicate,incidentOnly,edge.ne]
      · by_cases jq : j=q
        · subst j
          simp [hit,incidence,duplicate,incidentOnly,edge,edge.symm,edge.ne,d]
          ring
        · simp [hit,incidence,duplicate,incidentOnly,jp,jq]
    · by_cases iq : i=q
      · subst i
        by_cases jp : j=p
        · subst j
          simp [hit,incidence,duplicate,incidentOnly,edge,edge.symm,edge.ne,d]
        · by_cases jq : j=q
          · subst j
            simp [hit,incidence,duplicate,incidentOnly,edge.ne.symm]
          · simp [hit,incidence,duplicate,incidentOnly,ip,jp,jq]
      · by_cases jp : j=p
        · subst j
          simpa [hit,incidence,duplicate,incidentOnly,ip,iq,edge.ne] using (symmetric i p).symm
        · by_cases jq : j=q
          · subst j
            simpa [hit,incidence,duplicate,incidentOnly,ip,iq,edge.ne.symm] using (symmetric i q).symm
          · simp [hit,duplicate,incidentOnly,ip,iq,jp,jq]
  have straight : (∑ i, ∑ j, hit i j) =
      (∑ j ∈ G.neighborFinset p, d p j)+(∑ j ∈ G.neighborFinset q, d q j) := by
    have separate i j : hit i j = (if i=p then incidence p j else 0)+(if i=q then incidence q j else 0) := by
      by_cases ip : i=p
      · subst i; simp [hit,edge.ne]
      · by_cases iq : i=q
        · subst i; simp [hit,edge.ne.symm]
        · simp [hit,ip,iq]
    have extract (a : V) : (∑ i, ∑ j, if i=a then incidence a j else 0) =
        ∑ j ∈ G.neighborFinset a, d a j := by
      rw [sum_comm]
      simp only [sum_ite_eq',mem_univ,ite_true,incidence,← sum_filter,← G.neighborFinset_eq_filter]
    simp only [separate,sum_add_distrib,extract]
  have doubled : (∑ i, ∑ j, duplicate i j) = 2*d p q := by
    have piece (i j : V) : duplicate i j =
      (if i=p ∧ j=q then d p q else 0)+(if i=q ∧ j=p then d p q else 0) := by
      unfold duplicate
      by_cases a : i=p ∧ j=q
      · have b : ¬(i=q ∧ j=p) := fun z => edge.ne (a.1.symm.trans z.1)
        rw [ite_eq_left (.inl a), ite_eq_left a, ite_eq_right b,add_zero]
      · by_cases b : i=q ∧ j=p
        · rw [ite_eq_left (.inr b),ite_eq_right a,ite_eq_left b,zero_add]
        · have no : ¬((i=p ∧ j=q) ∨ (i=q ∧ j=p)) := fun h => h.elim a b
          rw [ite_eq_right no,ite_eq_right a,ite_eq_right b,add_zero]
    have each (a b : V) : (∑ i, ∑ j, if i=a ∧ j=b then d p q else 0) = d p q := by
      have row (i : V) : (∑ j, if i=a ∧ j=b then d p q else 0) =
          if i=a then d p q else 0 := by
        by_cases eq : i=a <;> simp [eq]
      simp only [row,sum_ite_eq',mem_univ,ite_true]
    simp only [piece,sum_add_distrib,each]
    ring
  have flip : (∑ i, ∑ j, hit j i) = ∑ i, ∑ j, hit i j := sum_comm
  change (∑ i, ∑ j, if (incidentOnly G p q).Adj i j then d i j else 0)/2 = _
  simp only [identity,sum_sub_distrib,sum_add_distrib,flip,straight,doubled]
  dsimp [d]
  ring

theorem incident_two_hop_bound {V : Type*} [Fintype V] (G : SimpleGraph V) {p q : V}
    (edge : G.Adj p q) (x : V → ℝ) :
    by classical exact (
      edgeEnergy (twoHopOnly (incidentOnly G p q)) x +
        (∑ v ∈ G.neighborFinset p ∩ G.neighborFinset q, ((x p-x v)^2+(x q-x v)^2)) ≤
      (∑ i ∈ G.neighborFinset p, ∑ j ∈ G.neighborFinset p, (x i-x j)^2)/2 +
      (∑ i ∈ G.neighborFinset q, ∑ j ∈ G.neighborFinset q, (x i-x j)^2)/2) := by
  classical
  let d i j := (x i-x j)^2
  let Z := G.neighborFinset p ∩ G.neighborFinset q
  let H := twoHopOnly (incidentOnly G p q)
  let hit i j := if (i=p ∨ i=q) ∧ j ∈ Z then d i j else 0
  let twice i j := if H.Adj i j then d i j else 0
  let inP i j := if G.Adj p i ∧ G.Adj p j then d i j else 0
  let inQ i j := if G.Adj q i ∧ G.Adj q j then d i j else 0
  have sym (i j : V) : d j i = d i j := by dsimp [d]; ring
  have zEdges {i : V} (member : i ∈ Z) : G.Adj p i ∧ G.Adj q i := by
    exact ⟨(G.mem_neighborFinset p i).mp (mem_inter.mp member).1,
      (G.mem_neighborFinset q i).mp (mem_inter.mp member).2⟩
  have zNoCenter {i : V} (member : i ∈ Z) : ¬(i=p ∨ i=q) := by
    rcases zEdges member with ⟨left,right⟩
    rintro (rfl|rfl)
    · exact G.loopless.irrefl _ left
    · exact G.loopless.irrefl _ right
  have covered (i j : V) (h : (i=p ∨ i=q) ∧ j ∈ Z) :
      twice i j + hit i j + hit j i ≤ inP i j + inQ i j := by
    have other : ¬ ((j=p ∨ j=q) ∧ i ∈ Z) := fun m => zNoCenter h.2 m.1
    have ⟨left,right⟩ := zEdges h.2
    have off : ¬ H.Adj i j := by
      intro edge'
      change (twoHopOnly (incidentOnly G p q)).Adj i j at edge'
      apply edge'.2.1
      rcases h.1 with rfl|rfl
      · exact ⟨left,.inl rfl⟩
      · exact ⟨right,.inr (.inl rfl)⟩
    unfold twice hit inP inQ
    rw [ite_eq_right off,ite_eq_left h,ite_eq_right other,zero_add,add_zero]
    rcases h.1 with rfl|rfl
    · simp [right,edge.symm]
    · simp [left,edge]
  have all (i j : V) : twice i j + hit i j + hit j i ≤ inP i j + inQ i j := by
    by_cases direct : (i=p ∨ i=q) ∧ j ∈ Z
    · exact covered i j direct
    · by_cases reversed : (j=p ∨ j=q) ∧ i ∈ Z
      · have h := covered j i reversed
        have twice_sym : twice j i = twice i j := by
          unfold twice
          rw [H.adj_comm j i,sym]
        have p_sym : inP j i = inP i j := by
          simp only [inP, sym i j, and_comm]
        have q_sym : inQ j i = inQ i j := by
          simp only [inQ, sym i j, and_comm]
        rw [twice_sym,p_sym,q_sym] at h
        linarith only [h]
      · unfold hit twice inP inQ
        rw [ite_eq_right direct,ite_eq_right reversed,add_zero,add_zero]
        by_cases e : H.Adj i j
        · have common := incident_two_hop_is_classified edge e
          rcases common with yes|yes
          · rw [ite_eq_left e,ite_eq_left yes]
            exact le_add_of_nonneg_right (by split <;> positivity)
          · rw [ite_eq_left e,ite_eq_left yes]
            exact le_add_of_nonneg_left (by split <;> positivity)
        · rw [ite_eq_right e]
          exact add_nonneg (by split <;> positivity) (by split <;> positivity)
  have sumHit : (∑ i, ∑ j, hit i j) = ∑ j ∈ Z, (d p j+d q j) := by
    rw [sum_comm]
    have row (j : V) : (∑ i, hit i j) = if j ∈ Z then d p j+d q j else 0 := by
      by_cases member : j ∈ Z
      · rw [ite_eq_left member]
        have splitCenters (i : V) : hit i j =
            (if i=p then d p j else 0)+(if i=q then d q j else 0) := by
          by_cases ip : i=p
          · subst i
            simp [hit,member,edge.ne]
          · by_cases iq : i=q
            · subst i
              simp [hit,member,edge.ne.symm]
            · simp [hit,ip,iq]
        simp only [splitCenters,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      · rw [ite_eq_right member]
        simp [hit,member]
    simp only [row,← sum_filter,filter_mem_eq_inter,univ_inter]
  have sumNP : (∑ i, ∑ j, inP i j) = ∑ i ∈ G.neighborFinset p, ∑ j ∈ G.neighborFinset p, d i j := by
    have row (i : V) : (∑ j, inP i j) =
        if G.Adj p i then (∑ j ∈ G.neighborFinset p, d i j) else 0 := by
      by_cases e : G.Adj p i
      · simp only [inP,e,true_and,ite_true,← sum_filter,← G.neighborFinset_eq_filter]
      · simp [inP,e]
    simp only [row,← sum_filter,← G.neighborFinset_eq_filter]
  have sumNQ : (∑ i, ∑ j, inQ i j) = ∑ i ∈ G.neighborFinset q, ∑ j ∈ G.neighborFinset q, d i j := by
    have row (i : V) : (∑ j, inQ i j) =
        if G.Adj q i then (∑ j ∈ G.neighborFinset q, d i j) else 0 := by
      by_cases e : G.Adj q i
      · simp only [inQ,e,true_and,ite_true,← sum_filter,← G.neighborFinset_eq_filter]
      · simp [inQ,e]
    simp only [row,← sum_filter,← G.neighborFinset_eq_filter]
  have total : (∑ i, ∑ j, (twice i j + hit i j + hit j i)) ≤ ∑ i, ∑ j, (inP i j + inQ i j) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => all i j))
  have flip : (∑ i, ∑ j, hit j i) = ∑ i, ∑ j, hit i j := sum_comm
  simp only [sum_add_distrib,flip,sumHit,sumNP,sumNQ] at total
  change (∑ i, ∑ j, twice i j)/2 + (∑ v ∈ Z, (d p v+d q v)) ≤
    (∑ i ∈ G.neighborFinset p, ∑ j ∈ G.neighborFinset p, d i j)/2 +
    (∑ i ∈ G.neighborFinset q, ∑ j ∈ G.neighborFinset q, d i j)/2
  rw [sum_add_distrib]
  linarith only [total]

end Cone
