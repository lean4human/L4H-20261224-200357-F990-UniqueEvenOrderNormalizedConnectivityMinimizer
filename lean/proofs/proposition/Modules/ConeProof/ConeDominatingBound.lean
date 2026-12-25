import ConeProof.ConeDominatingGraph

open scoped BigOperators
open Finset

namespace Cone

theorem incident_dominating_energy_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {p q : V} (dom : DominatingEdge G p q) (x : V → ℝ) (order : x q ≤ x p)
    (exclusiveP : ∃ v, v ≠ q ∧ G.Adj p v ∧ ¬G.Adj q v)
    (exclusiveQ : ∃ v, v ≠ p ∧ G.Adj q v ∧ ¬G.Adj p v) :
    edgeEnergy (twoHopOnly (incidentOnly G p q)) x ≤
      ((Fintype.card V : ℝ)-1)*edgeEnergy (incidentOnly G p q) x := by
  classical
  let X := (G.neighborFinset p \ G.neighborFinset q).erase q
  let Y := (G.neighborFinset q \ G.neighborFinset p).erase p
  let Z := G.neighborFinset p ∩ G.neighborFinset q
  have partitionP : G.neighborFinset p = insert q (X ∪ Z) := by
    ext v
    simp only [X,Z,mem_insert,mem_union,mem_erase,mem_sdiff,mem_inter]
    by_cases vq : v=q
    · subst v
      simp [G.mem_neighborFinset,dom.1]
    · simp [vq]
      tauto
  have partitionQ : G.neighborFinset q = insert p (Y ∪ Z) := by
    ext v
    simp only [Y,Z,mem_insert,mem_union,mem_erase,mem_sdiff,mem_inter]
    by_cases vp : v=p
    · subst v
      simp [G.mem_neighborFinset,dom.1.symm]
    · simp [vp]
      tauto
  have qFree : q ∉ X ∪ Z := by
    simp [X,Z,G.mem_neighborFinset]
  have pFree : p ∉ Y ∪ Z := by
    simp [Y,Z,G.mem_neighborFinset]
  have disjointP : Disjoint X Z := by
    apply disjoint_left.mpr
    intro v a b
    exact (mem_sdiff.mp (mem_erase.mp a).2).2 (mem_inter.mp b).2
  have disjointQ : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro v a b
    exact (mem_sdiff.mp (mem_erase.mp a).2).2 (mem_inter.mp b).1
  have sumP (f : V → ℝ) :
      (∑ i ∈ G.neighborFinset p, f i) = f q+(∑ i ∈ X, f i)+∑ i ∈ Z, f i := by
    rw [partitionP,sum_insert qFree,sum_union disjointP,add_assoc]
  have sumQ (f : V → ℝ) :
      (∑ i ∈ G.neighborFinset q, f i) = f p+(∑ i ∈ Y, f i)+∑ i ∈ Z, f i := by
    rw [partitionQ,sum_insert pFree,sum_union disjointQ,add_assoc]
  have cover : G.neighborFinset p ∪ G.neighborFinset q = univ := by
    ext v
    simp only [mem_union,mem_univ,iff_true,G.mem_neighborFinset]
    rcases dom.2 v with rfl|rfl|e|e
    · exact .inr dom.1.symm
    · exact .inl dom.1
    · exact .inl e.symm
    · exact .inr e.symm
  have yesP : X.Nonempty := by
    obtain ⟨v,ne,edge,notOther⟩ := exclusiveP
    exact ⟨v,mem_erase.mpr ⟨ne,mem_sdiff.mpr
      ⟨(G.mem_neighborFinset p v).mpr edge,fun h => notOther ((G.mem_neighborFinset q v).mp h)⟩⟩⟩
  have yesQ : Y.Nonempty := by
    obtain ⟨v,ne,edge,notOther⟩ := exclusiveQ
    exact ⟨v,mem_erase.mpr ⟨ne,mem_sdiff.mpr
      ⟨(G.mem_neighborFinset q v).mpr edge,fun h => notOther ((G.mem_neighborFinset p v).mp h)⟩⟩⟩
  let a : ℝ := X.card
  let b : ℝ := Y.card
  let c : ℝ := Z.card
  let n : ℝ := Fintype.card V
  have dP : (G.degree p : ℝ) = a+c+1 := by
    rw [← G.card_neighborFinset_eq_degree,partitionP,card_insert_of_notMem qFree,card_union_of_disjoint disjointP]
    dsimp [a,c]
    push_cast
    rfl
  have dQ : (G.degree q : ℝ) = b+c+1 := by
    rw [← G.card_neighborFinset_eq_degree,partitionQ,card_insert_of_notMem pFree,card_union_of_disjoint disjointQ]
    dsimp [b,c]
    push_cast
    rfl
  have orderV : n = a+b+c+2 := by
    have eq := card_union_add_card_inter (G.neighborFinset p) (G.neighborFinset q)
    rw [cover,card_univ,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at eq
    have realEq : n+c = (G.degree p : ℝ)+G.degree q := by
      dsimp [n,c,Z]
      exact_mod_cast eq
    linarith only [realEq,dP,dQ]
  let d := x p-x q
  let E := edgeEnergy (incidentOnly G p q) x
  let F := edgeEnergy (twoHopOnly (incidentOnly G p q)) x
  let XP := ∑ v ∈ X, (x p-x v)^2
  let YQ := ∑ v ∈ Y, (x q-x v)^2
  let ZP := ∑ v ∈ Z, (x p-x v)^2
  let ZQ := ∑ v ∈ Z, (x q-x v)^2
  let WP := ∑ v ∈ G.neighborFinset p, (x p-x v)^2
  let WQ := ∑ v ∈ G.neighborFinset q, (x q-x v)^2
  let lp := ∑ v ∈ G.neighborFinset p, (x p-x v)
  let lq := ∑ v ∈ G.neighborFinset q, (x v-x q)
  have WP_eq : WP = d^2+XP+ZP := sumP (fun v => (x p-x v)^2)
  have WQ_eq : WQ = d^2+YQ+ZQ := by
    dsimp [WQ,d]
    rw [sumQ]
    dsimp [YQ,ZQ]
    ring
  have E_eq : E = WP+WQ-d^2 := incident_energy_split G dom.1 x
  have lower := incident_two_hop_bound G dom.1 x
  have split := sum_add_distrib (s := Z) (f := fun v => (x p-x v)^2) (g := fun v => (x q-x v)^2)
  change F + (∑ v ∈ Z, ((x p-x v)^2+(x q-x v)^2)) ≤ _ at lower
  rw [split,neighbor_pair_energy,neighbor_pair_energy] at lower
  have negsum : (∑ i ∈ G.neighborFinset q, (x q-x i)) = -lq := by
    dsimp [lq]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [negsum,neg_sq] at lower
  have square_swap (i j : V) : (x i-x j)^2 = (x j-x i)^2 := by ring
  simp only [fun i => square_swap i p, fun i => square_swap i q] at lower
  have lp_eq : lp = d+(∑ v ∈ X, (x p-x v))+(∑ v ∈ Z, (x p-x v)) :=
    sumP (fun v => x p-x v)
  have lq_eq : lq = d+(∑ v ∈ Y, (x v-x q))+(∑ v ∈ Z, (x v-x q)) :=
    sumQ (fun v => x v-x q)
  have residue := two_center_residual X Y Z x (x q) (x p) order yesP yesQ
  dsimp only at residue
  have res : (c+1)*d^2 ≤ lp^2+lq^2+b*XP+a*YQ+2*(ZP+ZQ) := by
    rw [lp_eq,lq_eq]
    simp only [fun i => square_swap i q,sum_add_distrib,← mul_sum] at residue
    rw [square_swap q p] at residue
    exact residue
  have a1 : 1 ≤ a := by dsimp [a]; exact_mod_cast card_pos.mpr yesP
  have b1 : 1 ≤ b := by dsimp [b]; exact_mod_cast card_pos.mpr yesQ
  have zP : 0 ≤ ZP := by dsimp [ZP]; positivity
  have zQ : 0 ≤ ZQ := by dsimp [ZQ]; positivity
  change F + (ZP+ZQ) ≤ (G.degree p : ℝ)*WP-lp^2 + ((G.degree q : ℝ)*WQ-lq^2) at lower
  rw [dP,dQ] at lower
  change F ≤ (n-1)*E
  have id : (n-1)*E = (a+c+1)*WP+(b+c+1)*WQ+b*XP+a*YQ+b*ZP+a*ZQ-(c+1)*d^2 := by
    rw [orderV,E_eq,WP_eq,WQ_eq]
    ring
  rw [id]
  have zPa := mul_nonneg (sub_nonneg.mpr b1) zP
  have zQa := mul_nonneg (sub_nonneg.mpr a1) zQ
  nlinarith only [lower,res,zPa,zQa]

end Cone
