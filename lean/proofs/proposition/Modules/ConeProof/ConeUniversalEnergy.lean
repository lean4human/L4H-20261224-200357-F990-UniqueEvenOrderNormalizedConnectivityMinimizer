import ConeProof.ConeSignRigidity

open scoped BigOperators
open Finset

namespace Cone

abbrev offHub {V : Type*} (hub : V) := { v : V // v ≠ hub }

noncomputable instance {V : Type*} [Fintype V] (hub : V) : Fintype (offHub hub) := by
  classical
  infer_instance

noncomputable def baseGraph {V : Type*} (G : SimpleGraph V) (hub : V) :
    SimpleGraph (offHub hub) := G.induce {v | v ≠ hub}

private theorem sum_hub {V : Type*} [Fintype V] (hub : V) (f : V → ℝ) :
    (∑ v, f v) = f hub + ∑ v : offHub hub, f v.val := by
  classical
  exact Fintype.sum_eq_add_sum_subtype_ne f hub

theorem cone_energy_split {V : Type*} [Fintype V] (G : SimpleGraph V) (hub : V)
    (full : ∀ v, v ≠ hub → G.Adj hub v) (f : V → ℝ) :
    edgeEnergy G f = edgeEnergy (baseGraph G hub) (fun i => f i.val) +
      ∑ v : offHub hub, (f v.val - f hub)^2 := by
  classical
  let term i j := if G.Adj i j then (f i-f j)^2 else 0
  have hub_row (v : offHub hub) : term hub v.val = (f v.val-f hub)^2 := by
    simp only [term,full v.val v.property,ite_true]
    ring
  have hub_col (v : offHub hub) : term v.val hub = (f v.val-f hub)^2 := by
    simp [term,(full v.val v.property).symm]
  have head_eq : (∑ j, term hub j) = ∑ j : offHub hub, (f j.val-f hub)^2 := by
    rw [sum_hub hub]
    have zero : term hub hub = 0 := by simp [term]
    rw [zero,zero_add]
    exact sum_congr rfl (fun j _ => hub_row j)
  have rows (i : offHub hub) :
      (∑ j, term i.val j) = (f i.val-f hub)^2+∑ j : offHub hub, term i.val j.val := by
    rw [sum_hub hub,hub_col]
  change (∑ i, ∑ j, term i j)/2 =
      (∑ i : offHub hub, ∑ j : offHub hub, term i.val j.val)/2 + _
  rw [sum_hub hub,head_eq]
  simp only [rows,sum_add_distrib]
  ring

private theorem degree_as_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    by classical exact (G.degree i : ℝ) = ∑ j, if G.Adj i j then 1 else 0 := by
  classical
  rw [← sum_filter, ← G.neighborFinset_eq_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,G.card_neighborFinset_eq_degree]

theorem cone_degree_norm_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hub : V) (full : ∀ v, v ≠ hub → G.Adj hub v) (f : V → ℝ) :
    degreeNorm G f =
      (Fintype.card (offHub hub) : ℝ)*(f hub)^2 +
      (∑ v : offHub hub, (f v.val)^2) + degreeNorm (baseGraph G hub) (fun i => f i.val) := by
  classical
  have hub_deg : (G.degree hub : ℝ) = Fintype.card (offHub hub) := by
    rw [degree_as_sum,sum_hub hub]
    have h : ∀ v : offHub hub, (if G.Adj hub v.val then (1 : ℝ) else 0) = 1 :=
      fun v => ite_eq_left (full v.val v.property)
    simp only [G.loopless.irrefl hub,ite_false,zero_add,h,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have degree_other (v : offHub hub) :
      (G.degree v.val : ℝ) = 1+(baseGraph G hub).degree v := by
    rw [degree_as_sum,sum_hub hub,ite_eq_left (full v.val v.property).symm,degree_as_sum]
    rfl
  unfold degreeNorm
  rw [sum_hub hub,hub_deg]
  simp only [degree_other,add_mul,one_mul,sum_add_distrib]
  ring

private theorem plus_complement_split {V : Type*} [Fintype V] (G : SimpleGraph V) (y : V → ℝ) :
    edgePlus G y + edgePlus Gᶜ y = edgePlus (⊤ : SimpleGraph V) y := by
  classical
  have term (i j : V) : (if G.Adj i j then (y i+y j)^2 else 0) +
      (if Gᶜ.Adj i j then (y i+y j)^2 else 0) =
      (if (⊤ : SimpleGraph V).Adj i j then (y i+y j)^2 else 0) := by
    by_cases same : i=j
    · subst j
      simp
    · by_cases e : G.Adj i j
      · have no : ¬Gᶜ.Adj i j := fun h => (SimpleGraph.compl_adj _ _ _).mp h |>.2 e
        simp [e,no,same]
      · have yes : Gᶜ.Adj i j := (SimpleGraph.compl_adj _ _ _).mpr ⟨same,e⟩
        simp [e,yes,same]
  calc
    _ = (∑ i, ∑ j, ((if G.Adj i j then (y i+y j)^2 else 0) +
        (if Gᶜ.Adj i j then (y i+y j)^2 else 0)))/2 := by
      unfold edgePlus
      simp only [sum_add_distrib]
      ring
    _ = _ := by
      unfold edgePlus
      congr 1
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have eq := term i j
      by_cases h : (⊤ : SimpleGraph V).Adj i j
      · simpa only [h,ite_true] using eq
      · simpa only [h,ite_false] using eq

/-- A cone vector near the conjectured threshold forces a small sum of
base edge and missing-edge energies. -/
theorem cone_base_energy_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (hub : V)
    (full : ∀ v, v ≠ hub → G.Adj hub v) (size : 3 ≤ Fintype.card (offHub hub))
    (f : V → ℝ) (centered : (∑ v : offHub hub, f v.val) = 0)
    (gap : ((Fintype.card (offHub hub) : ℝ)-2/((Fintype.card (offHub hub) : ℝ)+1))*
      edgeEnergy G f ≤ 2*degreeNorm G f) :
    let H := baseGraph G hub
    let y (v : offHub hub) := f v.val
    edgeEnergy H y + edgePlus Hᶜ y ≤
      (2/((Fintype.card (offHub hub) : ℝ)+1))*(∑ v, y v^2) := by
  classical
  dsimp only
  let N : ℝ := Fintype.card (offHub hub)
  let δ := 2/(N+1)
  let H := baseGraph G hub
  let y (v : offHub hub) := f v.val
  let S := ∑ i, y i^2
  let A := edgeEnergy H y
  let C := edgePlus Hᶜ y
  let h := f hub
  have N3 : 3 ≤ N := by dsimp [N]; exact_mod_cast size
  have δsmall : δ < 1 := by
    dsimp [δ]
    apply (div_lt_iff₀ (by linarith : 0 < N+1)).mpr
    linarith
  have spoke : (∑ i, (y i-h)^2) = S+N*h^2 := by
    have id (i : offHub hub) : (y i-h)^2 = y i^2-(2*h)*y i+h^2 := by ring
    simp only [id,S,N,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,
      card_univ,nsmul_eq_mul,show (∑ i, y i) = 0 from centered,mul_zero,sub_zero]
  have E : edgeEnergy G f = A+S+N*h^2 := by
    rw [cone_energy_split G hub full f]
    change A+(∑ i, (y i-h)^2) = _
    rw [spoke]
    ring
  have moments := parallelogram H y
  have plus := plus_complete y
  rw [show (∑ i, y i) = 0 from centered,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at plus
  have complement := plus_complement_split H y
  have D : 2*degreeNorm G f = N*S+2*N*h^2+A-C := by
    rw [cone_degree_norm_split G hub full f]
    change 2*(N*h^2+S+degreeNorm H y) = _
    change A + edgePlus H y = 2*degreeNorm H y at moments
    change edgePlus (⊤ : SimpleGraph (offHub hub)) y = (N-2)*S at plus
    change edgePlus H y+C = edgePlus (⊤ : SimpleGraph (offHub hub)) y at complement
    linarith only [moments,plus,complement]
  change (N-δ)*edgeEnergy G f ≤ 2*degreeNorm G f at gap
  rw [E,D] at gap
  have Apos : 0 ≤ A := by dsimp [A,edgeEnergy]; positivity
  have first := mul_nonneg (show 0 ≤ N-2-δ by linarith) Apos
  have second := mul_nonneg (mul_nonneg (show 0 ≤ N by linarith)
    (show 0 ≤ N-2-δ by linarith)) (sq_nonneg h)
  change A+C ≤ δ*S
  nlinarith only [gap,first,second]

end Cone
