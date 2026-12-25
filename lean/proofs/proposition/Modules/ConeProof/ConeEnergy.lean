import ConeProof.ConeFinite

namespace Cone

noncomputable def edgeEnergy {α : Type*} [Fintype α] (G : SimpleGraph α) (y : α → ℝ) : ℝ := by
  classical
  exact (∑ i, ∑ j, if G.Adj i j then (y i-y j)^2 else 0)/2

noncomputable def edgePlus {α : Type*} [Fintype α] (G : SimpleGraph α) (y : α → ℝ) : ℝ := by
  classical
  exact (∑ i, ∑ j, if G.Adj i j then (y i+y j)^2 else 0)/2

noncomputable def degreeNorm {α : Type*} [Fintype α] (G : SimpleGraph α) (y : α → ℝ) : ℝ := by
  classical
  exact ∑ i, (G.degree i : ℝ)*y i^2

theorem plus_complete {α : Type*} [Fintype α] (y : α → ℝ) :
    edgePlus (⊤ : SimpleGraph α) y =
      ((Fintype.card α : ℝ)-2)*(∑ i, y i^2)+(∑ i, y i)^2 := by
  classical
  unfold edgePlus
  have point (i j : α) :
      @ite ℝ ((⊤ : SimpleGraph α).Adj i j) (Classical.propDecidable _) ((y i+y j)^2) 0 =
      y i^2 + y j^2 + (2*y i)*y j - (if i=j then 4*y i^2 else 0) := by
    by_cases h : i=j
    · subst j
      simp
      ring
    · simp [SimpleGraph.top_adj,h]
      ring
  calc
    _ = (∑ i, ∑ j, (y i^2 + y j^2 + (2*y i)*y j -
        (if i=j then 4*y i^2 else 0)))/2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact point i j
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ←Finset.mul_sum]
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      simp only [←Finset.mul_sum, ←Finset.sum_mul]
      ring

theorem parallelogram {α : Type*} [Fintype α] (G : SimpleGraph α) (y : α → ℝ) :
    edgeEnergy G y + edgePlus G y = 2*degreeNorm G y := by
  classical
  let q := fun i j => if G.Adj i j then y i^2 else 0
  have degree_row (i : α) : (∑ j, q i j) = (G.degree i : ℝ)*y i^2 := by
    simp only [q, ←Finset.sum_filter, ←SimpleGraph.neighborFinset_eq_filter,
      Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  have sym_sum :
      (∑ i, ∑ j, if G.Adj i j then y j^2 else 0) = ∑ i, ∑ j, q i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [q, G.adj_comm j i]
  have point (i j : α) :
      (if G.Adj i j then (y i-y j)^2 else 0)+(if G.Adj i j then (y i+y j)^2 else 0) =
        2*q i j+2*(if G.Adj i j then y j^2 else 0) := by
    by_cases h : G.Adj i j <;> simp [q,h]
    ring
  calc
    edgeEnergy G y + edgePlus G y =
        (∑ i, ∑ j, ((if G.Adj i j then (y i-y j)^2 else 0)+
          (if G.Adj i j then (y i+y j)^2 else 0)))/2 := by
      unfold edgeEnergy edgePlus
      simp only [Finset.sum_add_distrib]
      ring
    _ = 2*degreeNorm G y := by
      simp_rw [point, Finset.sum_add_distrib, ←Finset.mul_sum]
      rw [sym_sum]
      simp_rw [degree_row]
      unfold degreeNorm
      ring

theorem degree_norm_le {α : Type*} [Fintype α] (G : SimpleGraph α) (y : α → ℝ)
    (mean : (∑ i, y i) = 0) :
    2*degreeNorm G y ≤ edgeEnergy G y+((Fintype.card α : ℝ)-2)*(∑ i,y i^2) := by
  classical
  have plus_le : edgePlus G y ≤ edgePlus ⊤ y := by
    unfold edgePlus
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases g : G.Adj i j
    · simp [g,SimpleGraph.top_adj,g.ne]
    · simp [g]
      split <;> positivity
  have a := parallelogram G y
  rw [plus_complete y, mean, zero_pow (by decide : (2:ℕ)≠0), add_zero] at plus_le
  linarith

theorem gap_implies_degree_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (μ : ℝ) (hμ : 0 ≤ μ) (pos : 0 < (n : ℝ)-2+μ) (y : Fin n → ℝ)
    (mean : (∑ i, y i) = 0) (hOrd : μ*(∑ i, y i^2) ≤ edgeEnergy G y) :
    (2*μ/((n : ℝ)-2+μ))*degreeNorm G y ≤ edgeEnergy G y := by
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := degree_norm_le G y mean
  rw [Fintype.card_fin] at h
  have mh := mul_le_mul_of_nonneg_left h hμ
  have oh := mul_le_mul_of_nonneg_left hOrd (show 0 ≤ (n : ℝ)-2 by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ pos]
  nlinarith only [mh,oh]

theorem center_energy_eq {α : Type*} [Fintype α] (G : SimpleGraph α) (f : α → ℝ) (c : ℝ) :
    edgeEnergy G (fun i => f i-c) = edgeEnergy G f := by
  classical
  unfold edgeEnergy
  simp only [sub_sub_sub_cancel_right]

theorem center_norm_le {α : Type*} [Fintype α] (G : SimpleGraph α) (f : α → ℝ) (c : ℝ)
    (zeroMean : by classical exact (∑ i, (G.degree i : ℝ)*f i) = 0) :
    degreeNorm G f ≤ degreeNorm G (fun i => f i-c) := by
  classical
  let w : α → ℝ := fun i => G.degree i
  have eq : (∑ i, w i*(f i-c)^2) =
      (∑ i, w i*(f i)^2) - (2*c)*(∑ i, w i*f i) + c^2*(∑ i, w i) := by
    calc
      _ = ∑ i, (w i*(f i)^2 - (2*c)*(w i*f i)+c^2*w i) := by
        apply Finset.sum_congr rfl
        intros
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ←Finset.mul_sum]
  have wz : (∑ i, w i*f i) = 0 := zeroMean
  rw [wz, mul_zero, sub_zero] at eq
  have non : 0 ≤ c^2*(∑ i, w i) := by dsimp [w]; positivity
  change (∑ i, w i*f i^2) ≤ ∑ i, w i*(f i-c)^2
  linarith only [eq,non]

theorem exists_weighted_test {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hc : G.Connected) :
    by classical exact ∃ f : Fin n → ℝ, (∑ i, (G.degree i : ℝ)*f i) = 0 ∧ 0 < degreeNorm G f := by
  classical
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have ne : u ≠ v := by
    intro eq
    have h : (0 : ℕ) = 1 := congrArg Fin.val eq
    omega
  let _ : Nontrivial (Fin n) := ⟨u,v,ne⟩
  let w : Fin n → ℝ := fun i => G.degree i
  have weight_pos (i : Fin n) : 0 < w i := by
    dsimp [w]
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial i
  let f : Fin n → ℝ := fun i => (if i=u then w v else 0)-(if i=v then w u else 0)
  refine ⟨f, ?_, ?_⟩
  · change (∑ i, w i*((if i=u then w v else 0)-(if i=v then w u else 0)))=0
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  · have hu : f u = w v := by simp [f,ne]
    have ph : 0 < w u*(f u)^2 := by rw [hu]; have w₁ := weight_pos u; have w₂ := weight_pos v; positivity
    change 0 < ∑ i, w i*(f i)^2
    exact ph.trans_le (Finset.single_le_sum (fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _))
      (Finset.mem_univ u))

theorem normalized_gap_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (μ : ℝ) (hμ : 0 ≤ μ) (pos : 0 < (n : ℝ)-2+μ)
    (ordinary : ∀ f : Fin n → ℝ, (∑ i,f i) = 0 →
      μ*(∑ i, f i^2) ≤ edgeEnergy G f) :
    2*μ/((n : ℝ)-2+μ) ≤ normalizedGap G := by
  classical
  unfold normalizedGap
  rw [ite_eq_left hconn]
  apply le_csInf
  · obtain ⟨f,hf,hpos⟩ := exists_weighted_test hn G hconn
    exact ⟨edgeEnergy G f/degreeNorm G f,f,hf,hpos,rfl⟩
  · rintro x ⟨f,hw,hd,rfl⟩
    let c := (∑ i, f i)/(n:ℝ)
    let y := fun i => f i-c
    have nc : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have yh : (∑ i, y i) = 0 := by
      simp only [y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, c]
      field_simp [nc.ne']
      ring
    have gr := gap_implies_degree_bound hn G μ hμ pos y yh (ordinary y yh)
    have eq : edgeEnergy G y = edgeEnergy G f := center_energy_eq G f c
    have bound : (2*μ/((n : ℝ)-2+μ))*degreeNorm G f ≤ edgeEnergy G f := by
      rw [eq] at gr
      exact (mul_le_mul_of_nonneg_left (center_norm_le G f c hw)
        (div_nonneg (by positivity) pos.le)).trans gr
    exact (le_div_iff₀ hd).mpr bound

end Cone
