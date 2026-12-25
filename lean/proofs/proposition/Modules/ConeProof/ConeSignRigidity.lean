import ConeProof.ConeSmallDiameter

open scoped BigOperators
open Finset

namespace Cone

private noncomputable def signError {V : Type*} (G : SimpleGraph V) (y : V → ℝ)
    (i j : V) : ℝ := by
  classical
  exact if i ≠ j ∧ ¬ (G.Adj i j ↔ (0 < y i ↔ 0 < y j)) then 4 * |y i| * |y j| else 0

private theorem signError_nonneg {V : Type*} (G : SimpleGraph V) (y : V → ℝ)
    (i j : V) : 0 ≤ signError G y i j := by
  unfold signError
  split <;> positivity

private theorem signError_symm {V : Type*} (G : SimpleGraph V) (y : V → ℝ)
    (i j : V) : signError G y i j = signError G y j i := by
  classical
  have h : (i ≠ j ∧ ¬(G.Adj i j ↔ (0 < y i ↔ 0 < y j))) ↔
      (j ≠ i ∧ ¬(G.Adj j i ↔ (0 < y j ↔ 0 < y i))) := by
    have swap : (0 < y j ↔ 0 < y i) ↔ (0 < y i ↔ 0 < y j) := iff_comm
    rw [G.adj_comm j i,swap]
    exact and_congr ne_comm Iff.rfl
  unfold signError
  by_cases wrong : i ≠ j ∧ ¬(G.Adj i j ↔ (0 < y i ↔ 0 < y j))
  · rw [ite_eq_left wrong, ite_eq_left (h.mp wrong)]
    ring
  · have right : ¬ (j ≠ i ∧ ¬(G.Adj j i ↔ (0 < y j ↔ 0 < y i))) := fun w => wrong (h.mpr w)
    rw [ite_eq_right wrong, ite_eq_right right]

private theorem sign_error_point {V : Type*} (G : SimpleGraph V) (y : V → ℝ) (i j : V) :
    by classical exact
      (if G.Adj i j then (y i-y j)^2 else 0)+(if Gᶜ.Adj i j then (y i+y j)^2 else 0) =
        (|y i|-|y j|)^2+signError G y i j := by
  classical
  by_cases same : i=j
  · subst j
    simp [signError]
  · by_cases edge : G.Adj i j
    · have no : ¬Gᶜ.Adj i j := fun h => (SimpleGraph.compl_adj _ _ _).mp h |>.2 edge
      by_cases a : 0 < y i <;> by_cases b : 0 < y j
      · simp [signError,same,edge,no,a,b,abs_of_pos]
      · simp [signError,same,edge,no,a,b,abs_of_pos a,abs_of_nonpos (le_of_not_gt b)]
        ring
      · simp [signError,same,edge,no,a,b,abs_of_pos b,abs_of_nonpos (le_of_not_gt a)]
        ring
      · simp [signError,same,edge,no,a,b,abs_of_nonpos (le_of_not_gt a),abs_of_nonpos (le_of_not_gt b)]
        ring
    · have yes : Gᶜ.Adj i j := (SimpleGraph.compl_adj _ _ _).mpr ⟨same,edge⟩
      by_cases a : 0 < y i <;> by_cases b : 0 < y j
      · simp [signError,same,edge,yes,a,b,abs_of_pos]
        ring
      · simp [signError,same,edge,yes,a,b,abs_of_pos a,abs_of_nonpos (le_of_not_gt b)]
      · simp [signError,same,edge,yes,a,b,abs_of_pos b,abs_of_nonpos (le_of_not_gt a)]
        ring
      · simp [signError,same,edge,yes,a,b,abs_of_nonpos (le_of_not_gt a),abs_of_nonpos (le_of_not_gt b)]
        ring

private theorem sign_energy_decomposition {V : Type*} [Fintype V]
    (G : SimpleGraph V) (y : V → ℝ) (unit : (∑ i, y i^2) = 1) :
    edgeEnergy G y + edgePlus Gᶜ y =
      (Fintype.card V : ℝ) - (∑ i, |y i|)^2 + (∑ i, ∑ j, signError G y i j)/2 := by
  classical
  have base : (∑ i : V, ∑ j : V, (|y i|-|y j|)^2)/2 =
      (Fintype.card V : ℝ) - (∑ i, |y i|)^2 := by
    have square (i j : V) : (|y i|-|y j|)^2 = y i^2 + y j^2 - (2*|y i|)*|y j| := by
      rw [show (|y i|-|y j|)^2 = |y i|^2 + |y j|^2 - (2*|y i|)*|y j| by ring,
        sq_abs,sq_abs]
    simp_rw [square,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
      card_univ, ← sum_mul]
    simp only [← mul_sum,unit]
    ring
  calc
    _ = (∑ i, ∑ j, ((if G.Adj i j then (y i-y j)^2 else 0) +
        (if Gᶜ.Adj i j then (y i+y j)^2 else 0)))/2 := by
      unfold edgeEnergy edgePlus
      simp only [sum_add_distrib]
      ring
    _ = _ := by
      simp_rw [sign_error_point,sum_add_distrib]
      linarith only [base]

private theorem pair_sign_error_le {V : Type*} [Fintype V] {i j : V}
    (G : SimpleGraph V) (y : V → ℝ) (ne : i ≠ j) :
    signError G y i j ≤ (∑ a, ∑ b, signError G y a b)/2 := by
  classical
  let S : Finset V := {i,j}
  have inequality :
      (∑ a ∈ S, ∑ b, signError G y a b) ≤ ∑ a, ∑ b, signError G y a b := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro a _ _
    exact sum_nonneg (fun b _ => signError_nonneg G y a b)
  have ib : i ∉ ({j} : Finset V) := by simp [ne]
  have eq : (∑ a ∈ S, ∑ b, signError G y a b) =
      (∑ b, signError G y i b) + ∑ b, signError G y j b := by
    dsimp [S]
    rw [sum_insert ib,sum_singleton]
  have first := single_le_sum (f := signError G y i)
    (fun b _ => signError_nonneg G y i b) (mem_univ j)
  have second := single_le_sum (f := signError G y j)
    (fun b _ => signError_nonneg G y j b) (mem_univ i)
  rw [signError_symm G y j i] at second
  linarith only [inequality,eq,first,second]

/-- The cone's edge and missing-edge energy condition forces two sign cliques. -/
theorem sign_clique_rigidity {V : Type*} [Fintype V] (n₀ : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) (y : V → ℝ) (unit : (∑ i, y i^2) = 1)
    (bound : edgeEnergy G y + edgePlus Gᶜ y ≤ 2/((Fintype.card V : ℝ)+1)) :
    (∀ i, y i ≠ 0) ∧ ∀ i j, i ≠ j → (G.Adj i j ↔ (0 < y i ↔ 0 < y j)) := by
  classical
  let N : ℝ := Fintype.card V
  let δ := 2/(N+1)
  have N3 : 3 ≤ N := by dsimp [N]; exact_mod_cast n₀
  have δsmall : δ < 1 := by
    dsimp [δ]
    apply (div_lt_iff₀ (by linarith : 0 < N+1)).mpr
    linarith
  have decomp := sign_energy_decomposition G y unit
  have err_nonnegative : 0 ≤ (∑ i, ∑ j, signError G y i j)/2 :=
    div_nonneg (sum_nonneg (fun i _ => sum_nonneg (fun j _ => signError_nonneg G y i j))) (by norm_num)
  have nonzero (a : V) : y a ≠ 0 := by
    intro zero
    let s := univ.erase a
    have subset_sum : (∑ i ∈ s, |y i|) = ∑ i, |y i| := by
      simp [s,zero]
    have squares : (∑ i ∈ s, |y i|^2) = 1 := by
      simp [s,zero,sq_abs,unit]
    have card : (s.card : ℝ) = N-1 := by
      dsimp [s,N]
      rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by omega),Nat.cast_one]
    have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |y i|)
    rw [subset_sum, squares,card,mul_one] at cs
    dsimp [δ,N] at δsmall
    linarith only [cs,decomp,bound,err_nonnegative,δsmall]
  refine ⟨nonzero,?_⟩
  intro i j ne
  by_contra wrong
  have err := pair_sign_error_le G y ne
  have penalty : signError G y i j = 4 * |y i| * |y j| := by
    unfold signError
    exact ite_eq_left ⟨ne,wrong⟩
  have force : (Fintype.card V : ℝ)-2/((Fintype.card V : ℝ)+1)+4 * |y i| * |y j| ≤
      (∑ k, |y k|)^2 := by
    rw [penalty] at err
    linarith only [decomp,bound,err]
  exact finite_wrong_pair_impossible ne n₀ (fun k => |y k|)
    (abs_pos.mpr (nonzero i)) (abs_pos.mpr (nonzero j))
    (by simpa only [sq_abs] using unit) force

/-- In even cone order, the two sign cliques differ in size by one. -/
theorem sign_clique_balanced {V : Type*} [Fintype V] [Nonempty V] (s : ℕ)
    (card : Fintype.card V = 2*s+1) (G : SimpleGraph V) (y : V → ℝ)
    (mean : (∑ i, y i) = 0) (unit : (∑ i, y i^2) = 1)
    (bound : edgeEnergy G y + edgePlus Gᶜ y ≤ 2/((Fintype.card V : ℝ)+1)) :
    by classical exact
      ((univ.filter fun i => 0 < y i).card = s ∨ (univ.filter fun i => 0 < y i).card = s+1) := by
  classical
  let N : ℝ := Fintype.card V
  let positiveVertices := univ.filter fun i => 0 < y i
  let p := positiveVertices.card
  have N_pos : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have err_nonnegative : 0 ≤ (∑ i, ∑ j, signError G y i j)/2 :=
    div_nonneg (sum_nonneg (fun i _ => sum_nonneg (fun j _ => signError_nonneg G y i j))) (by norm_num)
  have decomp := sign_energy_decomposition G y unit
  have threshold : N-2/(N+1) ≤ (∑ i, |y i|)^2 := by
    dsimp [N]
    linarith only [bound,decomp,err_nonnegative]
  have cs := centered_sign_cauchy y mean unit
  have signSum : (∑ i, if 0 < y i then (1 : ℝ) else -1) = 2*(p : ℝ)-N := by
    have point (i : V) : (if 0 < y i then (1 : ℝ) else -1) =
        2*(if 0 < y i then (1 : ℝ) else 0)-1 := by split <;> norm_num
    simp only [point,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one,
      ← sum_filter]
    simp [N,p,positiveVertices]
  rw [signSum] at cs
  change (∑ i, |y i|)^2 ≤ N-(2*(p : ℝ)-N)^2/N at cs
  have square : (2*(p : ℝ)-N)^2 < 2 := by
    have relaxed : (2*(p : ℝ)-N)^2/N ≤ 2/(N+1) := by linarith only [cs,threshold]
    have step := (div_le_iff₀ N_pos).mp relaxed
    have strict : 2/(N+1)*N < 2 := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < N+1)]
      linarith
    exact step.trans_lt strict
  have nval : N=2*(s : ℝ)+1 := by dsimp [N]; exact_mod_cast card
  rw [nval] at square
  change p=s ∨ p=s+1
  by_contra! outside
  have cases : p+1 ≤ s ∨ s+2 ≤ p := by omega
  rcases cases with lo | hi
  · have lo' : (p : ℝ)+1 ≤ s := by exact_mod_cast lo
    nlinarith only [square,lo',sq_nonneg (2*(p : ℝ)-(2*(s : ℝ)+1)+3)]
  · have hi' : (s : ℝ)+2 ≤ p := by exact_mod_cast hi
    nlinarith only [square,hi',sq_nonneg (2*(p : ℝ)-(2*(s : ℝ)+1)-3)]

end Cone
