import ConeProof.ConeSignRigidity

open scoped BigOperators
open Finset

namespace Cone

theorem edgeEnergy_div {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) (r : ℝ) :
    edgeEnergy G (fun i => f i / r) = edgeEnergy G f / r^2 := by
  classical
  have point (i j : V) :
      (if G.Adj i j then (f i/r-f j/r)^2 else 0) =
        (if G.Adj i j then (f i-f j)^2 else 0)/r^2 := by
    by_cases e : G.Adj i j <;> simp [e,← sub_div,div_pow]
  unfold edgeEnergy
  simp_rw [point,← sum_div]
  ring

theorem edgePlus_div {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) (r : ℝ) :
    edgePlus G (fun i => f i / r) = edgePlus G f / r^2 := by
  classical
  have point (i j : V) :
      (if G.Adj i j then (f i/r+f j/r)^2 else 0) =
        (if G.Adj i j then (f i+f j)^2 else 0)/r^2 := by
    by_cases e : G.Adj i j <;> simp [e,← add_div,div_pow]
  unfold edgePlus
  simp_rw [point,← sum_div]
  ring

private theorem weighted_normalize {n : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → ℝ) (mean : by classical exact (∑ i, (G.degree i : ℝ)*f i) = 0)
    (positive : 0 < degreeNorm G f) :
    by
      classical
      exact ∃ g : Fin n → ℝ, (∑ i, (G.degree i : ℝ)*g i) = 0 ∧
        degreeNorm G g = 1 ∧ edgeEnergy G g = edgeEnergy G f / degreeNorm G f := by
  classical
  let r := Real.sqrt (degreeNorm G f)
  have square : r^2 = degreeNorm G f := Real.sq_sqrt positive.le
  let g (i : Fin n) := f i/r
  refine ⟨g,?_,?_,?_⟩
  · simp only [g,← mul_div_assoc,← sum_div,mean,zero_div]
  · unfold degreeNorm
    simp only [g,div_pow,← mul_div_assoc,← sum_div]
    change degreeNorm G f/r^2 = 1
    rw [square,div_self positive.ne']
  · exact (edgeEnergy_div G f r).trans (by rw [square])

/-- The admitted normalized Rayleigh quotient attains its infimum. -/
theorem exists_normalized_minimum {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (connected : G.Connected) :
    by
      classical
      exact ∃ f : Fin n → ℝ, (∑ i, (G.degree i : ℝ)*f i) = 0 ∧
        degreeNorm G f = 1 ∧ normalizedGap G = edgeEnergy G f := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have distinct : a ≠ b := by
    intro h
    have eq := congrArg Fin.val h
    change (0 : ℕ) = 1 at eq
    omega
  let _ : Nontrivial (Fin n) := ⟨a,b,distinct⟩
  let w (i : Fin n) : ℝ := G.degree i
  have w_lower (i : Fin n) : 1 ≤ w i := by
    dsimp [w]
    exact_mod_cast (connected.preconnected.degree_pos_of_nontrivial i : 1 ≤ G.degree i)
  let set := { f : Fin n → ℝ | (∑ i, w i*f i) = 0 ∧ degreeNorm G f = 1 }
  have csum : Continuous (fun f : Fin n → ℝ => ∑ i, w i*f i) :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have cnorm : Continuous (degreeNorm G) := by
    change Continuous (fun f : Fin n → ℝ => ∑ i, w i*f i^2)
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply i).pow 2))
  have closed : IsClosed set := (isClosed_eq csum continuous_const).inter
    (isClosed_eq cnorm continuous_const)
  have box : set ⊆ Set.Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ : Fin n => (1 : ℝ)) := by
    intro f inSet
    have individual (i : Fin n) : f i^2 ≤ 1 := by
      have le_sum := single_le_sum (f := fun j : Fin n => w j*f j^2)
        (fun j _ => mul_nonneg (by linarith [w_lower j]) (sq_nonneg (f j))) (mem_univ i)
      change w i*f i^2 ≤ degreeNorm G f at le_sum
      rw [inSet.2] at le_sum
      exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (w_lower i) (sq_nonneg (f i)) :
        f i^2 ≤ w i*f i^2).trans le_sum
    refine ⟨?_,?_⟩ <;> intro i
    · have hi := individual i
      nlinarith only [hi,sq_nonneg (f i+1)]
    · have hi := individual i
      nlinarith only [hi,sq_nonneg (f i-1)]
  have compact : IsCompact set := isCompact_Icc.of_isClosed_subset closed box
  have nonempty : set.Nonempty := by
    obtain ⟨f,mean,positive⟩ := exists_weighted_test hn G connected
    obtain ⟨g,zero,one,_⟩ := weighted_normalize G f mean positive
    exact ⟨g,zero,one⟩
  have continuous_energy : Continuous (edgeEnergy G) := by
    unfold edgeEnergy
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases h : G.Adj i j
    · simp only [h,ite_true]
      change Continuous (((fun f : Fin n → ℝ => f i)-fun f => f j)^2)
      exact ((continuous_apply i).sub (continuous_apply j)).pow 2
    · simp only [h,ite_false]
      exact continuous_const
  obtain ⟨f,hf,optimum⟩ := compact.exists_isMinOn nonempty continuous_energy.continuousOn
  refine ⟨f,hf.1,hf.2,?_⟩
  unfold normalizedGap
  rw [ite_eq_left connected]
  apply IsLeast.csInf_eq
  have unit : degreeNorm G f = 1 := hf.2
  have positive : 0 < degreeNorm G f := by rw [unit]; norm_num
  refine ⟨⟨f,hf.1,positive,?_⟩,?_⟩
  · change edgeEnergy G f = edgeEnergy G f / degreeNorm G f
    rw [hf.2,div_one]
  · rintro value ⟨g,mean,positive,rfl⟩
    obtain ⟨z,zero,one,ratio⟩ := weighted_normalize G g mean positive
    have hOpt : edgeEnergy G f ≤ edgeEnergy G z := optimum ⟨zero,one⟩
    change edgeEnergy G f ≤ edgeEnergy G g / degreeNorm G g
    rwa [ratio] at hOpt

end Cone
