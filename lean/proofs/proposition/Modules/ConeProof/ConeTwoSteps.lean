import ConeProof.ConeStationary

open scoped BigOperators
open Finset

namespace Cone

private theorem normalize_vector {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ)
    (mean : (∑ i, f i) = 0) (nonzero : 0 < ∑ i, f i^2) :
    ∃ g : V → ℝ, (∑ i, g i) = 0 ∧ (∑ i, g i^2) = 1 ∧
      edgeEnergy G g = edgeEnergy G f / (∑ i, f i^2) := by
  classical
  let r := Real.sqrt (∑ i, f i^2)
  have rp : 0 < r := Real.sqrt_pos.2 nonzero
  have square : r^2 = ∑ i, f i^2 := Real.sq_sqrt nonzero.le
  let g (i : V) := f i / r
  refine ⟨g, ?_, ?_, ?_⟩
  · simp only [g, ← sum_div, mean, zero_div]
  · simp only [g, div_pow, ← sum_div, square, div_self nonzero.ne']
  · have point (i j : V) :
        (if G.Adj i j then (g i-g j)^2 else 0) =
          (if G.Adj i j then (f i-f j)^2 else 0)/r^2 := by
      by_cases e : G.Adj i j <;> simp [e,g,← sub_div,div_pow]
    unfold edgeEnergy
    simp_rw [point, ← sum_div, square]
    ring

theorem exists_ordinary_minimum {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ f : V → ℝ, (∑ i, f i) = 0 ∧ (∑ i, f i^2) = 1 ∧
      ∀ g : V → ℝ, (∑ i, g i) = 0 → edgeEnergy G f * (∑ i, g i^2) ≤ edgeEnergy G g := by
  classical
  let unit := {f : V → ℝ | (∑ i, f i) = 0 ∧ (∑ i, f i^2) = 1}
  have csum : Continuous (fun f : V → ℝ => ∑ i, f i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  have cnorm : Continuous (fun f : V → ℝ => ∑ i, f i^2) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  have closed : IsClosed unit := (isClosed_eq csum continuous_const).inter
    (isClosed_eq cnorm continuous_const)
  have box : unit ⊆ Set.Icc (fun _ : V => (-1 : ℝ)) (fun _ : V => (1 : ℝ)) := by
    intro f pair
    have individual (i : V) : f i^2 ≤ 1 := by
      have le_sum := single_le_sum (f := fun j : V => f j^2) (fun j _ => sq_nonneg (f j)) (mem_univ i)
      exact le_sum.trans_eq pair.2
    refine ⟨?_, ?_⟩ <;> intro i
    · have hi := individual i
      nlinarith only [hi, sq_nonneg (f i+1)]
    · have hi := individual i
      nlinarith only [hi, sq_nonneg (f i-1)]
  have compact : IsCompact unit := isCompact_Icc.of_isClosed_subset closed box
  have nonempty : unit.Nonempty := by
    obtain ⟨a,b,ne⟩ := exists_pair_ne V
    let h (i : V) : ℝ := (if i=a then 1 else 0)-(if i=b then 1 else 0)
    have sum0 : (∑ i, h i) = 0 := by simp [h,sum_sub_distrib]
    have norm_pos : 0 < ∑ i, h i^2 := by
      have ha : h a = 1 := by simp [h,ne]
      have bound := single_le_sum (f := fun i => h i^2) (fun j _ => sq_nonneg (h j)) (mem_univ a)
      rw [ha] at bound
      nlinarith only [bound]
    obtain ⟨g, hg, norm, _⟩ := normalize_vector G h sum0 norm_pos
    exact ⟨g, hg, norm⟩
  have continuous_energy : Continuous (edgeEnergy G) := by
    unfold edgeEnergy
    apply Continuous.div_const
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    by_cases h : G.Adj i j
    · simp only [h, ite_true]
      change Continuous (((fun f : V → ℝ => f i) - fun f => f j)^2)
      exact ((continuous_apply i).sub (continuous_apply j)).pow 2
    · simp only [h, ite_false]
      exact continuous_const
  obtain ⟨f, hf, minimum⟩ := compact.exists_isMinOn nonempty continuous_energy.continuousOn
  refine ⟨f, hf.1, hf.2, ?_⟩
  intro g hg
  have energy_nonneg : 0 ≤ edgeEnergy G g := by unfold edgeEnergy; positivity
  by_cases nonzero : 0 < ∑ i, g i^2
  · obtain ⟨scaled, mean_scaled, norm_scaled, energy_scaled⟩ := normalize_vector G g hg nonzero
    have le : edgeEnergy G f ≤ edgeEnergy G scaled := minimum ⟨mean_scaled,norm_scaled⟩
    rw [energy_scaled] at le
    exact (le_div_iff₀ nonzero).mp le
  · have zero : (∑ i, g i^2) = 0 :=
      le_antisymm (le_of_not_gt nonzero) (sum_nonneg (fun i _ => sq_nonneg (g i)))
    simpa [zero] using energy_nonneg

theorem ordinary_gap_ge_one_of_two_steps {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) (short : ∀ a b, a ≠ b → G.Adj a b ∨ ∃ w, G.Adj a w ∧ G.Adj b w)
    (g : V → ℝ) (mean_g : (∑ i, g i) = 0) :
    (∑ i, g i^2) ≤ edgeEnergy G g := by
  classical
  obtain ⟨f, mean, norm, bound⟩ := exists_ordinary_minimum G
  let μ := edgeEnergy G f
  have eigen := stationary_of_ordinary_minimum G f μ mean
    (by dsimp [μ]; rw [norm,mul_one]) bound
  obtain ⟨a, _, lo⟩ := Finset.exists_min_image univ f univ_nonempty
  obtain ⟨b, _, hi⟩ := Finset.exists_max_image univ f univ_nonempty
  have left (i : V) := lo i (mem_univ i)
  have right (i : V) := hi i (mem_univ i)
  have ab : f a < f b := by
    have range := midpoint_range_bound f a b left right mean
    by_contra! fail
    have eq : f a = f b := le_antisymm (left b) fail
    rw [eq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, norm] at range
    norm_num at range
  have distinct : a ≠ b := fun e => (ne_of_lt ab) (congrArg f e)
  have mu : 1 ≤ μ := eigenvalue_ge_one_of_two_steps f μ eigen left right ab (short a b distinct)
  have finite_nonneg : 0 ≤ ∑ i, g i^2 := sum_nonneg (fun i _ => sq_nonneg (g i))
  calc
    _ ≤ μ * ∑ i, g i^2 := by simpa only [one_mul] using mul_le_mul_of_nonneg_right mu finite_nonneg
    _ ≤ _ := bound g mean_g

theorem normalized_gap_ge_two_div_order_sub_one {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (connected : G.Connected)
    (short : ∀ a b, a ≠ b → G.Adj a b ∨ ∃ w, G.Adj a w ∧ G.Adj b w) :
    2 / ((n : ℝ)-1) ≤ normalizedGap G := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have distinct : a ≠ b := by
    intro h
    have eq := congrArg Fin.val h
    change (0 : ℕ) = 1 at eq
    omega
  let _ : Nontrivial (Fin n) := ⟨a,b,distinct⟩
  have proof := normalized_gap_bound hn G connected 1 (by norm_num) (by linarith)
    (fun g mean => by simpa using ordinary_gap_ge_one_of_two_steps G short g mean)
  convert proof using 1; ring

end Cone
