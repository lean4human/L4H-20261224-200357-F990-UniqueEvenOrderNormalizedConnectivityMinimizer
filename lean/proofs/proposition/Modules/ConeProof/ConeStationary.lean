import ConeProof.ConePathEnergy

open scoped BigOperators
open Finset

namespace Cone

noncomputable def dot {V : Type*} [Fintype V] (f g : V → ℝ) : ℝ :=
  ∑ i, f i * g i

private theorem energy_along_line {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f g : V → ℝ) (t : ℝ) :
    edgeEnergy G (fun i => f i + t*g i) = edgeEnergy G f +
      2*t*(∑ i, g i*lapAt G f i) + t^2*edgeEnergy G g := by
  classical
  let cross i j := if G.Adj i j then (f i-f j)*(g i-g j) else 0
  have expand (i j : V) :
      (if G.Adj i j then (f i+t*g i-(f j+t*g j))^2 else 0) =
        (if G.Adj i j then (f i-f j)^2 else 0) +
        2*t*cross i j + t^2*(if G.Adj i j then (g i-g j)^2 else 0) := by
    by_cases e : G.Adj i j
    · simp [e,cross]
      ring
    · simp [e,cross]
  let left i j := if G.Adj i j then g i*(f i-f j) else 0
  have antisym (i j : V) : cross i j = left i j + left j i := by
    by_cases e : G.Adj i j
    · simp [cross,left,e,e.symm]
      ring
    · have rev : ¬ G.Adj j i := fun h => e h.symm
      simp [cross,left,e,rev]
  have cross_sum : (∑ i, ∑ j, cross i j) = 2*(∑ i, g i*lapAt G f i) := by
    have transposed : (∑ i, ∑ j, left j i) = ∑ i, ∑ j, left i j := sum_comm
    have row (i : V) : (∑ j, left i j) = g i * lapAt G f i := by
      rw [lapAt,mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases e : G.Adj i j <;> simp [left,e]
    simp only [antisym, sum_add_distrib, transposed, row]
    ring
  unfold edgeEnergy
  simp_rw [expand, sum_add_distrib, ← mul_sum]
  rw [cross_sum]
  ring

private theorem norm_along_line {V : Type*} [Fintype V] (f g : V → ℝ) (t : ℝ) :
    (∑ i, (f i+t*g i)^2) = (∑ i, f i^2) + 2*t*dot g f + t^2*(∑ i, g i^2) := by
  have eq (i : V) : (f i+t*g i)^2 = f i^2 + 2*t*(g i*f i) + t^2*g i^2 := by ring
  simp_rw [eq, sum_add_distrib, ← mul_sum, dot]

private theorem lap_sum_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℝ) :
    (∑ i, lapAt G f i) = 0 := by
  classical
  let entry i j := if G.Adj i j then f i-f j else 0
  change (∑ i, ∑ j, entry i j) = 0
  have flip (i j : V) : entry j i = - entry i j := by
    by_cases e : G.Adj i j
    · simp [entry,e,e.symm]
    · have rev : ¬ G.Adj j i := fun h => e h.symm
      simp [entry,e,rev]
  have sym : (∑ i, ∑ j, entry i j) = -(∑ i, ∑ j, entry i j) := by
    calc
      _ = ∑ i, ∑ j, entry j i := sum_comm
      _ = ∑ i, ∑ j, -entry i j := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        exact flip i j
      _ = _ := by simp only [sum_neg_distrib]
  linarith

private theorem linear_term_eq_zero {a b : ℝ} (hb : 0 ≤ b)
    (every : ∀ t : ℝ, 0 ≤ a*t + b*t^2) : a = 0 := by
  have pos : 0 < b + 1 := by linarith
  have h := every (-a/(b+1))
  have identity : a*(-a/(b+1)) + b*(-a/(b+1))^2 = -(a^2)/(b+1)^2 := by
    field_simp [pos.ne']
    ring
  rw [identity] at h
  have r := (le_div_iff₀ (sq_pos_of_pos pos)).mp h
  have eq : a^2 = 0 := by nlinarith only [r, sq_nonneg a]
  exact (mul_eq_zero.mp (by simpa only [pow_two] using eq)).elim id id

/-- A minimum of the ordinary Rayleigh quotient on mean-zero vectors is
an eigenvector of the graph Laplacian. -/
theorem stationary_of_ordinary_minimum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (f : V → ℝ) (μ : ℝ) (mean : (∑ i, f i) = 0)
    (attain : edgeEnergy G f = μ*(∑ i, f i^2))
    (bound : ∀ g : V → ℝ, (∑ i, g i) = 0 → μ*(∑ i, g i^2) ≤ edgeEnergy G g) :
    ∀ v, lapAt G f v = μ*f v := by
  classical
  have orthogonal (g : V → ℝ) (mean_g : (∑ i, g i) = 0) :
      (∑ i, g i * lapAt G f i) = μ*dot g f := by
    have nonnegative := sub_nonneg.mpr (bound g mean_g)
    have all (t : ℝ) : 0 ≤ (2*((∑ i, g i*lapAt G f i)-μ*dot g f))*t +
        (edgeEnergy G g-μ*(∑ i, g i^2))*t^2 := by
      have mean_t : (∑ i, (f i+t*g i)) = 0 := by rw [sum_add_distrib, ← mul_sum, mean, mean_g]; ring
      have step := bound (fun i => f i+t*g i) mean_t
      rw [energy_along_line, norm_along_line, attain] at step
      nlinarith only [step]
    have identity := linear_term_eq_zero nonnegative all
    linarith
  intro v
  let q : ℝ := Fintype.card V
  have q_pos : 0 < q := by dsimp [q]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  let g (i : V) : ℝ := (if i = v then 1 else 0) - 1/q
  have g_mean : (∑ i, g i) = 0 := by
    simp only [g, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
      card_univ, nsmul_eq_mul]
    change 1 - q*(1/q) = 0
    field_simp [q_pos.ne']
    ring
  have g_term (h : V → ℝ) (h_mean : (∑ i, h i) = 0) :
      (∑ i, g i * h i) = h v := by
    simp only [g, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true, ← mul_sum, h_mean, mul_zero, sub_zero]
  have result := orthogonal g g_mean
  rw [g_term (lapAt G f) (lap_sum_zero G f), dot, g_term f mean] at result
  exact result

end Cone
