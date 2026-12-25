import ConeProof.ConeDisconnectedComplement

open scoped BigOperators
open Finset

namespace Cone

/-- The ordinary Rayleigh minimum on mean-zero unit vectors. -/
noncomputable def ordinaryGap {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sInf {z | ∃ f : V → ℝ, (∑ i, f i) = 0 ∧ (∑ i, f i^2) = 1 ∧ z = edgeEnergy G f}

theorem ordinaryGap_attained {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    ∃ f : V → ℝ, (∑ i, f i) = 0 ∧ (∑ i, f i^2) = 1 ∧
      ordinaryGap G = edgeEnergy G f ∧
      ∀ g : V → ℝ, (∑ i, g i) = 0 → ordinaryGap G * (∑ i, g i^2) ≤ edgeEnergy G g := by
  obtain ⟨f, mean, norm, minimum⟩ := exists_ordinary_minimum G
  let S := {z | ∃ f : V → ℝ, (∑ i, f i) = 0 ∧ (∑ i, f i^2) = 1 ∧ z = edgeEnergy G f}
  have least : IsLeast S (edgeEnergy G f) := by
    refine ⟨⟨f,mean,norm,rfl⟩,?_⟩
    rintro z ⟨g, zero, unit, rfl⟩
    simpa [unit] using minimum g zero
  have eq : ordinaryGap G = edgeEnergy G f := least.csInf_eq
  exact ⟨f,mean,norm,eq,by rw [eq]; exact minimum⟩

private theorem ordinaryGap_at_least_diameter {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (connected : G.Connected)
    (distance : ∀ a b, G.dist a b ≤ 3) : 4/(3*(n : ℝ)) ≤ ordinaryGap G := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have distinct : a ≠ b := by
    intro same
    have eq := congrArg Fin.val same
    change (0 : ℕ) = 1 at eq
    omega
  let _ : Nontrivial (Fin n) := ⟨a,b,distinct⟩
  obtain ⟨f,mean,norm,eq,_⟩ := ordinaryGap_attained G
  have base := ordinary_diameter_bound connected distance f mean
  rw [norm,Fintype.card_fin] at base
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [eq,div_le_iff₀ (by linarith : 0 < 3*(n : ℝ))]
  norm_num at base
  nlinarith only [base]

private theorem normalized_lower_from_ordinary {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} (connected : G.Connected) :
    gapBound ((n : ℝ)-1) (ordinaryGap G) ≤ normalizedGap G := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have distinct : a ≠ b := by
    intro same
    have eq := congrArg Fin.val same
    change (0 : ℕ) = 1 at eq
    omega
  let _ : Nontrivial (Fin n) := ⟨a,b,distinct⟩
  obtain ⟨f,_,_,eq,bound⟩ := ordinaryGap_attained G
  have pos : 0 ≤ ordinaryGap G := by rw [eq]; unfold edgeEnergy; positivity
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have gap := normalized_gap_bound (show 2 ≤ n by omega) G connected (ordinaryGap G)
    pos (by linarith) bound
  unfold gapBound
  simpa only [show (n : ℝ)-1-1 = (n : ℝ)-2 by ring] using gap

/-- Reduction of the remaining connected case to the ordinary Laplacian
Nordhaus–Gaddum lower bound. -/
theorem balanced_cone_strict_below_short_diameters {s : ℕ} (hs : 2 ≤ s)
    {G : SimpleGraph (Fin (2*s+2))} (connected : G.Connected) (complement : Gᶜ.Connected)
    (distG : ∀ a b, G.dist a b ≤ 3) (distC : ∀ a b, Gᶜ.dist a b ≤ 3)
    (ordinary_sum : 1 ≤ ordinaryGap G + ordinaryGap Gᶜ) :
    normalizedPair (balancedTwoCliqueCone s) < normalizedPair G := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have n₂ : 2 ≤ 2*s+2 := by omega
  have n₃ : 3 ≤ 2*s+2 := by omega
  let N : ℝ := 2*(s : ℝ)+1
  let t : ℝ := 4/(3*(N+1))
  have N_five : 5 ≤ N := by dsimp [N]; linarith
  have t_nonnegative : 0 ≤ t := by
    have : 0 < N+1 := by linarith
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) this.le)
  have t_half : t ≤ 1/2 := by
    have pos : 0 < 3*(N+1) := by linarith
    dsimp [t]
    apply (div_le_iff₀ pos).mpr
    linarith
  have gOrd := ordinaryGap_at_least_diameter n₂ connected distG
  have cOrd := ordinaryGap_at_least_diameter n₂ complement distC
  have count : (((2*s+2 : ℕ) : ℝ)) = N+1 := by push_cast; dsimp [N]; ring
  rw [count] at gOrd cOrd
  have scalar := gap_sum_lower (N := N) (t := t) (x := ordinaryGap G) (y := ordinaryGap Gᶜ)
    (by linarith) t_nonnegative t_half gOrd cOrd ordinary_sum
  have lowG := normalized_lower_from_ordinary n₃ connected
  have lowC := normalized_lower_from_ordinary n₃ complement
  rw [count,add_sub_cancel_right] at lowG lowC
  have high := small_diameter_excess N_five
  exact (balanced_cone_at_most_threshold (show 1 ≤ s by omega)).trans_lt
    (high.trans_le (scalar.trans (add_le_add lowG lowC)))

end Cone
