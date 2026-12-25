import ConeProof.ConeTwoSteps

namespace Cone

theorem normalized_pair_large_diameter {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (Fin n)} (connected : G.Connected)
    (complement : Gᶜ.Connected) {u v : Fin n} (long : 3 < G.dist u v) :
    threshold ((n : ℝ) - 1) < normalizedPair G := by
  have every (a b : Fin n) : G.dist a b ≤ n - 1 := by
    obtain ⟨p, path, len⟩ := connected.exists_path_of_dist a b
    have short := path.length_lt
    rw [len, Fintype.card_fin] at short
    omega
  have degree := normalized_gap_diameter_bound (show 2 ≤ n by omega)
    (show 0 < n - 1 by omega) connected every
  have two := normalized_gap_ge_two_div_order_sub_one (show 2 ≤ n by omega) complement
    (fun _ _ distinct => complement_has_two_steps long distinct)
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have strictly := large_diameter_excess (N := (n : ℝ)-1) (by linarith)
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at degree
  have same := add_le_add two degree
  unfold normalizedPair
  rw [add_comm]
  apply strictly.trans_le
  unfold gapBound
  rw [show (n : ℝ) - 1 - 1 = (n : ℝ) - 2 by ring]
  simpa only [sub_add_cancel, mul_comm ((n : ℝ)-1)] using same

end Cone
