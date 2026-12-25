import Target
import ConeProof.ConeSquareBound

theorem wishpool_solution : wishpool_target_prop := by
  apply Cone.full_target_of_ordinary_laplacian_sum
  intro n h G _ _
  have : Nontrivial (Fin n) := by
    refine ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩⟩
    intro equal
    have same := congrArg Fin.val equal
    simp at same
  exact Cone.ordinary_laplacian_sum G
