import ConeProof.ConeUniversalIso
import ConeProof.ConeNormalizedMinimum

open scoped BigOperators
open Finset

namespace Cone

theorem universal_rigidity_below_threshold {s : ℕ} (hs : 1 ≤ s)
    (G : SimpleGraph (Fin (2*s+2))) (connected : G.Connected)
    (hub : Fin (2*s+2)) (full : ∀ v, v ≠ hub → G.Adj hub v)
    (small : normalizedGap G ≤ threshold (2*(s : ℝ)+1)) :
    Nonempty (G ≃g balancedTwoCliqueCone s) := by
  classical
  let V := offHub hub
  let N : ℝ := Fintype.card V
  let δ := 2/(N+1)
  have count : Fintype.card V = 2*s+1 := by
    dsimp [V]
    rw [offHub_card]
    omega
  have nr : N=2*(s : ℝ)+1 := by dsimp [N]; exact_mod_cast count
  have N3 : 3 ≤ N := by
    have ss : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have δsmall : δ < 1 := by
    dsimp [δ]
    apply (div_lt_iff₀ (by linarith : 0 < N+1)).mpr
    linarith
  have pos : 0 < N-δ := by linarith
  have N_pos : 0 < N := by linarith
  have threshold_eq : threshold (2*(s : ℝ)+1) = 2/(N-δ) := by
    rw [← nr]
    unfold threshold
    dsimp [δ]
    have b : N+1 ≠ 0 := by linarith
    have factor : N-2/(N+1) = (N-1)*(N+2)/(N+1) := by
      field_simp [b]
      ring
    rw [factor,div_div_eq_mul_div]
  obtain ⟨f,weighted,unit,energy⟩ := exists_normalized_minimum (by omega) G connected
  let shift : ℝ := (∑ v : V, f v.val)/N
  let g (v : Fin (2*s+2)) := f v-shift
  let y (i : V) := g i.val
  let h := g hub
  let H := baseGraph G hub
  let S := ∑ i, y i^2
  have centered : (∑ i, y i) = 0 := by
    change (∑ i : V, (f i.val-shift)) = 0
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,shift]
    change (∑ i : V, f i.val)-N*((∑ i : V, f i.val)/N)=0
    field_simp [N_pos.ne']
    ring
  have measure : 1 ≤ degreeNorm G g := by
    rw [← unit]
    exact center_norm_le G f shift weighted
  have energy_g : edgeEnergy G g ≤ 2/(N-δ) := by
    rw [show edgeEnergy G g = edgeEnergy G f from center_energy_eq G f shift,← energy,← threshold_eq]
    exact small
  have gap : (N-δ)*edgeEnergy G g ≤ 2*degreeNorm G g := by
    have hE := (le_div_iff₀ pos).mp energy_g
    linarith only [hE,measure]
  have S_pos : 0 < S := by
    by_contra! no
    have each (i : V) : y i = 0 := by
      have le := single_le_sum (f := fun i : V => y i^2)
        (fun j _ => sq_nonneg (y j)) (mem_univ i)
      change y i^2 ≤ S at le
      have square : y i^2=0 := by nlinarith only [le,no,sq_nonneg (y i)]
      exact (mul_eq_zero.mp (by simpa only [pow_two] using square)).elim id id
    have yz : y = fun _ => 0 := funext each
    have normEq := cone_degree_norm_split G hub full g
    change degreeNorm G g = N*h^2 + S + degreeNorm H y at normEq
    have energyEq := cone_energy_split G hub full g
    change edgeEnergy G g = edgeEnergy H y + ∑ i, (y i-h)^2 at energyEq
    have zero_energy : edgeEnergy H (fun _ => 0) = 0 := by unfold edgeEnergy; simp
    have zero_norm : degreeNorm H (fun _ => 0) = 0 := by unfold degreeNorm; simp
    have zeroS : S=0 := by dsimp [S]; simp only [yz,zero_pow (by decide : (2 : ℕ) ≠ 0),sum_const_zero]
    rw [zeroS,yz,zero_norm,add_zero,add_zero] at normEq
    rw [yz,zero_energy,zero_add] at energyEq
    have edge_value : edgeEnergy G g = N*h^2 := by
      simpa only [zero_sub,neg_sq,sum_const,card_univ,nsmul_eq_mul] using energyEq
    rw [normEq,edge_value] at gap
    rw [normEq] at measure
    have grow := mul_pos (show 0 < N-δ-2 by linarith) (show 0 < N*h^2 by linarith)
    nlinarith only [gap,grow]
  have baseBound : edgeEnergy H y + edgePlus Hᶜ y ≤ δ*S := by
    have size : 3 ≤ Fintype.card V := by rw [count]; omega
    exact cone_base_energy_bound G hub full size g centered gap
  let scale := Real.sqrt S
  have scale_pos : 0 < scale := Real.sqrt_pos.mpr S_pos
  have scale_sq : scale^2 = S := Real.sq_sqrt S_pos.le
  let z (i : V) := y i/scale
  have zmean : (∑ i, z i) = 0 := by simp only [z,← sum_div,centered,zero_div]
  have zone : (∑ i, z i^2) = 1 := by
    simp only [z,div_pow,← sum_div]
    change S/scale^2 = 1
    rw [scale_sq,div_self S_pos.ne']
  have zbound : edgeEnergy H z+edgePlus Hᶜ z ≤ δ := by
    change edgeEnergy H (fun i => y i/scale)+edgePlus Hᶜ (fun i => y i/scale) ≤ δ
    rw [edgeEnergy_div,edgePlus_div,← add_div,scale_sq]
    exact (div_le_iff₀ S_pos).mpr baseBound
  obtain ⟨_,clique⟩ := sign_clique_rigidity (by rw [count]; omega) H z zone zbound
  have inhab : Nonempty V := Fintype.card_pos_iff.mp (by rw [count]; omega)
  let _ : Nonempty V := inhab
  have balanced := sign_clique_balanced s count H z zmean zone zbound
  let P (i : V) := 0 < z i
  have cardP : Fintype.card {v // P v} = (univ.filter P).card :=
    Fintype.card_of_subtype _ (by simp [P])
  rcases balanced with left|right
  · apply cone_iso_of_balanced_partition G hub full P
      (by rw [Nat.card_eq_fintype_card,cardP,left])
    intro i j ne
    exact clique i j ne
  · let Q i := ¬P i
    have otherCard : Nat.card {v // Q v} = s := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,cardP,right,count]
      omega
    apply cone_iso_of_balanced_partition G hub full Q otherCard
    intro i j ne
    change H.Adj i j ↔ (¬P i ↔ ¬P j)
    rw [clique i j ne]
    tauto

end Cone
