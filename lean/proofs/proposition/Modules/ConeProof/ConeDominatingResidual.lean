import ConeProof.ConeSquareNoDominating

open scoped BigOperators
open Finset

namespace Cone

/-- In Afshari's two-centre estimate, the remainder controls the
contribution of the edge joining the centres. -/
theorem two_center_residual {V : Type*} (X Y Z : Finset V)
    (x : V → ℝ) (low high : ℝ) (order : low ≤ high)
    (nonemptyX : X.Nonempty) (nonemptyY : Y.Nonempty) :
    let a : ℝ := X.card
    let b : ℝ := Y.card
    let d := high-low
    let p := d+(∑ v ∈ X, (high-x v))+(∑ v ∈ Z, (high-x v))
    let q := d+(∑ v ∈ Y, (x v-low))+(∑ v ∈ Z, (x v-low))
    ((Z.card : ℝ)+1)*d^2 ≤
      p^2+q^2+b*(∑ v ∈ X, (high-x v)^2)+a*(∑ v ∈ Y, (x v-low)^2)+
      ∑ v ∈ Z, 2*((high-x v)^2+(x v-low)^2) := by
  dsimp only
  let a : ℝ := X.card
  let b : ℝ := Y.card
  let d := high-low
  let p := d+(∑ v ∈ X, (high-x v))+(∑ v ∈ Z, (high-x v))
  let q := d+(∑ v ∈ Y, (x v-low))+(∑ v ∈ Z, (x v-low))
  let energyX := ∑ v ∈ X, (high-x v)^2
  let energyY := ∑ v ∈ Y, (x v-low)^2
  let enclosure v := 2*((high-x v)^2+(x v-low)^2)
  have a_pos : 0 < a := by dsimp [a]; exact_mod_cast card_pos.mpr nonemptyX
  have b_pos : 0 < b := by dsimp [b]; exact_mod_cast card_pos.mpr nonemptyY
  have d_nonneg : 0 ≤ d := sub_nonneg.mpr order
  have commonTerm (v : V) : d^2 ≤ enclosure v := by
    dsimp [d,enclosure]
    nlinarith only [sq_nonneg (high-2*x v+low)]
  have commonSum : (Z.card : ℝ)*d^2 ≤ ∑ v ∈ Z, enclosure v := by
    calc
      _ = ∑ _ ∈ Z, d^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun v _ => commonTerm v)
  change ((Z.card : ℝ)+1)*d^2 ≤ p^2+q^2+b*energyX+a*energyY+∑ v ∈ Z, enclosure v
  by_cases outside : ∃ v ∈ Z, x v < low ∨ high < x v
  · classical
    obtain ⟨v,mem,point⟩ := outside
    have extra : 2*d^2 ≤ enclosure v := by
      dsimp [enclosure,d]
      rcases point with below | above
      · have non := mul_nonneg (sub_nonneg.mpr below.le) (sub_nonneg.mpr (below.le.trans order))
        nlinarith only [non,sq_nonneg (x v-low)]
      · have non := mul_nonneg (sub_nonneg.mpr above.le) (sub_nonneg.mpr (order.trans above.le))
        nlinarith only [non,sq_nonneg (high-x v)]
    have rest : ((Z.erase v).card : ℝ)*d^2 ≤ ∑ w ∈ Z.erase v, enclosure w := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum (fun w _ => commonTerm w)
    have eq := sum_erase_add Z enclosure mem
    have card_nat : (Z.erase v).card+1=Z.card := by
      have hp := card_pos.mpr (show Z.Nonempty from ⟨v,mem⟩)
      rw [card_erase_of_mem mem]
      omega
    have card : ((Z.erase v).card : ℝ)+1 = Z.card := by exact_mod_cast card_nat
    have x_non : 0 ≤ b*energyX := mul_nonneg b_pos.le (by dsimp [energyX]; positivity)
    have y_non : 0 ≤ a*energyY := mul_nonneg a_pos.le (by dsimp [energyY]; positivity)
    nlinarith only [extra,rest,eq,card,x_non,y_non,sq_nonneg p,sq_nonneg q]
  · have inside (v : V) (mem : v ∈ Z) : low ≤ x v ∧ x v ≤ high :=
      ⟨le_of_not_gt (fun h => outside ⟨v,mem,.inl h⟩),
        le_of_not_gt (fun h => outside ⟨v,mem,.inr h⟩)⟩
    have csX := weighted_block_cauchy X (fun v => x v-high) p b b_pos.le
    have csY := weighted_block_cauchy Y (fun v => low-x v) q a a_pos.le
    have exprX : p+(∑ v ∈ X, (x v-high)) = d+∑ v ∈ Z, (high-x v) := by
      have opp : (∑ v ∈ X, (x v-high)) = -(∑ v ∈ X, (high-x v)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro v _
        ring
      rw [opp]
      dsimp [p]
      ring
    have exprY : q+(∑ v ∈ Y, (low-x v)) = d+∑ v ∈ Z, (x v-low) := by
      have opp : (∑ v ∈ Y, (low-x v)) = -(∑ v ∈ Y, (x v-low)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro v _
        ring
      rw [opp]
      dsimp [q]
      ring
    have squareX : (∑ v ∈ X, (x v-high)^2) = energyX := by
      apply sum_congr rfl
      intro v _
      ring
    have squareY : (∑ v ∈ Y, (low-x v)^2) = energyY := by
      apply sum_congr rfl
      intro v _
      ring
    rw [exprX,squareX] at csX
    rw [exprY,squareY] at csY
    have left : d ≤ d+∑ v ∈ Z, (high-x v) :=
      le_add_of_nonneg_right (sum_nonneg (fun v m => sub_nonneg.mpr (inside v m).2))
    have right : d ≤ d+∑ v ∈ Z, (x v-low) :=
      le_add_of_nonneg_right (sum_nonneg (fun v m => sub_nonneg.mpr (inside v m).1))
    have xx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d_nonneg left 2) b_pos.le
    have yy := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d_nonneg right 2) a_pos.le
    have combined : (a+b)*d^2 ≤ (a+b)*(p^2+q^2+b*energyX+a*energyY) := by
      change b*(d+∑ v ∈ Z, (high-x v))^2 ≤ (a+b)*(p^2+b*energyX) at csX
      change a*(d+∑ v ∈ Z, (x v-low))^2 ≤ (b+a)*(q^2+a*energyY) at csY
      nlinarith only [csX,csY,xx,yy]
    have dBound := le_of_mul_le_mul_left combined (add_pos a_pos b_pos)
    nlinarith only [commonSum,dBound]

end Cone
