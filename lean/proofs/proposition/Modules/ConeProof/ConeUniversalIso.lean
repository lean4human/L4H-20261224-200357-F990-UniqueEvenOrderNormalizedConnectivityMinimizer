import ConeProof.ConeUniversalEnergy
import Mathlib.SetTheory.Cardinal.NatCard

open scoped BigOperators

namespace Cone

theorem offHub_card {n : ℕ} (h : Fin n) : Fintype.card (offHub h) = n-1 := by
  classical
  have hCard := Nat.card_congr (Equiv.optionSubtypeNe h)
  rw [Finite.card_option,Nat.card_fin,Nat.card_eq_fintype_card] at hCard
  change Fintype.card (offHub h) + 1 = n at hCard
  omega

private def candidateHub (s : ℕ) : Fin (2*s+2) := ⟨0,by omega⟩

private abbrev CandidateBase (s : ℕ) := offHub (candidateHub s)

private def candidateLeft {s : ℕ} (v : CandidateBase s) : Prop := v.val.val ≤ s

private theorem candidateLeft_card (s : ℕ) :
    by classical exact Fintype.card {v : CandidateBase s // candidateLeft v} = s := by
  classical
  let e : Fin s ≃ {v : CandidateBase s // candidateLeft v} :=
    { toFun x := ⟨⟨⟨x.val+1, by have := x.isLt; omega⟩,
        fun eq => by
          have n := congrArg Fin.val eq
          change x.val+1=0 at n
          omega⟩, by
          have h := x.isLt
          change x.val + 1 ≤ s
          omega⟩
      invFun x := ⟨x.val.val.val-1, by
        have lo : x.val.val.val ≠ 0 := fun eq => x.val.property (Fin.ext eq)
        have hi : x.val.val.val ≤ s := x.property
        omega⟩
      left_inv x := by apply Fin.ext; change x.val + 1 - 1 = x.val; omega
      right_inv x := by
        apply Subtype.ext
        apply Subtype.ext
        apply Fin.ext
        have lo : x.val.val.val ≠ 0 := fun eq => x.val.property (Fin.ext eq)
        change x.val.val.val - 1 + 1 = x.val.val.val
        omega }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin s)

theorem cone_iso_of_balanced_partition {s : ℕ} (G : SimpleGraph (Fin (2*s+2)))
    (hub : Fin (2*s+2)) (full : ∀ v, v ≠ hub → G.Adj hub v) (P : offHub hub → Prop)
    (leftSize : Nat.card {v // P v} = s)
    (adjacent : ∀ i j : offHub hub, i ≠ j → (G.Adj i.val j.val ↔ (P i ↔ P j))) :
    Nonempty (G ≃g balancedTwoCliqueCone s) := by
  classical
  have leftCard : Fintype.card {v // P v} = s := by
    rw [← Nat.card_eq_fintype_card, leftSize]
  let Q : CandidateBase s → Prop := candidateLeft
  have rightCard : Fintype.card {v // ¬P v} = s+1 := by
    rw [Fintype.card_subtype_compl,leftCard,offHub_card]
    omega
  have rightTarget : Fintype.card {v // ¬Q v} = s+1 := by
    rw [Fintype.card_subtype_compl,show Fintype.card {v // Q v} = s from candidateLeft_card s,offHub_card]
    omega
  let left : {v // P v} ≃ {v // Q v} :=
    Fintype.equivOfCardEq (leftCard.trans (candidateLeft_card s).symm)
  let right : {v // ¬P v} ≃ {v // ¬Q v} := Fintype.equivOfCardEq (rightCard.trans rightTarget.symm)
  let base : offHub hub ≃ CandidateBase s :=
    (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr left right).trans (Equiv.sumCompl Q))
  have preserves (i : offHub hub) : Q (base i) ↔ P i := by
    by_cases hi : P i
    · have transfer : Q (base i) := by
        change Q ((Equiv.sumCompl Q) ((Equiv.sumCongr left right) ((Equiv.sumCompl P).symm i)))
        rw [Equiv.sumCompl_symm_apply_of_pos hi]
        exact (left ⟨i,hi⟩).property
      simp [hi,transfer]
    · have transfer : ¬ Q (base i) := by
        change ¬ Q ((Equiv.sumCompl Q) ((Equiv.sumCongr left right) ((Equiv.sumCompl P).symm i)))
        rw [Equiv.sumCompl_symm_apply_of_neg hi]
        exact (right ⟨i,hi⟩).property
      simp [hi,transfer]
  let label := (Equiv.optionSubtypeNe hub).symm.trans
    ((Equiv.optionCongr base).trans (Equiv.optionSubtypeNe (candidateHub s)))
  have hub_label : label hub = candidateHub s := by simp [label]
  have base_label (v : offHub hub) : label v.val = (base v).val := by
    simp [label,Equiv.optionSubtypeNe_symm_of_ne v.property]
  refine ⟨{ toEquiv := label, map_rel_iff' := ?_ }⟩
  intro i j
  by_cases ij : i=j
  · subst j
    simp
  · have separated : label i ≠ label j := fun h => ij (label.injective h)
    by_cases ih : i=hub
    · subst i
      have edge := full j (Ne.symm ij)
      rw [hub_label] at separated ⊢
      exact iff_of_true ⟨separated,.inl rfl⟩ edge
    · by_cases jh : j=hub
      · subst j
        have edge := (full i ih).symm
        rw [hub_label] at separated ⊢
        exact iff_of_true ⟨separated,.inr (.inl rfl)⟩ edge
      · let a : offHub hub := ⟨i,ih⟩
        let b : offHub hub := ⟨j,jh⟩
        have ah : (label i).val ≠ 0 := fun h =>
          (base a).property (Fin.ext ((congrArg Fin.val (base_label a)).symm.trans h))
        have bh : (label j).val ≠ 0 := fun h =>
          (base b).property (Fin.ext ((congrArg Fin.val (base_label b)).symm.trans h))
        have al : (label i).val ≤ s ↔ P a := by
          change (label a.val).val ≤ s ↔ P a
          rw [base_label]
          exact preserves a
        have bl : (label j).val ≤ s ↔ P b := by
          change (label b.val).val ≤ s ↔ P b
          rw [base_label]
          exact preserves b
        change (label i ≠ label j ∧ ((label i).val=0 ∨ (label j).val=0 ∨
          ((label i).val ≤ s ↔ (label j).val ≤ s))) ↔ G.Adj a.val b.val
        simp only [ah,bh,false_or]
        rw [al,bl,adjacent a b (fun e => ij (congrArg Subtype.val e))]
        exact and_iff_right separated

end Cone
