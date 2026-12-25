import ConeProof.ConeEnergy

namespace Cone

def DominatingEdge {α : Type*} (G : SimpleGraph α) (u v : α) : Prop :=
  G.Adj u v ∧ ∀ w, w=u ∨ w=v ∨ G.Adj w u ∨ G.Adj w v

theorem dominating_of_compl_separation {α : Type*} {G : SimpleGraph α} {u v : α}
    (ne : u≠v) (noEdge : ¬Gᶜ.Adj u v) (noCommon : ∀ w, ¬(Gᶜ.Adj u w ∧ Gᶜ.Adj v w)) :
    DominatingEdge G u v := by
  classical
  refine ⟨?_,?_⟩
  · by_contra h
    exact noEdge ((SimpleGraph.compl_adj G u v).mpr ⟨ne,h⟩)
  · intro w
    by_cases wu : w=u
    · exact Or.inl wu
    by_cases wv : w=v
    · exact Or.inr (Or.inl wv)
    by_cases h : G.Adj w u
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr ?_))
      by_contra hv
      exact noCommon w ⟨(SimpleGraph.compl_adj G u w).mpr ⟨Ne.symm wu,fun a => h a.symm⟩,
        (SimpleGraph.compl_adj G v w).mpr ⟨Ne.symm wv,fun a => hv a.symm⟩⟩

theorem dominating_walks {α : Type*} {G : SimpleGraph α} {u v : α}
    (h : DominatingEdge G u v) (x y : α) : ∃ p : G.Walk x y, p.length≤3 := by
  have reach (w : α) : ∃ z, (z=u ∨ z=v) ∧ ∃ p : G.Walk w z, p.length≤1 := by
    rcases h.2 w with eq | eq | e | e
    · subst w
      exact ⟨u,Or.inl rfl,.nil,by simp⟩
    · subst w
      exact ⟨v,Or.inr rfl,.nil,by simp⟩
    · exact ⟨u,Or.inl rfl,e.toWalk,by simp⟩
    · exact ⟨v,Or.inr rfl,e.toWalk,by simp⟩
  have between : ∀ a b, (a=u ∨ a=v) → (b=u ∨ b=v) → ∃ p : G.Walk a b, p.length≤1 := by
    rintro a b (rfl|rfl) (rfl|rfl)
    · exact ⟨.nil,by simp⟩
    · exact ⟨h.1.toWalk,by simp⟩
    · exact ⟨h.1.symm.toWalk,by simp⟩
    · exact ⟨.nil,by simp⟩
  obtain ⟨a,ha,p,hp⟩ := reach x
  obtain ⟨b,hb,q,hq⟩ := reach y
  obtain ⟨m,hm⟩ := between a b ha hb
  refine ⟨(p.append m).append q.reverse,?_⟩
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse]
  omega

theorem midpoint_range_bound {α : Type*} [Fintype α] (f : α→ℝ) (a b : α)
    (lo : ∀ i, f a ≤ f i) (hi : ∀ i, f i ≤ f b) (mean : (∑ i, f i)=0) :
    4*(∑ i,f i^2) ≤ (Fintype.card α : ℝ)*(f b-f a)^2 := by
  let m := (f a+f b)/2
  let r := (f b-f a)/2
  have sq_le (i : α) : (f i-m)^2 ≤ r^2 := by
    have h₁ : 0 ≤ r-(f i-m) := by dsimp [r,m]; linarith [hi i]
    have h₂ : 0 ≤ r+(f i-m) := by dsimp [r,m]; linarith [lo i]
    nlinarith only [mul_nonneg h₁ h₂]
  have first : (∑ i,(f i-m)^2) ≤ (Fintype.card α : ℝ)*r^2 := by
    calc
      _ ≤ ∑ _ : α,r^2 := Finset.sum_le_sum fun i _ => sq_le i
      _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  have second : (∑ i,f i^2) ≤ ∑ i,(f i-m)^2 := by
    have id : (∑ i,(f i-m)^2) =
        (∑ i,f i^2)-(2*m)*(∑ i,f i)+(Fintype.card α : ℝ)*m^2 := by
      calc
        _ = ∑ i,(f i^2-(2*m)*f i+m^2) := by
          apply Finset.sum_congr rfl
          intros
          ring
        _ = _ := by
          simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
            Finset.sum_const,nsmul_eq_mul]
    rw [mean,mul_zero,sub_zero] at id
    have non : 0≤(Fintype.card α : ℝ)*m^2 := by positivity
    linarith
  have h := second.trans first
  dsimp [r] at h
  nlinarith only [h]

noncomputable def lapAt {α : Type*} [Fintype α] (G : SimpleGraph α) (f : α→ℝ) (v : α) : ℝ := by
  classical
  exact ∑ w, if G.Adj v w then f v-f w else 0

theorem eigenvalue_ge_one_of_two_steps {α : Type*} [Fintype α] {G : SimpleGraph α}
    (f : α→ℝ) (lam : ℝ) (eigen : ∀ v, lapAt G f v = lam*f v)
    {a b : α} (lo : ∀ i, f a≤f i) (hi : ∀ i, f i≤f b) (ne : f a<f b)
    (short : G.Adj a b ∨ ∃ w, G.Adj a w ∧ G.Adj b w) : 1≤lam := by
  classical
  let δ := fun w : α =>
    (if G.Adj b w then f b-f w else 0) - (if G.Adj a w then f a-f w else 0)
  have hδ (w : α) : 0≤δ w := by
    dsimp [δ]
    split <;> split <;> linarith [lo w,hi w]
  have witness : ∃ w, δ w=f b-f a := by
    rcases short with edge | ⟨w,e₁,e₂⟩
    · exact ⟨a,by simp [δ,edge.symm]⟩
    · refine ⟨w,?_⟩
      simp [δ,e₁,e₂]
  obtain ⟨w,hw⟩ := witness
  have hg : f b-f a ≤ ∑ i, δ i := by
    rw [←hw]
    exact Finset.single_le_sum (fun i _ => hδ i) (Finset.mem_univ w)
  have id : (∑ i, δ i) = lam*(f b-f a) := by
    calc
      _ = lapAt G f b-lapAt G f a := by
        simp only [δ,Finset.sum_sub_distrib,lapAt]
      _ = _ := by rw [eigen b,eigen a,mul_sub]
  rw [id] at hg
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ne)
  simpa only [one_mul] using hg

end Cone
