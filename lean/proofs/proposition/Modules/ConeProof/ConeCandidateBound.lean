import ConeProof.ConeLargeDiameter

open scoped BigOperators
open Finset

namespace Cone

private abbrev Vertex (s : ℕ) := Fin (2*s+2)

private def hub (s : ℕ) : Vertex s := ⟨0, by omega⟩

private def leftVertices (s : ℕ) : Finset (Vertex s) :=
  univ.filter fun v => v.val ≠ 0 ∧ v.val ≤ s

private def rightVertices (s : ℕ) : Finset (Vertex s) :=
  univ.filter fun v => s < v.val

private theorem left_card (s : ℕ) : (leftVertices s).card = s := by
  let e : Fin s ↪ Vertex s :=
    ⟨fun i => ⟨i.val+1, by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (by have := congrArg Fin.val h; change i.val+1=j.val+1 at this; omega)⟩
  have form : leftVertices s = univ.map e := by
    ext v
    simp only [leftVertices, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      refine ⟨⟨v.val-1, by omega⟩, ?_⟩
      apply Fin.ext
      change v.val-1+1=v.val
      omega
    · rintro ⟨i, rfl⟩
      have := i.isLt
      change i.val+1 ≠ 0 ∧ i.val+1 ≤ s
      omega
  rw [form, card_map, card_univ, Fintype.card_fin]

private theorem right_card (s : ℕ) : (rightVertices s).card = s+1 := by
  let e : Fin (s+1) ↪ Vertex s :=
    ⟨fun i => ⟨i.val+s+1, by have := i.isLt; omega⟩,
      fun i j h => Fin.ext (by have := congrArg Fin.val h; change i.val+s+1=j.val+s+1 at this; omega)⟩
  have form : rightVertices s = univ.map e := by
    ext v
    simp only [rightVertices, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      refine ⟨⟨v.val-(s+1), by have := v.isLt; omega⟩, ?_⟩
      apply Fin.ext
      change v.val-(s+1)+s+1=v.val
      omega
    · rintro ⟨i, rfl⟩
      change s < i.val+s+1
      omega
  rw [form, card_map, card_univ, Fintype.card_fin]

private theorem sum_three_parts (s : ℕ) (F : Vertex s → ℝ) (a b : ℝ)
    (left : ∀ v ∈ leftVertices s, F v = a)
    (right : ∀ v ∈ rightVertices s, F v = b) :
    (∑ v, F v) = F (hub s) + (s : ℝ)*a + ((s : ℝ)+1)*b := by
  classical
  have different : Disjoint (leftVertices s) (rightVertices s) := by
    apply disjoint_left.mpr
    intro i inL inR
    have h := (mem_filter.mp inL).2.2
    have t := (mem_filter.mp inR).2
    omega
  let allSides := leftVertices s ∪ rightVertices s
  have notHub : hub s ∉ allSides := by simp [hub,allSides,leftVertices,rightVertices]
  have cover : insert (hub s) allSides = univ := by
    ext v
    simp only [allSides, mem_insert, mem_union, leftVertices, rightVertices,
      mem_filter, mem_univ, true_and, iff_true]
    by_cases h : v.val=0
    · exact .inl (Fin.ext h)
    · by_cases le : v.val ≤ s
      · exact .inr (.inl ⟨h,le⟩)
      · exact .inr (.inr (by omega))
  rw [← cover, sum_insert notHub, show allSides = leftVertices s ∪ rightVertices s by rfl,
    sum_union different]
  have first : (∑ v ∈ leftVertices s, F v) = (s : ℝ)*a := by
    rw [sum_congr rfl left, sum_const, left_card, nsmul_eq_mul]
  have second : (∑ v ∈ rightVertices s, F v) = ((s : ℝ)+1)*b := by
    rw [sum_congr rfl right, sum_const, right_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [first,second]
  ring

private theorem hub_degree (s : ℕ) : by
    classical exact (balancedTwoCliqueCone s).degree (hub s) = 2*s+1 := by
  classical
  let G := balancedTwoCliqueCone s
  have neighbors : G.neighborFinset (hub s) = univ.erase (hub s) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, mem_erase]
    change ((hub s) ≠ v ∧ (0 = 0 ∨ _)) ↔ _
    simp only [true_or, and_true, mem_univ, ne_comm]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  omega

private theorem left_degree {s : ℕ} {v : Vertex s} (mem : v ∈ leftVertices s) : by
    classical exact (balancedTwoCliqueCone s).degree v = s := by
  classical
  have ⟨nonzero,small⟩ := (mem_filter.mp mem).2
  have neighbors : (balancedTwoCliqueCone s).neighborFinset v =
      insert (hub s) ((leftVertices s).erase v) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [balancedTwoCliqueCone, nonzero, false_or, small, true_iff, mem_insert,
      mem_erase, leftVertices, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨ne, z | bound⟩
      · exact Or.inl (Fin.ext z)
      · by_cases h : w.val=0
        · exact Or.inl (Fin.ext h)
        · exact Or.inr ⟨ne.symm,h,bound⟩
    · rintro (rfl|⟨ne,_,bound⟩)
      · exact ⟨fun eq => nonzero (congrArg Fin.val eq), Or.inl rfl⟩
      · exact ⟨ne.symm, Or.inr bound⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors,
    card_insert_of_notMem (by simp [leftVertices,hub]), card_erase_of_mem mem, left_card]
  have pos : 0 < s := by omega
  omega

private theorem right_degree {s : ℕ} {v : Vertex s} (mem : v ∈ rightVertices s) : by
    classical exact (balancedTwoCliqueCone s).degree v = s+1 := by
  classical
  have large := (mem_filter.mp mem).2
  have nonzero : v.val ≠ 0 := by omega
  have neighbors : (balancedTwoCliqueCone s).neighborFinset v =
      insert (hub s) ((rightVertices s).erase v) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [balancedTwoCliqueCone, nonzero, false_or, not_le.mpr large, false_iff,
      not_le, mem_insert, mem_erase, rightVertices, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨ne, z | bound⟩
      · exact Or.inl (Fin.ext z)
      · exact Or.inr ⟨ne.symm,bound⟩
    · rintro (rfl|⟨ne,bound⟩)
      · exact ⟨fun eq => nonzero (congrArg Fin.val eq), Or.inl rfl⟩
      · exact ⟨ne.symm, Or.inr bound⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors,
    card_insert_of_notMem (by simp [rightVertices,hub]), card_erase_of_mem mem, right_card]
  omega

private noncomputable def sample {s : ℕ} (v : Vertex s) : ℝ :=
  if v.val=0 then 0 else if v.val ≤ s then (s : ℝ)+1 else -(s : ℝ)

private theorem sample_hub (s : ℕ) : sample (hub s) = 0 := by simp [sample,hub]

private theorem sample_left {s : ℕ} {v : Vertex s} (mem : v ∈ leftVertices s) :
    sample v = (s : ℝ)+1 := by
  have ⟨nonzero,small⟩ := (mem_filter.mp mem).2
  simp [sample,nonzero,small]

private theorem sample_right {s : ℕ} {v : Vertex s} (mem : v ∈ rightVertices s) :
    sample v = -(s : ℝ) := by
  have large := (mem_filter.mp mem).2
  have nonzero : v.val ≠ 0 := by omega
  simp [sample,nonzero,not_le.mpr large]

private theorem sample_energy (s : ℕ) :
    edgeEnergy (balancedTwoCliqueCone s) sample = (s : ℝ)*(s+1)*(2*s+1) := by
  classical
  let G := balancedTwoCliqueCone s
  let row i := ∑ j, if G.Adj i j then (sample i-sample j)^2 else 0
  have left_row (i : Vertex s) (member : i ∈ leftVertices s) : row i = ((s : ℝ)+1)^2 := by
    have ⟨nz, small⟩ := (mem_filter.mp member).2
    have eq (j : Vertex s) :
        (if G.Adj i j then (sample i-sample j)^2 else 0) =
          if j=hub s then ((s : ℝ)+1)^2 else 0 := by
      by_cases h : j=hub s
      · subst j
        have adj : G.Adj i (hub s) := ⟨fun q => nz (congrArg Fin.val q),.inr (.inl rfl)⟩
        simp [adj,sample_left member,sample_hub]
      · by_cases e : G.Adj i j
        · have nzj : j.val ≠ 0 := fun he => h (Fin.ext he)
          have bound : j.val ≤ s := by
            rcases e.2 with hi|hj|both
            · exact False.elim (nz hi)
            · exact False.elim (nzj hj)
            · exact both.mp small
          have sj : sample j = (s : ℝ)+1 := sample_left (mem_filter.mpr ⟨mem_univ _,nzj,bound⟩)
          simp [h,e,sample_left member,sj]
        · simp [h,e]
    simp only [row,eq,sum_ite_eq',mem_univ,ite_true]
  have right_row (i : Vertex s) (member : i ∈ rightVertices s) : row i = (s : ℝ)^2 := by
    have large := (mem_filter.mp member).2
    have nz : i.val ≠ 0 := by omega
    have eq (j : Vertex s) :
        (if G.Adj i j then (sample i-sample j)^2 else 0) =
          if j=hub s then (s : ℝ)^2 else 0 := by
      by_cases h : j=hub s
      · subst j
        have adj : G.Adj i (hub s) := ⟨fun q => nz (congrArg Fin.val q),.inr (.inl rfl)⟩
        simp [adj,sample_right member,sample_hub]
      · by_cases e : G.Adj i j
        · have nzj : j.val ≠ 0 := fun he => h (Fin.ext he)
          have bound : s < j.val := by
            rcases e.2 with hi|hj|both
            · exact False.elim (nz hi)
            · exact False.elim (nzj hj)
            · exact lt_of_not_ge (fun le => (not_le.mpr large) (both.mpr le))
          have sj : sample j = -(s : ℝ) := sample_right (mem_filter.mpr ⟨mem_univ _,bound⟩)
          simp [h,e,sample_right member,sj]
        · simp [h,e]
    simp only [row,eq,sum_ite_eq',mem_univ,ite_true]
  have middle_row : row (hub s) = (s : ℝ)*((s : ℝ)+1)^2+((s : ℝ)+1)*(s : ℝ)^2 := by
    let H j := if G.Adj (hub s) j then (sample (hub s)-sample j)^2 else 0
    have adj (j : Vertex s) (nz : j.val ≠ 0) : G.Adj (hub s) j :=
      ⟨fun q => nz (congrArg Fin.val q.symm),.inl rfl⟩
    have hL j (mem : j ∈ leftVertices s) : H j = ((s : ℝ)+1)^2 := by
      simp [H,adj j (mem_filter.mp mem).2.1,sample_left mem,sample_hub]
    have hR j (mem : j ∈ rightVertices s) : H j = (s : ℝ)^2 := by
      have large := (mem_filter.mp mem).2
      have nz : j.val ≠ 0 := by omega
      simp [H,adj j nz,sample_right mem,sample_hub]
    change (∑ j, H j) = _
    rw [sum_three_parts s H _ _ hL hR]
    simp [H]
  change (∑ i, row i)/2 = _
  rw [sum_three_parts s row _ _ left_row right_row, middle_row]
  ring

private theorem sample_metrics (s : ℕ) :
    by
      classical
      let G := balancedTwoCliqueCone s
      let w (i : Vertex s) : ℝ := G.degree i
      exact (∑ i, w i) = 2*((s : ℝ)+1)^2 ∧
        (∑ i, w i*sample i) = -(s : ℝ)*(s+1) ∧
        degreeNorm G sample = 2*(s : ℝ)^2*(s+1)^2 := by
  classical
  let G := balancedTwoCliqueCone s
  let w (i : Vertex s) : ℝ := G.degree i
  have left i (m : i ∈ leftVertices s) : w i = s := by simp [w,G,left_degree m]
  have right i (m : i ∈ rightVertices s) : w i = (s : ℝ)+1 := by simp [w,G,right_degree m]
  have mid : w (hub s) = 2*(s : ℝ)+1 := by simp [w,G,hub_degree]
  change (∑ i, w i) = _ ∧ (∑ i, w i*sample i) = _ ∧ (∑ i, w i*(sample i)^2) = _
  refine ⟨?_,?_,?_⟩
  · rw [sum_three_parts s w _ _ left right,mid]
    ring
  · rw [sum_three_parts s (fun i => w i*sample i) ((s : ℝ)*((s : ℝ)+1))
      (((s : ℝ)+1)*-(s : ℝ)) (fun i m => by rw [left i m,sample_left m])
      (fun i m => by rw [right i m,sample_right m]),sample_hub]
    ring
  · rw [sum_three_parts s (fun i => w i*(sample i)^2) ((s : ℝ)*((s : ℝ)+1)^2)
      (((s : ℝ)+1)*(-(s : ℝ))^2) (fun i m => by rw [left i m,sample_left m])
      (fun i m => by rw [right i m,sample_right m]),sample_hub]
    ring

theorem balanced_cone_at_most_threshold {s : ℕ} (hs : 1 ≤ s) :
    normalizedPair (balancedTwoCliqueCone s) ≤ threshold (2*(s : ℝ)+1) := by
  classical
  let G := balancedTwoCliqueCone s
  let w (i : Vertex s) : ℝ := G.degree i
  have sp : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have volume : (∑ i, w i) = 2*((s : ℝ)+1)^2 := (sample_metrics s).1
  have average : (∑ i, w i*sample i) = -(s : ℝ)*(s+1) := (sample_metrics s).2.1
  have moment : degreeNorm G sample = 2*(s : ℝ)^2*(s+1)^2 := (sample_metrics s).2.2
  let center : ℝ := -(s : ℝ)/(2*((s : ℝ)+1))
  let f (i : Vertex s) := sample i-center
  have centered : (∑ i, w i*f i) = 0 := by
    simp only [f,mul_sub,sum_sub_distrib,← sum_mul,average,volume]
    dsimp [center]
    field_simp
    ring
  have norm : degreeNorm G f = ((s : ℝ)^2*(2*(s : ℝ)+1)*(2*(s : ℝ)+3))/2 := by
    have eq (i : Vertex s) : w i*(f i)^2 =
        w i*(sample i)^2 - (2*center)*(w i*sample i) + w i*center^2 := by
      dsimp [f]
      ring
    change (∑ i, w i*(f i)^2) = _
    simp_rw [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
    change degreeNorm G sample - (2*center)*(∑ i, w i*sample i) + (∑ i,w i)*center^2 = _
    rw [moment,average,volume]
    dsimp [center]
    field_simp
    ring
  have norm_pos : 0 < degreeNorm G f := by rw [norm]; positivity
  have energy : edgeEnergy G f = (s : ℝ)*(s+1)*(2*s+1) :=
    (center_energy_eq G sample center).trans (sample_energy s)
  have ratio : edgeEnergy G f / degreeNorm G f = threshold (2*(s : ℝ)+1) := by
    rw [energy,norm]
    unfold threshold
    have d₁ : (s : ℝ)+1 ≠ 0 := by positivity
    have d₂ : 2*(s : ℝ)+1 ≠ 0 := by positivity
    have d₃ : 2*(s : ℝ)+3 ≠ 0 := by positivity
    field_simp [sp.ne',d₁,d₂,d₃]
    ring
  rw [candidate_pair_eq_gap]
  unfold normalizedGap
  rw [ite_eq_left (candidate_connected s)]
  rw [← ratio]
  apply csInf_le
  · use 0
    rintro _ ⟨g, _, hg, rfl⟩
    have positive : 0 < degreeNorm G g := hg
    change 0 ≤ edgeEnergy G g / degreeNorm G g
    apply div_nonneg _ positive.le
    unfold edgeEnergy
    positivity
  · exact ⟨f,centered,norm_pos,rfl⟩

theorem balanced_cone_strict_below_large_diameter {s : ℕ} (hs : 1 ≤ s)
    {G : SimpleGraph (Fin (2*s+2))} (connected : G.Connected) (complement : Gᶜ.Connected)
    {u v : Fin (2*s+2)} (long : 3 < G.dist u v) :
    normalizedPair (balancedTwoCliqueCone s) < normalizedPair G := by
  apply (balanced_cone_at_most_threshold hs).trans_lt
  have high := normalized_pair_large_diameter (show 4 ≤ 2*s+2 by omega) connected complement long
  have convertOrder : (((2*s+2 : ℕ) : ℝ)-1) = 2*(s : ℝ)+1 := by push_cast; ring
  rwa [convertOrder] at high

end Cone
