import Mathlib

namespace Cone

noncomputable def gapBound (N x : ℝ) : ℝ := 2*x/(N-1+x)

noncomputable def threshold (N : ℝ) : ℝ := 2*(N+1)/((N-1)*(N+2))

theorem gap_mono {N x y : ℝ} (hN : 1 < N) (hx : 0 ≤ x) (hxy : x ≤ y) :
    gapBound N x ≤ gapBound N y := by
  unfold gapBound
  rw [div_le_div_iff₀ (by linarith : 0 < N-1+x) (by linarith : 0 < N-1+y)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ N-1 by linarith)]

theorem gap_sum_lower {N t x y : ℝ} (hN : 1 < N) (ht : 0 ≤ t) (ht₁ : t ≤ 1/2)
    (hx : t ≤ x) (hy : t ≤ y) (hs : 1 ≤ x+y) :
    gapBound N t + gapBound N (1-t) ≤ gapBound N x + gapBound N y := by
  let p := min x (1-t)
  have hp : t ≤ p := le_min hx (by linarith)
  have hpt : p ≤ 1-t := min_le_right _ _
  have hpx : p ≤ x := min_le_left _ _
  have hpy : 1-p ≤ y := by
    dsimp [p]
    by_cases h : x ≤ 1-t
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right (le_of_not_ge h)]
      linarith
  have p0 : 0 < N-1+p := by linarith
  have p1 : 0 < N-p := by linarith
  have t0 : 0 < N-1+t := by linarith
  have t1 : 0 < N-t := by linarith
  have diff : gapBound N p + gapBound N (1-p) -
      (gapBound N t + gapBound N (1-t)) =
      2*(N-1)*(2*N-1)*(p-t)*(1-t-p)/((N-1+p)*(N-p)*(N-1+t)*(N-t)) := by
    unfold gapBound
    have a : N-1+(1-p) = N-p := by ring
    have b : N-1+(1-t) = N-t := by ring
    rw [a,b]
    field_simp [p0.ne',p1.ne',t0.ne',t1.ne']
    ring
  have dnon : 0 ≤ 2*(N-1)*(2*N-1)*(p-t)*(1-t-p)/
      ((N-1+p)*(N-p)*(N-1+t)*(N-t)) := by
    have h1 : 0 ≤ p-t := by linarith
    have h2 : 0 ≤ 1-t-p := by linarith
    have h3 : 0 ≤ N-1 := by linarith
    have h4 : 0 ≤ 2*N-1 := by linarith
    positivity
  calc
    _ ≤ gapBound N p + gapBound N (1-p) := by linarith
    _ ≤ _ := add_le_add (gap_mono hN (ht.trans hp) hpx)
      (gap_mono hN (by linarith) hpy)

theorem large_diameter_excess {N : ℝ} (hN : 3 ≤ N) :
    threshold N < 2/N + gapBound N (4/(N*(N+1))) := by
  have n : 0 < N := by linarith
  have a : 0 < N-1 := by linarith
  have b : 0 < N+1 := by linarith
  have c : 0 < N+2 := by linarith
  have e : 0 < N^3-N+4 := by nlinarith [mul_pos a (show 0 < N*(N+1) by positivity)]
  have eN : 0 < 4-N+N^3 := by linarith only [e]
  have norm : gapBound N (4/(N*(N+1))) = 8/(N^3-N+4) := by
    unfold gapBound
    field_simp [n.ne',b.ne',e.ne']
    ring_nf
    field_simp [eN.ne']
    ring
  have diff : 2/N + gapBound N (4/(N*(N+1))) - threshold N =
      4*(N+1)*(N^2+N-4)/((N-1)*N*(N+2)*(N^3-N+4)) := by
    rw [norm]
    unfold threshold
    field_simp [n.ne',a.ne',b.ne',c.ne',e.ne']
    ring_nf
    field_simp [eN.ne']
    ring
  have f : 0 < N^2+N-4 := by nlinarith [sq_nonneg (N-3)]
  have pos : 0 < 4*(N+1)*(N^2+N-4)/((N-1)*N*(N+2)*(N^3-N+4)) := by positivity
  linarith

theorem small_diameter_excess {N : ℝ} (hN : 5 ≤ N) :
    threshold N < gapBound N (4/(3*(N+1))) + gapBound N (1-4/(3*(N+1))) := by
  let t := N-5
  have h : 0 ≤ t := by dsimp [t]; linarith
  have ht : N = t+5 := by dsimp [t]; ring
  rw [ht]
  have a : 0 < t+4 := by positivity
  have b : 0 < t+6 := by positivity
  have c : 0 < t+7 := by positivity
  have d : 0 < 3*t^2+30*t+76 := by positivity
  have e : 0 < 3*t^2+33*t+86 := by positivity
  have f₀ : gapBound (t+5) (4/(3*(t+5+1))) = 8/(3*t^2+30*t+76) := by
    unfold gapBound
    rw [show t+5+1=t+6 by ring]
    field_simp [b.ne',d.ne']
    ring_nf
    field_simp
    ring
  have f₁ : gapBound (t+5) (1-4/(3*(t+5+1))) = 2*(3*t+14)/(3*t^2+33*t+86) := by
    unfold gapBound
    rw [show t+5+1=t+6 by ring]
    field_simp [b.ne',e.ne']
    ring_nf
    field_simp
    ring
  have diff :
      gapBound (t+5) (4/(3*(t+5+1))) + gapBound (t+5) (1-4/(3*(t+5+1))) -
          threshold (t+5) =
      4*(3*t^3+38*t^2+132*t+104)/((t+4)*(t+7)*(3*t^2+30*t+76)*(3*t^2+33*t+86)) := by
    rw [f₀,f₁]
    unfold threshold
    rw [show t+5-1=t+4 by ring, show t+5+2=t+7 by ring]
    field_simp [a.ne',c.ne',d.ne',e.ne']
    ring
  have pos : 0 < 4*(3*t^3+38*t^2+132*t+104)/
      ((t+4)*(t+7)*(3*t^2+30*t+76)*(3*t^2+33*t+86)) := by positivity
  linarith

theorem smallest_order_gap :
    (152 : ℝ)/197 < gapBound 3 (4/(3*(3+1))) + gapBound 3 (1-4/(3*(3+1))) := by
  norm_num [gapBound]

theorem non_cone_excess {N : ℝ} (hN : 3 ≤ N) :
    threshold N < gapBound N 2 := by
  have hn1 : 0 < N-1 := by linarith
  unfold threshold gapBound
  rw [show N-1+2=N+1 by ring]
  rw [div_lt_div_iff₀ (by positivity : 0 < (N-1)*(N+2)) (by positivity : 0 < N+1)]
  nlinarith [sq_nonneg (N-3)]

theorem two_block_cauchy {e w t z m : ℝ} (he : 0 < e) (hw : 0 < w) (ht : t^2 ≤ e*m) :
    (t+z)^2 ≤ (e+w)*(m+z^2/w) := by
  have split :
      (e+w)*(t^2/e+z^2/w)-(t+z)^2 = (w*t-e*z)^2/(e*w) := by
    field_simp [he.ne',hw.ne']
    ring
  have non : 0 ≤ (w*t-e*z)^2/(e*w) := by positivity
  have htt : t^2/e ≤ m := (div_le_iff₀ he).mpr (by simpa only [mul_comm] using ht)
  calc
    _ ≤ (e+w)*(t^2/e+z^2/w) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add htt le_rfl) (by positivity)

theorem wrong_pair_impossible {N a b t m : ℝ} (hN : 3 ≤ N)
    (ha : 0 < a) (hb : 0 < b) (hm : m+a^2+b^2=1)
    (hrest : t^2 ≤ (N-2)*m)
    (hwrong : N-2/(N+1)+4*a*b ≤ (t+a+b)^2) : False := by
  let δ := 2/(N+1)
  have n : 0 < N := by linarith
  have bN : 0 < N+1 := by positivity
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 1/2 := (div_le_iff₀ bN).mpr (by linarith)
  have hw : 0 < 2-δ := by linarith
  have he : 0 < N-2 := by linarith
  have up := two_block_cauchy he hw (z := a+b) hrest
  rw [show N-2+(2-δ)=N-δ by ring] at up
  have upper : (t+a+b)^2 ≤ (N-δ)*(m+(a+b)^2/(2-δ)) := by
    simpa only [add_assoc] using up
  have id : δ/(2*(2-δ))=1/(2*N) := by
    dsimp [δ]
    field_simp [n.ne', bN.ne']
    ring
  have coeff₁ : 0 < 1-(N-δ)*δ/(2*(2-δ)) := by
    rw [mul_div_assoc, id, mul_one_div]
    have h := (div_lt_iff₀ (show 0 < 2*N by positivity)).mpr (show N-δ < 1*(2*N) by linarith)
    linarith
  have coeff₂ : 0 ≤ (N-δ)/2-1 := by linarith
  have hpos : 0 < (1-(N-δ)*δ/(2*(2-δ)))*(a+b)^2 + ((N-δ)/2-1)*(a-b)^2 := by positivity
  have expand : N-δ+4*a*b-(N-δ)*(m+(a+b)^2/(2-δ)) =
      (1-(N-δ)*δ/(2*(2-δ)))*(a+b)^2 + ((N-δ)/2-1)*(a-b)^2 := by
    rw [show m=1-a^2-b^2 by linarith only [hm]]
    field_simp [hw.ne']
    ring
  change N-δ+4*a*b ≤ _ at hwrong
  linarith

end Cone
