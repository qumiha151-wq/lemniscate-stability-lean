import SolitonClassification.Contact.Midpoint
import SolitonClassification.Contact.Rotation

/-! Uniform estimates for the stress and the two components of the similarity field. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

variable {D : ℝ} {m : Marked}

theorem stress_swing (h : m.Anchored) (d : m.Peak D) (s t : ℝ) :
    m.loadSq s-m.loadSq t ≤ D*m.curve.period^2/4 := by
  let L := m.curve.period
  have l : 0<L := m.curve.period_pos
  have u := zero_le_one.trans d.one
  have i (x : ℝ) : |2*L*m.curve.v x*m.across x| ≤
      2*D*item m (-2) x+D*L^2/2 := by
    simp only [abs_mul,abs_of_pos l,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*L*D*|m.across x| := by gcongr;exact d.v x
      _ ≤ D*(4*m.across x^2+L^2/4) := by
        rw [show 2*L*D*|m.across x|=D*(2*L*|m.across x|) by ring]
        apply mul_le_mul_of_nonneg_left _ u
        have a := sq_nonneg (L-4*|m.across x|)
        rw [sub_sq,mul_pow,sq_abs] at a
        linarith only [a,mul_nonneg l.le (abs_nonneg (m.across x))]
      _ ≤ _ := by
        unfold L
        linarith only [mul_le_mul_of_nonneg_left (w_budget m x) u]
  have r := round_trip (A:=D*L^2/2) l
    (f:=fun x => 2*D*fund m (-2) x+L*m.loadSq x)
    (g:=fun x => 2*D*fund m (-2) x-L*m.loadSq x)
    (fun x => by simp only [show L=m.curve.period by rfl,fund_period m (-2) x,m.load_period x])
    (fun x => by simp only [show L=m.curve.period by rfl,fund_period m (-2) x,m.load_period x])
    (fun x => ((fund_rate h (-2) x).const_mul (2*D)).add ((m.load_rate x).const_mul L))
    (fun x => ((fund_rate h (-2) x).const_mul (2*D)).sub ((m.load_rate x).const_mul L))
    (fun x => by linarith only [(abs_le.mp (i x)).2])
    (fun x => by linarith only [(abs_le.mp (i x)).1]) s t
  apply le_of_mul_le_mul_left _ l
  unfold L at *
  linarith only [r]

theorem peak_bound (h : m.Anchored) (d : m.Peak D) :
    D≤7/16*m.curve.period^2 := by
  obtain ⟨s,a⟩ := d.max
  obtain ⟨t,b⟩ := low_point h d
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le d.one)
  linarith only [a,b,stress_swing h d s t]

theorem bending_bound (h : m.Anchored) (s : ℝ) :
    m.curve.k s^2 ≤ 7/8*m.curve.period^2 ∧ |m.curve.v s| ≤ 7/16*m.curve.period^2 := by
  obtain ⟨D,d⟩ := m.peak_exists
  have x := peak_bound h d
  exact ⟨by linarith only [x,d.k s],(d.v s).trans x⟩

theorem k_cap (h : m.Anchored) (s : ℝ) : |m.curve.k s|≤m.curve.period := by
  nlinarith only [(bending_bound h s).1,m.curve.period_pos,sq_abs (m.curve.k s),abs_nonneg (m.curve.k s)]

end

section

variable {m : Marked} {r K M : ℝ}

/-- A centering value of curvature is free.  Taking the midpoint of
the curvature range bounds the angular speed by length times the
curvature oscillation divided by sixteen. -/
theorem spin (h : m.Anchored) (w : m.Reduced) (k : 0<K)
    (v : ∀ s, |m.curve.k s-r|≤K) : 8*|m.rot|≤K*m.curve.period := by
  have l := m.curve.period_pos
  by_cases f : m.FlatBend
  · rw [w f,abs_zero,mul_zero]
    exact (mul_pos k l).le
  have c := continuous_iff_continuousAt.mpr fun t => (radius_rate h t).continuousAt
  obtain ⟨s,high⟩ := cycle_top l (radius_period m) c
  obtain ⟨t,low⟩ := cycle_top l (f:=fun x => -radius m x)
    (fun x => by simp only [radius_period m x]) c.neg
  have a : radius m t<radius m s := by
    by_contra! a
    exact f (radius_flat h fun x => by linarith only [low x,low 0,high x,high 0,a])
  let d := (radius m s+radius m t)/2
  let H := (radius m s-radius m t)/2
  have p : 0<H := half_pos (sub_pos.mpr a)
  have i (x : ℝ) : |radius m x-d|≤H := by
    rw [abs_le]
    unfold d H
    constructor <;> linarith only [high x,low x]
  have y := round_trip (A:=K^2*H^2/4) l
    (gauge_period m d r K H |m.rot|) (gauge_period m d r K H (-|m.rot|))
    (gauge_rate h d r K H |m.rot|) (gauge_rate h d r K H (-|m.rot|))
    (fun x => wedge (i x) (v x) (abs_abs _))
    (fun x => wedge (i x) (v x) (by rw [abs_neg,abs_abs])) s t
  simp only [gauge,shape,show radius m s-d=H by unfold d H;ring,
    show radius m t-d= -H by unfold d H;ring,abs_neg,abs_of_pos p] at y
  apply le_of_mul_le_mul_left _ (show 0<K*H^2 by positivity)
  linarith only [y]

theorem pitch (h : m.Anchored) (w : m.Reduced) : |m.rot|≤m.curve.period^2/8 := by
  have v := spin (r:=0) h w m.curve.period_pos (fun s => by rw [sub_zero]; exact k_cap h s)
  linarith only [v]

theorem drift_span (h : m.Anchored) (s t : ℝ) :
    m.along s-m.along t≤m.curve.period^3/8 := by
  have r := round_trip (A:=m.curve.period^2/8) m.curve.period_pos
    (f:=fun x => credit m x/2+m.along x)
    (g:=fun x => credit m x/2)
    (fun x => by simp only [credit_period m x,m.along_period x])
    (fun x => by simp only [credit_period m x])
    (fun x => ((credit_rate h x).div_const 2).add (m.along_rate x))
    (fun x => (credit_rate h x).div_const 2)
    (fun x => by rw [h.scale];linarith only [lower m x,sq_nonneg (m.curve.k x+m.across x)])
    (fun x => by linarith only [lower m x,sq_nonneg (m.curve.k x),sq_nonneg (m.across x)]) s t
  linarith only [r]

theorem one_side (h : m.Anchored) (w : m.Reduced) (s d : ℝ) (a : |d|=1) :
    d*m.along s≤m.curve.period^3/4 := by
  let L := m.curve.period
  have p : 0<L := m.curve.period_pos
  have g : Function.Periodic
      (fun t => (1+m.rot^2)*radius m t+d*(L/4)*credit m t) m.curve.period :=
    fun t => by simp only [radius_period m t,credit_period m t]
  obtain ⟨t,e⟩ := cycle_zero m.curve.period_pos g
    (fun t => ((radius_rate h t).const_mul _).add ((credit_rate h t).const_mul _))
  rw [radial,mul_div_cancel₀ _ (by positivity : (1:ℝ)+m.rot^2≠0)] at e
  have f : d*m.along t+m.rot*(d*m.across t)+L/4*pay m t=0 := by
    have j : d^2=1 := by rw [←sq_abs,a,one_pow]
    linear_combination d * e - (L/4*pay m t) * j
  have b : |m.rot*(d*m.across t)|≤L^2/8*|m.across t| := by
    rw [abs_mul,abs_mul,a,one_mul]
    exact mul_le_mul_of_nonneg_right (pitch h w) (abs_nonneg _)
  have i := mul_le_mul_of_nonneg_left (lower m t) p.le
  have j := mul_le_mul_of_nonneg_left (sq_nonneg (L-4*|m.across t|)) p.le
  rw [sub_sq,mul_pow,sq_abs] at j
  have v : |d*(m.along s-m.along t)|≤m.curve.period^3/8 := by
    rw [abs_mul,a,one_mul,abs_le]
    exact ⟨by linarith only [drift_span h t s],drift_span h s t⟩
  unfold L at *
  linarith only [f,(abs_le.mp b).1,i,j,mul_nonneg p.le (sq_nonneg (m.curve.k t)),
    (abs_le.mp v).2,pow_pos p 3]

theorem along (h : m.Anchored) (w : m.Reduced) (s : ℝ) :
    |m.along s|≤m.curve.period^3/4 := by
  rw [abs_le]
  constructor
  · linarith only [one_side h w s (-1) (by norm_num)]
  · simpa using one_side h w s 1 (by norm_num)

end

section

variable {m : Marked}

theorem rate (h : m.Anchored) (w : m.Reduced) (s : ℝ) :
    |m.rot-m.curve.k s*m.along s|≤m.curve.period^4 := by
  have l := m.curve.period_pos
  have v := length_sq h
  apply (abs_sub _ _).trans
  rw [abs_mul]
  linarith only [pitch h w,mul_le_mul (k_cap h s) (along h w s) (abs_nonneg _) l.le,
    mul_le_mul_of_nonneg_left v (sq_nonneg m.curve.period),sq_nonneg m.curve.period]

theorem range_cube (h : m.Anchored) (w : m.Reduced) (s t : ℝ) :
    m.across s^3-m.across t^3 ≤ 3/4*m.curve.period^7 := by
  let B := 3*m.curve.period^4
  have b : 0≤B := by unfold B;positivity
  have r := round_trip (A:=B*(m.curve.period^2/4)) m.curve.period_pos
    (f:=fun x => B*credit m x+m.across x^3)
    (g:=fun x => B*credit m x)
    (fun x => by simp only [credit_period m x,m.across_period x])
    (fun x => by simp only [credit_period m x])
    (fun x => ((credit_rate h x).const_mul B).add ((m.across_rate x).pow 3))
    (fun x => (credit_rate h x).const_mul B)
    (fun x => by
      have p := mul_le_mul_of_nonneg_left (lower m x) b
      have v := mul_le_mul_of_nonneg_right (abs_le.mp (rate h w x)).1 (sq_nonneg (m.across x))
      have i := mul_nonneg b (sq_nonneg (m.curve.k x))
      norm_num
      unfold B at *
      linarith only [p,v,i])
    (fun x => by
      linarith only [mul_le_mul_of_nonneg_left (lower m x) b,
        mul_nonneg b (sq_nonneg (m.curve.k x)),mul_nonneg b (sq_nonneg (m.across x))]) s t
  unfold B at r
  linarith only [r]

theorem across (h : m.Anchored) (w : m.Reduced) (s : ℝ) :
    |m.across s|≤m.curve.period^3 := by
  have l := m.curve.period_pos
  have j := length_sq h
  have a : 1≤m.curve.period := by nlinarith
  obtain ⟨t,e⟩ := cycle_zero l (credit_period m) (credit_rate h)
  have i : |m.across t|≤m.curve.period/2 := by
    nlinarith only [e,lower m t,l,sq_abs (m.across t),sq_nonneg (m.curve.k t)]
  have r := pow_le_pow_left₀ (abs_nonneg _) i 3
  rw [←abs_pow,abs_le] at r
  have u := pow_le_pow_right₀ a (by decide : (3:ℕ)≤7)
  have v := pow_le_pow_right₀ a (by decide : (7:ℕ)≤9)
  have z : |m.across s|^3≤(m.curve.period^3)^3 := by
    rw [←abs_pow,abs_le]
    constructor <;> linarith only [u,v,r.1,r.2,range_cube h w s t,range_cube h w t s,pow_pos l 7]
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (by positivity) z

theorem load (h : m.Anchored) (s : ℝ) :
    1+m.loadSq s≤(7/16*m.curve.period^2)^2 := by
  obtain ⟨D,d⟩ := m.peak_exists
  obtain ⟨t,b⟩ := low_point h d
  have r := mul_le_mul_of_nonneg_right (peak_bound h d) (sq_nonneg m.curve.period)
  linarith only [r,b,stress_swing h d s t]

end

end ClosedSimilarity.ShapeMoments.Contact
