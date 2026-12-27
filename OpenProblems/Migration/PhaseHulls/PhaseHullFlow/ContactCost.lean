import PhaseHullFlow.WeakComparison

/-! # Logarithmic oscillation at a supporting line -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

def room (k ε x : ℝ) := k+ε-x
def costLog (k ε x : ℝ) := -Real.log (room k ε x)
def probe (k ε x : ℝ) := (room k ε x)⁻¹

theorem room_ge (h : x≤k) : ε≤room k ε x := by unfold room;linarith
theorem room_pos (p : 0<ε) (h : x≤k) : 0<room k ε x := p.trans_le (room_ge h)

theorem log_support (p : 0<ε) (h : x≤k) (i : y≤k) :
    probe k ε x*(y-x)≤costLog k ε y-costLog k ε x := by
  have a := room_pos p h
  have b := room_pos p i
  have m := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at m
  have t : room k ε y / room k ε x - 1= -probe k ε x*(y-x) := by
    unfold probe
    field_simp
    unfold room
    ring
  rw [t] at m
  unfold costLog
  linarith only [m]

theorem log_dist (p : 0<ε) (h : x≤k) (i : y≤k) :
    costLog k ε x-costLog k ε y≤|x-y|/ε := by
  have a := log_support p h i
  have b : probe k ε x*(x-y)≤|x-y|/ε := by
    rw [probe,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (room_pos p h).le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) p (room_ge h))
  linarith only [a,b]

theorem log_ac (p : 0<ε) (i : AbsolutelyContinuousOnInterval f 0 P)
    (h : ∀ x∈uIcc 0 P,f x≤k) :
    AbsolutelyContinuousOnInterval (fun x => costLog k ε (f x)) 0 P := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro t d
  obtain ⟨δ,m,l⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp i (t*ε) (by positivity)
  refine ⟨δ,m,fun E j r => ?_⟩
  apply lt_of_le_of_lt _ ((div_lt_iff₀ p).mpr (l E j r))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro n w
  obtain ⟨x,y⟩ := j.1 n w
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  constructor
  · have b := log_dist p (h _ y) (h _ x)
    rw [abs_sub_comm] at b
    linarith only [b]
  exact log_dist p (h _ x) (h _ y)

theorem probe_ac (p : 0<ε) (i : AbsolutelyContinuousOnInterval f 0 P)
    (h : ∀ x∈uIcc 0 P,f x≤k) :
    AbsolutelyContinuousOnInterval (fun x => probe k ε (f x)) 0 P := by
  refine inverse_ac ?_ p (fun _ l => room_ge (h _ l))
  apply ac_of_control i
  intro x y
  rw [Real.dist_eq,Real.dist_eq,room,room,sub_sub_sub_cancel_left,abs_sub_comm]
  linarith [abs_nonneg (f x-f y)]

end

/-! ## Oscillation controlled by the squared slope -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

theorem slope_square (p : 0<P) (i : AbsolutelyContinuousOnInterval f 0 P)
    (j : ∀ᵐ x,x∈uIoc 0 P → deriv f x=g x) (l : Sq P g)
    (u : x∈Icc 0 P) (v : y∈Icc 0 P) (r : x≤y) :
    (f y-f x)^2 ≤ P*normSq P g := by
  have b : uIcc x y⊆uIcc 0 P := by rw [uIcc_of_le p.le];exact uIcc_subset_Icc u v
  have m : (∫ s in x..y,g s)=f y-f x := by
    rw [←(i.mono b).integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae (by
      filter_upwards [j] with s h t;exact (h (uIoc_subset_uIoc_of_uIcc_subset_uIcc b t)).symm)
  have w : (∫ s in x..y,2*(f y-f x)*g s) ≤
      ∫ s in x..y,P*g s^2+(f y-f x)^2/P := by
    apply intervalIntegral.integral_mono_on r ((l.1.mono_set b).const_mul _)
      (((l.2.mono_set b).const_mul _).add intervalIntegrable_const)
    intro s _
    field_simp
    nlinarith only [sq_nonneg (P*g s-(f y-f x))]
  rw [intervalIntegral.integral_const_mul,m,
    intervalIntegral.integral_add ((l.2.mono_set b).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at w
  have g₁ := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval u.1 r v.2
    (Eventually.of_forall (fun _ => sq_nonneg _)) l.2) p.le
  have g₂ := mul_le_mul_of_nonneg_right (show y-x≤P by linarith only [u.1,v.2])
    (show 0≤(f y-f x)^2/P by positivity)
  rw [mul_div_cancel₀ _ p.ne'] at g₂
  unfold normSq
  linarith only [g₁,g₂,w]

theorem span_square (p : 0<P) (i : AbsolutelyContinuousOnInterval f 0 P)
    (j : ∀ᵐ x,x∈uIoc 0 P → deriv f x=g x) (l : Sq P g)
    (u : x∈Icc 0 P) (v : y∈Icc 0 P) :
    (f y-f x)^2 ≤ P*normSq P g := by
  rcases le_total x y with r|r
  · exact slope_square p i j l u v r
  rw [sub_sq_comm]
  exact slope_square p i j l v u r

end

/-! ## Each contact forces a logarithmic oscillation -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

def riseLog (k ε : ℝ) (f g : ℝ → ℝ) := fun x => probe k ε (f x)*g x

theorem log_chain (p : 0<ε) (a : ∀ x∈uIcc 0 P,f x≤k)
    (i : AbsolutelyContinuousOnInterval f 0 P)
    (j : ∀ᵐ x,x∈uIoc 0 P → deriv f x=g x) :
    ∀ᵐ x,x∈uIoc 0 P → deriv (fun x => costLog k ε (f x)) x=riseLog k ε f g x := by
  filter_upwards [i.ae_differentiableAt,j] with x b m z
  have y := uIoc_subset_uIcc z
  have l := (((b y).hasDerivAt.const_sub (k+ε)).log (room_pos p (a x y)).ne').fun_neg
  unfold costLog room
  rw [l.deriv,m z]
  unfold riseLog probe room
  ring

theorem rise_sq (p : 0<ε) (a : ∀ x∈uIcc 0 P,f x≤k)
    (i : AbsolutelyContinuousOnInterval f 0 P) (b : AbsolutelyContinuousOnInterval g 0 P) :
    Sq P (riseLog k ε f g) :=
  Sq.of_cont ((probe_ac p i a).continuousOn.mul b.continuousOn)

theorem log_square (z : 0<P) (p : 0<ε) (a : ∀ x∈uIcc 0 P,f x≤k)
    (i : AbsolutelyContinuousOnInterval f 0 P) (b : AbsolutelyContinuousOnInterval g 0 P)
    (j : ∀ᵐ x,x∈uIoc 0 P → deriv f x=g x)
    (u : x∈Icc 0 P) (v : y∈Icc 0 P) (e : f y=k) (w : f x≤k-d)
    (m : 0≤Real.log d-Real.log ε) (h : 0<d) :
    (Real.log d-Real.log ε)^2≤P*normSq P (riseLog k ε f g) := by
  have l := span_square z (log_ac p i a) (log_chain p a i j) (rise_sq p a i b) u v
  apply le_trans _ l
  apply pow_le_pow_left₀ m
  simp only [costLog,room,e,add_sub_cancel_left]
  linarith only [Real.log_le_log h (show d≤k+ε-f x by linarith only [p,w])]

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.log_support
#print axioms MigrationGeometry.PhaseHulls.log_ac
#print axioms MigrationGeometry.PhaseHulls.probe_ac
#print axioms MigrationGeometry.PhaseHulls.span_square
#print axioms MigrationGeometry.PhaseHulls.log_square
