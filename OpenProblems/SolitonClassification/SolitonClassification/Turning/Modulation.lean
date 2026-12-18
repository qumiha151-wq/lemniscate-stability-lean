import SolitonClassification.Turning.Bands

/-! # A weighted estimate and choice of origin -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

/-- Upper sideband under modulation by 2 cos(2t). -/
def side (x a b : ℝ) (t : ℝ) := x*co 3 t+a*co 4 t+b*si 4 t

@[fun_prop] theorem side_c (x a b : ℝ) : Continuous (side x a b) := by
  unfold side;fun_prop

theorem transfer (x a b : ℝ) : rms (side x a b) = rms (band x a b) := by
  apply (sq_eq_sq₀ (rn _) (rn _)).mp
  rw [band_r,rsq]
  unfold side
  simp only [sq]
  av_ring
  norm_num
  ring

theorem sideband (x a b t : ℝ) :
    2*co 2 t*band x a b t = x*co 1 t+a+side x a b t := by
  unfold band side
  have p := co_prod 2 1 t
  have q := co_prod 2 2 t
  have r := cs_prod 2 2 t
  norm_num [co_z,si_z] at p q r
  linear_combination 2*x*p + 2*a*q + 2*b*r

theorem side_square (x a b : ℝ) :
    av (fun t => co 2 t*(band x a b t)^2) = x^2/4 := by
  have i : (fun t => co 2 t*(band x a b t)^2) =
      fun t => (1/2)*(x*co 1 t+a+side x a b t)*band x a b t := by
    funext t;rw [←sideband];ring
  rw [i]
  unfold band side
  av_ring
  norm_num
  ring

theorem side_link {f : ℝ → ℝ} (x a b : ℝ) (cf : Continuous f)
    (z : av f=0) (l : orth f 1) :
    |av (fun t => f t*(2*co 2 t*band x a b t))| ≤ rms f*rms (band x a b) := by
  simp only [sideband]
  rw [←transfer]
  have p := r_cs cf (side_c x a b)
  simp (disch := fun_prop) only [mul_add,av_add,av_right,av_ms,l.1,z,zero_mul,mul_zero,zero_add]
  exact p

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

namespace Axial
variable {f g : ℝ → ℝ} (z : Axial f g)
include z

/-- The contribution from the second harmonic of the potential is
controlled by the high modes and a single coupling to the low modes. -/
theorem modulation : -(rms (high f)*rms (low f))-rms (high f)^2 ≤
    av (fun t => co 2 t*f t^2) := by
  have h := high_c z.cf
  have j := (abs_le.mp (side_link (firstC f) (secondC f) (secondS f)
    h z.h_mean z.h_one)).1
  have b : -(rms (high f)^2) ≤ av (fun t => co 2 t*high f t^2) := by
    rw [rsq,←av_neg]
    apply av_le (by fun_prop) (by fun_prop)
    intro t
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (co_b 2 t)).1 (sq_nonneg (high f t))]
  have i (t : ℝ) : co 2 t*f t^2 = co 2 t*low f t^2+
      high f t*(2*co 2 t*low f t)+co 2 t*high f t^2 := by
    unfold high;ring
  rw [av_eq i,av_add (by fun_prop) (by fun_prop),av_add (by fun_prop) (by fun_prop)]
  unfold low
  rw [side_square]
  linarith only [sq_nonneg (firstC f),b,j]

theorem potential {C : ℝ → ℝ} (c : Continuous C)
    (u : ∀ t, C t ≤ 0.21-0.8*co 2 t) :
    av (fun t => C t*f t^2) ≤
      0.21*rms f^2+0.8*rms (high f)*rms (low f)+0.8*rms (high f)^2 := by
  have p := z.cf
  have d (t : ℝ) : C t*f t^2 ≤ 0.21*f t^2-0.8*(co 2 t*f t^2) := by
    linarith only [mul_le_mul_of_nonneg_right (u t) (sq_nonneg (f t))]
  have i := av_le (f:=fun t => C t*f t^2)
    (g:=fun t => 0.21*f t^2-0.8*(co 2 t*f t^2)) (by fun_prop) (by fun_prop) d
  rw [av_sub (by fun_prop) (by fun_prop),av_sm,av_sm,←rsq] at i
  linarith only [i,z.modulation]

end Axial

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem align (u v : ℝ) :
    ∃ a : ℝ, v*cos a-u*sin a=0 ∧ u*cos a+v*sin a ≤ 0 := by
  let f (t : ℝ) := v*cos t-u*sin t
  have c : Continuous f := by unfold f;fun_prop
  have p : 0 ∈ f '' Icc 0 π := by
    rcases le_total v 0 with h|h
    · apply intermediate_value_Icc pi_pos.le c.continuousOn
      simp [f];exact h
    · apply intermediate_value_Icc' pi_pos.le c.continuousOn
      simp [f];exact h
  obtain ⟨a,_,ha⟩ := p
  change v*cos a-u*sin a=0 at ha
  rcases le_total (u*cos a+v*sin a) 0 with h|h
  · exact ⟨a,ha,h⟩
  refine ⟨a+π,?_⟩
  rw [sin_add_pi,cos_add_pi]
  constructor <;> linarith

theorem translate {f g : ℝ → ℝ} (pf : Function.Periodic f tau)
    (pg : Function.Periodic g tau) (a : ℝ) :
    av (fun t => f (t+a)*g t)=av (fun t => f t*g (t-a)) := by
  have h : Function.Periodic (fun t => f t*g (t-a)) tau := by
    intro t;dsimp only;rw [pf t,add_sub_right_comm,pg (t-a)]
  simpa only [add_sub_cancel_right] using av_shift h a

theorem phase {f : ℝ → ℝ} (pf : Function.Periodic f tau) (cf : Continuous f) :
    ∃ a : ℝ, av (fun t => f (t+a)*si 1 t) = 0 ∧ firstC (fun t => f (t+a)) ≤ 0 := by
  obtain ⟨a,h,i⟩ := align (av (fun t => f t*co 1 t)) (av (fun t => f t*si 1 t))
  refine ⟨a,?_⟩
  unfold firstC
  rw [translate pf (si_p 1),translate pf (co_p 1)]
  simp only [si_one,co_one,sin_sub,cos_sub] at *
  have r (t : ℝ) : f t*(sin t*cos a-cos t*sin a) =
      f t*sin t*cos a-f t*cos t*sin a := by ring
  have s (t : ℝ) : f t*(cos t*cos a+sin t*sin a) =
      f t*cos t*cos a+f t*sin t*sin a := by ring
  rw [av_eq r,av_eq s,av_sub (by fun_prop) (by fun_prop),av_add (by fun_prop) (by fun_prop)]
  simp only [av_ms]
  exact ⟨h,by linarith only [i]⟩

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.transfer
#print axioms ClosedSimilarity.Turning.sideband
#print axioms ClosedSimilarity.Turning.side_square
#print axioms ClosedSimilarity.Turning.side_link
#print axioms ClosedSimilarity.Turning.Axial.modulation
#print axioms ClosedSimilarity.Turning.Axial.potential
#print axioms ClosedSimilarity.Turning.align
#print axioms ClosedSimilarity.Turning.phase
