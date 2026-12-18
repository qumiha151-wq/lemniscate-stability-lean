import SolitonClassification.Turning.Angle

/-! # A rotating frame for the trigonometric estimates -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem short_range {f g : ℝ → ℝ} {u v M : ℝ}
    (d : ∀ t, HasDerivAt f (g t) t) (h : ∀ t, |g t| ≤ M) (uv : u ≤ v) :
    |f v-f u| ≤ M*(v-u) := by
  have a := rises (f:=fun t => M*t-f t) (g:=fun t => M*1-g t) uv
    (fun t => ((hasDerivAt_id' t).const_mul M).sub (d t)) (fun t _ => by linarith [(abs_le.mp (h t)).2])
  have b := rises (f:=fun t => M*t+f t) (g:=fun t => M*1+g t) uv
    (fun t => ((hasDerivAt_id' t).const_mul M).add (d t)) (fun t _ => by linarith [(abs_le.mp (h t)).1])
  rw [abs_le]
  constructor <;> linarith

theorem circle_range {f g : ℝ → ℝ} {M : ℝ}
    (p : Function.Periodic f tau) (d : ∀ t, HasDerivAt f (g t) t)
    (h : ∀ t, |g t| ≤ M) (u v : ℝ) :
    |f v-f u| ≤ M*π := by
  obtain ⟨t,⟨l,r⟩,e⟩ := p.exists_mem_Ico tp v (u-π)
  rw [e]
  unfold tau at r
  have m := (abs_nonneg _).trans (h 0)
  rcases le_total u t with i|i
  · exact (short_range d h i).trans (mul_le_mul_of_nonneg_left (by linarith) m)
  · rw [abs_sub_comm]
    exact (short_range d h i).trans (mul_le_mul_of_nonneg_left (by linarith) m)

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

/-- Test polynomials for a moving orthonormal frame.
Only elementary trigonometric identities enter their verification. -/
def px (t : ℝ) :=
  (-0.0000006)*co 0 t+(-0.7981449)*co 2 t+0.16988271*co 4 t+(-0.02742851)*co 6 t+
  0.003965*co 8 t+(-0.00051272)*co 10 t+0.00005956*co 12 t+(-0.00000647)*co 14 t+
  0.00000067*co 16 t

@[fun_prop] theorem px_c : Continuous px := by unfold px;fun_prop

theorem px_p : Function.Periodic px tau := by
  intro t;unfold px;simp only [co_p _ t]

def py (t : ℝ) :=
  (-1.08535646)*co 1 t+0.38777858*co 3 t+(-0.06966613)*co 5 t+0.01048231*co 7 t+
  (-0.00145643)*co 9 t+0.00017644*co 11 t+(-0.00001977)*co 13 t+0.00000209*co 15 t

@[fun_prop] theorem py_c : Continuous py := by unfold py;fun_prop

theorem py_p : Function.Periodic py tau := by
  intro t;unfold py;simp only [co_p _ t]

def vx (t : ℝ) :=
  1.5962898*si 2 t+(-0.67953084)*si 4 t+0.16457106*si 6 t+(-0.03172)*si 8 t+
  0.0051272*si 10 t+(-0.00071472)*si 12 t+0.00009058*si 14 t+(-0.00001072)*si 16 t

@[fun_prop] theorem vx_c : Continuous vx := by unfold vx;fun_prop

theorem vx_p : Function.Periodic vx tau := by
  intro t;unfold vx;simp only [si_p _ t]

def vy (t : ℝ) :=
  1.08535646*si 1 t+(-1.16333574)*si 3 t+0.34833065*si 5 t+(-0.07337617)*si 7 t+
  0.01310787*si 9 t+(-0.00194084)*si 11 t+0.00025701*si 13 t+(-0.00003135)*si 15 t

@[fun_prop] theorem vy_c : Continuous vy := by unfold vy;fun_prop

theorem vy_p : Function.Periodic vy tau := by
  intro t;unfold vy;simp only [si_p _ t]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem px_d (t : ℝ) : HasDerivAt px (vx t) t := by
  apply ((((((((((co_d 0 t).const_mul (-0.0000006)).add
    ((co_d 2 t).const_mul (-0.7981449))).add
    ((co_d 4 t).const_mul 0.16988271)).add
    ((co_d 6 t).const_mul (-0.02742851))).add
    ((co_d 8 t).const_mul 0.003965)).add
    ((co_d 10 t).const_mul (-0.00051272))).add
    ((co_d 12 t).const_mul 0.00005956)).add
    ((co_d 14 t).const_mul (-0.00000647))).add
    ((co_d 16 t).const_mul 0.00000067)).congr_deriv
  unfold vx;push_cast;ring

theorem py_d (t : ℝ) : HasDerivAt py (vy t) t := by
  apply (((((((((co_d 1 t).const_mul (-1.08535646)).add
    ((co_d 3 t).const_mul 0.38777858)).add
    ((co_d 5 t).const_mul (-0.06966613))).add
    ((co_d 7 t).const_mul 0.01048231)).add
    ((co_d 9 t).const_mul (-0.00145643))).add
    ((co_d 11 t).const_mul 0.00017644)).add
    ((co_d 13 t).const_mul (-0.00001977))).add
    ((co_d 15 t).const_mul 0.00000209)).congr_deriv
  unfold vy;push_cast;ring

theorem px_avg : av px = -0.0000006 := by
  unfold px; av_ring; norm_num

def rot (a t : ℝ) := px t * cos (ang t-a)+py t * sin (ang t-a)

def drot (a t : ℝ) :=
  (vx t+wave t*py t)*cos (ang t-a)+(vy t-wave t*px t)*sin (ang t-a)

theorem rot_p (a : ℝ) : Function.Periodic (rot a) tau := by
  intro t;unfold rot;rw [ang_p t,px_p t,py_p t]

theorem rot_d (a t : ℝ) : HasDerivAt (rot a) (drot a t) t := by
  have p := (ang_d t).sub_const a
  apply (((px_d t).mul p.cos).add ((py_d t).mul p.sin)).congr_deriv
  unfold drot
  ring

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.short_range
#print axioms ClosedSimilarity.Turning.circle_range
#print axioms ClosedSimilarity.Turning.px_p
#print axioms ClosedSimilarity.Turning.py_p
#print axioms ClosedSimilarity.Turning.px_d
#print axioms ClosedSimilarity.Turning.py_d
#print axioms ClosedSimilarity.Turning.px_avg
#print axioms ClosedSimilarity.Turning.rot_d
