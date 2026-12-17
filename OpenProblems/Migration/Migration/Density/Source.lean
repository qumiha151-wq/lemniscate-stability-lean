import Migration.Density.Transport

/-! Resolved turns from the three original data. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Phase
open Real Transport
variable (o : Phase)

/-- The size assumptions on the three ORIGINAL data. -/
structure Data (μ N : ℝ) : Prop where
  pm : 0<μ
  pn : 0≤N
  hz : o.om.re=1/2
  m : μ^2=1+|o.om.im|
  py : Function.Periodic o.y (2*π)
  pz : Function.Periodic o.z (2*π)
  pb : Function.Periodic o.b (2*π)
  pi : Function.Periodic o.I (2*π)
  G : ∀ x, ‖o.G x‖≤N*(μ+1/(|sin x|+o.d))
  P : ∀ x, ‖o.P x‖≤N*(|sin x|+o.d)
  J : ∀ x, ‖o.J x‖≤N*rad μ o.d x

variable {o} {μ N : ℝ}

theorem Data.g_mul (s : o.Data μ N) {a x : ℝ} (pa : 0≤a) (ha : a≤|sin x|+o.d) :
    a*‖o.G x‖ ≤ N*(1+μ*a) := by
  have h := o.pos
  have p : 0 < |sin x|+o.d := by positivity
  have e : a*(1/(|sin x|+o.d)) ≤ 1 := by
    rw [one_div,←div_eq_mul_inv,div_le_iff₀ p,one_mul]
    exact ha
  linarith [mul_le_mul_of_nonneg_left e s.pn,mul_le_mul_of_nonneg_left (s.G x) pa]

theorem Data.aux (s : o.Data μ N) (x : ℝ) :
    ‖(o.d:ℂ)*co x*o.G x+o.J x‖+μ*‖o.P x‖ ≤ 3*N*rad μ o.d x := by
  have e := s.g_mul o.pos.le (le_add_of_nonneg_left (abs_nonneg (sin x)))
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_mul,norm_mul,co,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos o.pos]
  have h := s.J x
  unfold rad at h ⊢
  linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x)
    (mul_nonneg o.pos.le (norm_nonneg (o.G x))),
    mul_le_mul_of_nonneg_left (s.P x) s.pm.le,s.pn,
    mul_nonneg (mul_nonneg s.pn s.pm.le) (abs_nonneg (sin x))]

theorem Data.transport (s : o.Data μ N) (x : ℝ) :
    μ*‖o.R x‖≤72*N*rad μ o.d x ∧ ‖o.om*o.p x‖≤72*N*rad μ o.d x := by
  have pp : Function.Periodic o.p (2*π) := fun q => by
    simp only [p,s.py q,s.pi q,si,co,Real.sin_periodic q,Real.cos_periodic q]
  have pr : Function.Periodic o.R (2*π) := fun q => by
    simp only [R,s.py q,s.pz q,s.pb q,wm,si,co,Real.sin_periodic q,Real.cos_periodic q]
  have e := pair s.pm o.pos.le (show 0≤3*N from mul_nonneg (by norm_num) s.pn)
    s.hz s.m pp pr o.dp (fun q => by
      simpa only [sub_add_eq_sub_sub] using o.dR q) s.aux x
  rw [show (24:ℝ)*(3*N)=72*N by ring] at e
  exact e
end Phase

end

section

namespace Phase
open Real Transport
variable {o : Phase} {μ t N : ℝ}

theorem Data.sine (s : o.Data μ N) (x : ℝ) :
    ‖si x*o.G x‖ ≤ N*(1+μ*|sin x|) := by
  rw [norm_mul,si,Complex.norm_real,Real.norm_eq_abs]
  exact s.g_mul (abs_nonneg _) (le_add_of_nonneg_right o.pos.le)

theorem Data.flux (s : o.Data μ N) (ht : 1≤t) (hd : 1≤t*(μ*o.d)^2) (x : ℝ) :
    ‖2*o.d*o.R x/wm o.d x‖ ≤ 144*(1+t)*N*(1+μ*|sin x|) := by
  have pp := mul_pos s.pm o.pos
  have pt : 0<t := by linarith
  have td : 1 ≤ t*(μ*o.d) := by
    by_cases h : 1 ≤ μ*o.d
    · exact one_le_mul_of_one_le_of_one_le ht h
    · exact hd.trans (mul_le_mul_of_nonneg_left
        (by nlinarith : (μ*o.d)^2≤μ*o.d) pt.le)
  have pa := o.pos
  have pm := s.pm
  have pn := s.pn
  have a : rad μ o.d x ≤ (μ*o.d)*(1+t)*(1+μ*|sin x|) := by
    unfold rad
    linarith [mul_le_mul_of_nonneg_right td
      (show 0≤μ*|sin x| by positivity),show 0≤μ*o.d*(μ*|sin x|) by positivity]
  have b : o.d^2≤mass o.d x := by
    unfold mass
    exact le_add_of_nonneg_left (mul_nonneg (by nlinarith [o.small]) (sq_nonneg _))
  rw [norm_div,norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos o.pos,←cast_mass,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (o.pos_m x),div_le_iff₀ (o.pos_m x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b
    (show 0≤144*(1+t)*N*(1+μ*|sin x|) by positivity))
  apply le_of_mul_le_mul_left _ pm
  linarith [mul_le_mul_of_nonneg_left (s.transport x).1 pa.le,
    mul_le_mul_of_nonneg_left a (show 0≤o.d*N by positivity)]
end Phase

end

section

namespace Phase
open Real
variable {o : Phase} {μ N t : ℝ}

def prefactor (t : ℝ) : ℝ := 145+144*t

theorem Data.source (s : o.Data μ N) (ht : 1≤t) (hd : 1≤t*(μ*o.d)^2) (x : ℝ) :
    ‖o.F x‖^2≤ (2*(prefactor t*N)^2)*(1+(μ*sin x)^2) := by
  have j : ‖o.F x‖ ≤ prefactor t*N*(1+μ*|sin x|) := by
    unfold F prefactor
    refine (norm_sub_le _ _).trans ?_
    linarith [s.sine x,s.flux ht hd x]
  refine (pow_le_pow_left₀ (norm_nonneg _) j 2).trans ?_
  have v : (1+μ*|sin x|)^2 ≤ 2*(1+(μ*sin x)^2) := by
    have a : (μ*|sin x|)^2=(μ*sin x)^2 := by rw [mul_pow,sq_abs,mul_pow]
    nlinarith [sq_nonneg (1-μ*|sin x|)]
  linarith [mul_le_mul_of_nonneg_left v (sq_nonneg (prefactor t*N))]

def highConstant (t : ℝ) : ℝ := 148*total t*(prefactor t)^2

/-- A uniform bound in the resolved regime from the original equations
and three input sizes alone. For a given ε>0 take t=max(1,ε⁻²). -/
theorem Data.uniform (s : o.Data μ N) (ht : 1≤t)
    (hd : 1≤t*(μ*o.d)^2) (hm : 2≤μ^2) :
    ∀ x, μ^2*‖o.y x‖^2+‖o.z x‖^2≤highConstant t*N^2 := by
  obtain ⟨lo,hi⟩ := Root.normalized s.hz s.m hm
  have r := o.high (μ:=μ) (N:=2*(prefactor t*N)^2) (by nlinarith [s.pm]) ht hd (by positivity) lo hi s.py s.pz
    (s.source ht hd)
  intro x
  exact (r x).trans (le_of_eq (by unfold highConstant; ring))

end Phase

end

end MigrationGeometry.Density
