import Migration.Density.Envelope

/-! A slope-controlled weight uniform in the period and the width. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

/-- S may be any differentiable function with slope at most one in
absolute value. For the two turns S(x) = μ sin(x/μ), D = μ d,
and k = 1-d². -/
structure Mass where
  S : ℝ → ℝ
  c : ℝ → ℝ
  k : ℝ
  D : ℝ
  dk : 1/2 ≤ k
  uk : k ≤ 1
  pos : 0<D
  dc : ∀ x, |c x| ≤ 1
  ds : ∀ x, HasDerivAt S (c x) x

namespace Mass
variable (m : Mass)

def M (x : ℝ) := m.k*(m.S x)^2+m.D^2
def g (a x : ℝ) := a^2+(m.S x)^2
def w (a x : ℝ) := (m.g a x+m.D^2)/(m.g a x*m.M x)
def b (x : ℝ) := (2*m.k*m.S x*m.c x)/m.M x
def r (a x : ℝ) := -(2*m.S x*m.c x*m.D^2)/(m.g a x*(m.g a x+m.D^2))

theorem kp : 0<m.k := lt_of_lt_of_le (by norm_num) m.dk

theorem pm (x : ℝ) : 0<m.M x := by
  unfold M
  have := m.kp
  have := m.pos
  positivity

theorem pg {a : ℝ} (pa : 0<a) (x : ℝ) : 0<m.g a x := by
  unfold g
  positivity

theorem pw {a : ℝ} (pa : 0<a) (x : ℝ) : 0<m.w a x := by
  unfold w
  have := m.pg pa x
  have := m.pm x
  positivity

theorem dm (x : ℝ) : HasDerivAt m.M (2*m.k*m.S x*m.c x) x := by
  convert (((m.ds x).pow 2).const_mul m.k).add_const (m.D^2) using 1 <;> try rfl
  ring

theorem dg (a x : ℝ) : HasDerivAt (m.g a) (2*m.S x*m.c x) x := by
  convert ((m.ds x).pow 2).const_add (a^2) using 1 <;> try rfl
  ring

theorem dw {a : ℝ} (pa : 0<a) (x : ℝ) :
    HasDerivAt (m.w a) ((m.r a x-m.b x)*m.w a x) x := by
  have p := m.pg pa x
  have q := m.pm x
  have z : 0<m.g a x+m.D^2 := by positivity
  convert ((m.dg a x).add_const (m.D^2)).div ((m.dg a x).mul (m.dm x))
    (mul_pos p q).ne' using 1 <;> try rfl
  simp only [r,b,w,Pi.mul_apply]
  field_simp
  ring

theorem periodic {P : ℝ} (a : ℝ) (per : Function.Periodic m.S P) :
    Function.Periodic (m.w a) P := fun x => by simp only [w,g,M,per x]
end Mass

end

section

namespace Mass
variable (m : Mass) {a t : ℝ}

theorem base (ht : 1≤t) (hd : 1≤t*m.D^2) (x : ℝ) :
    1+(m.S x)^2≤(t+2)*m.M x := by
  have hp := m.kp
  unfold M
  nlinarith [mul_le_mul_of_nonneg_right m.dk (sq_nonneg (m.S x)),
    mul_nonneg (show 0≤t*m.k from mul_nonneg (by linarith) hp.le)
      (sq_nonneg (m.S x)),sq_nonneg m.D]

theorem wupper (ha : 1≤a) (ht : 1≤t) (hd : 1≤t*m.D^2) (x : ℝ) :
    m.w a x*(1+(m.S x)^2) ≤ t+3 := by
  have pg := m.pg (show 0<a by linarith) x
  have pm := m.pm x
  have ge : 1+(m.S x)^2 ≤ m.g a x := by unfold g; nlinarith
  unfold w
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos pg pm)).mpr
  have b := mul_le_mul_of_nonneg_left (m.base ht hd x) pg.le
  have k : m.D^2 ≤ m.M x := le_add_of_nonneg_left (mul_nonneg m.kp.le (sq_nonneg _))
  linarith [mul_le_mul k ge (by positivity) pm.le]

theorem wlower (ha : 1≤a) (x : ℝ) : 1 ≤ a^2*(1+(m.S x)^2)*m.w a x := by
  have pg := m.pg (show 0<a by linarith) x
  have pm := m.pm x
  have ge : m.g a x ≤ a^2*(1+(m.S x)^2) := by
    unfold g
    nlinarith [mul_nonneg (show 0≤a^2-1 by nlinarith) (sq_nonneg (m.S x))]
  have l : m.M x ≤ m.g a x + m.D^2 := by
    unfold M g
    nlinarith [sq_nonneg a,mul_le_mul_of_nonneg_right m.uk (sq_nonneg (m.S x))]
  unfold w
  rw [←mul_div_assoc,le_div_iff₀ (mul_pos pg pm),one_mul]
  exact mul_le_mul ge l pm.le (by positivity)

theorem slow (ha : 0<a) (x : ℝ) : |m.r a x| * a ≤ 1 := by
  have pg := m.pg ha x
  have h : 2*|m.S x| * a ≤ m.g a x := by
    unfold g
    nlinarith [sq_nonneg (a-|m.S x|),sq_abs (m.S x)]
  have h2 : 2*|m.S x| * |m.c x| * a ≤ m.g a x := by
    linarith [mul_le_mul_of_nonneg_left (m.dc x) (show 0≤2*|m.S x| *a by positivity)]
  unfold r
  rw [abs_div,abs_neg,abs_mul,abs_mul,abs_mul,
    abs_of_pos (show 0<(2:ℝ) by norm_num),abs_of_nonneg (sq_nonneg m.D),
    abs_of_pos (show 0<m.g a x*(m.g a x+m.D^2) by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg m.D),sq_nonneg (m.g a x)]

theorem drift (ht : 1≤t) (hd : 1≤t*m.D^2) (x : ℝ) : |m.b x| ≤ t+2 := by
  unfold b
  rw [abs_div,abs_of_pos (m.pm x),div_le_iff₀ (m.pm x),abs_mul,abs_mul,
    abs_of_pos (show 0<2*m.k from mul_pos zero_lt_two m.kp)]
  refine le_trans ?_ (m.base ht hd x)
  have := m.kp
  have a := mul_le_of_le_one_right
    (show 0≤2*m.k*|m.S x| by positivity) (m.dc x)
  nlinarith [mul_le_mul_of_nonneg_right m.uk (abs_nonneg (m.S x)),
    sq_nonneg (|m.S x|-1),sq_abs (m.S x)]
end Mass

end

section

namespace Mass
variable (m : Mass) {t : ℝ}

def cap (t : ℝ) : ℝ := 1+4*t
def slope (t : ℝ) : ℝ := 2*(cap t+2)
def width (t : ℝ) : ℝ := 1+slope t

theorem caps (ht : 1≤t) : t+2 ≤ cap t ∧ 1 ≤ width t ∧ 0≤slope t := by
  unfold width slope cap
  constructor
  · linarith
  constructor <;> linarith

theorem rcap (ht : 1≤t) (x : ℝ) :
    |m.r (width t) x| ≤ cap t := by
  have c := caps ht
  have a := c.2.1
  have s := m.slow (lt_of_lt_of_le zero_lt_one a) x
  exact (le_mul_of_one_le_right (abs_nonneg _) a).trans
    (s.trans ((show 1≤t+2 by linarith).trans c.1))

theorem vcap {σ : ℂ} {J : ℝ} (ht : 1≤t) (hd : 1≤t*m.D^2)
    (hσ : ‖σ‖≤1) (hj : |J|≤4) (x : ℝ) :
    ‖σ+((J/m.M x:ℝ):ℂ)‖ ≤ cap t := by
  have pp := m.pm x
  have p : 1 ≤ t*m.M x :=
    hd.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg m.kp.le (sq_nonneg _))) (by linarith))
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div,abs_of_pos pp]
  exact add_le_add hσ ((div_le_iff₀ pp).mpr (by linarith))

theorem angle {σ : ℂ} (ht : 1≤t) (hs : 1/2 ≤ |σ.im|) :
    ∃ L : ℝ, 1+|L|=width t ∧ ∀ V : ℝ, ‖σ+(V:ℂ)‖ ≤ cap t →
      2 ≤ L*(σ+(V:ℂ)).im-(σ+(V:ℂ)).re := by
  have a := (caps ht).2.2
  obtain ⟨L,hL,p⟩ : ∃ L : ℝ, |L|=slope t ∧ L*σ.im=slope t*|σ.im| := by
    by_cases h : 0≤σ.im
    · exact ⟨slope t,abs_of_nonneg a,by rw [abs_of_nonneg h]⟩
    · exact ⟨-slope t,by rw [abs_neg,abs_of_nonneg a],by rw [abs_of_neg (lt_of_not_ge h)];ring⟩
  refine ⟨L,by rw [hL];rfl,?_⟩
  intro V b
  have re := (Complex.re_le_norm (σ+(V:ℂ))).trans b
  rw [Complex.add_im,Complex.ofReal_im,add_zero,p]
  have lo := mul_le_mul_of_nonneg_left hs a
  unfold slope at lo ⊢
  linarith

end Mass

end

section

namespace Mass
variable (m : Mass)

def control (t : ℝ) := (width t)^2*(Oscillator.bound (width t) (cap t)*(t+3))

/-- A uniform forced estimate for the resolved turns. The coefficient D
has only a lower bound. S, the period P and the width D may all tend
to infinity together. -/
theorem forced {t P N J : ℝ} {σ : ℂ} {u v F : ℝ → ℂ}
    (ht : 1≤t) (hd : 1≤t*m.D^2) (hN : 0≤N)
    (hσ : ‖σ‖≤1) (hs : 1/2≤|σ.im|) (hj : |J|≤4)
    (hp : P≠0) (ps : Function.Periodic m.S P)
    (pu : Function.Periodic u P) (pv : Function.Periodic v P)
    (du : ∀ x, HasDerivAt u (v x) x)
    (dv : ∀ x, HasDerivAt v (F x+(m.b x:ℂ)*v x-(σ+((J/m.M x:ℝ):ℂ))*u x) x)
    (f : ∀ x, ‖F x‖^2≤N*(1+(m.S x)^2)) :
    ∀ x, ‖u x‖^2+‖v x‖^2≤control t*N*(1+(m.S x)^2) := by
  have c := caps ht
  have hw := lt_of_lt_of_le zero_lt_one c.2.1
  have hk : 0≤cap t := by linarith [c.1]
  let o : Oscillator := ⟨u,v,m.b,fun x => σ+((J/m.M x:ℝ):ℂ),F,m.w (width t),
    m.r (width t),m.pw hw,du,dv,m.dw hw⟩
  obtain ⟨L,a,b⟩ := angle ht hs
  have W := m.vcap ht hd hσ hj
  have src (x : ℝ) : m.w (width t) x*‖F x‖^2 ≤ (t+3)*N := by
    refine (mul_le_mul_of_nonneg_left (f x) (m.pw hw x).le).trans ?_
    linarith [mul_le_mul_of_nonneg_right (m.wupper c.2.1 ht hd x) hN]
  have r := o.resolvent hp pu pv (m.periodic (width t) ps) hk
    (m.rcap ht) (fun x => (m.drift ht hd x).trans c.1) W
    (L:=L) (fun x => by rw [a]; exact m.slow hw x)
    (fun x => b _ (W x)) src
  intro x
  have z := r x
  rw [a] at z
  change m.w (width t) x*(‖u x‖^2+‖v x‖^2) ≤ _ at z
  refine le_trans (le_mul_of_one_le_left
    (show 0≤‖u x‖^2+‖v x‖^2 by positivity) (m.wlower c.2.1 x)) ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left z (by positivity :
    0 ≤ (width t)^2*(1+(m.S x)^2))).trans ?_
  unfold control
  exact le_of_eq (by ring)

end Mass

end

end MigrationGeometry.Density
