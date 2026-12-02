import LengthGrowth.ActualFlow.StripForceChords
import LengthGrowth.ActualFlow.StripLocalVirial

noncomputable section
open Set Complex MeasureTheory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
namespace LengthGrowth.ClosedFrenetCurve
variable (c : ClosedFrenetCurve)

/-- Over a long arc with a large nearly constant stress, the chord follows
the direction of the stress with a uniform absolute error. -/
theorem strip_drift_chord {a m : ℝ} {S : ℂ} (mp : 0<m) (size : 1≤20*m)
    (ns : ‖S‖=m^2)
    (osc : ∀s∈Icc a (a+65536), ‖c.stress s-S‖≤m^2/4096)
    (force : (∫s in a..a+65536,|c.force s|)≤m^2/4096) :
    ∃q:ℝ, 2048≤q ∧
      ‖(c.curve (a+65536)-c.curve a) -(q:ℂ)*(S/(m^2:ℂ))‖≤256 := by
  let b:=a+65536
  have ab : a≤b := by dsimp [b];linarith
  have window (s:ℝ) (h:s∈Icc a b) : m^2/2≤‖c.stress s‖ ∧ ‖c.stress s‖≤2*m^2 := by
    have e:=osc s h
    have v:= norm_sub_norm_le (c.stress s) S
    have u:= norm_sub_norm_le S (c.stress s)
    rw [norm_sub_rev S,ns] at u
    rw [ns] at v
    constructor <;> linarith [sq_nonneg m]
  let Q:= ∫s in a..b,c.curvature s^2/2
  have qlow : 2048*m^2≤Q := c.local_bending_on_stress_arc mp size window force
  have ka:=(c.local_stress_components mp (window a ⟨le_rfl,ab⟩).2).1
  have kb:=(c.local_stress_components mp (window b ⟨ab,le_rfl⟩).2).1
  have differ := (abs_sub (c.curvature b) (c.curvature a)).trans (add_le_add kb ka)
  have err:= c.stress_chord_remainder ab osc
  change ‖(c.curve b-c.curve a)*conj S - (Q:ℂ)‖ ≤ _ at err
  refine ⟨Q/m^2,(le_div_iff₀ (sq_pos_of_pos mp)).mpr qlow,?_⟩
  have nonzero : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr mp.ne'
  have sprod : S*conj S = (m:ℂ)^4 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ns]
    push_cast
    ring
  have eq : ((c.curve b-c.curve a)-((Q/m^2:ℝ):ℂ)*(S/(m^2:ℂ))) * conj S =
      (c.curve b-c.curve a)*conj S - (Q:ℂ) := by
    rw [sub_mul]
    congr 1
    push_cast
    field_simp
    linear_combination (Q:ℂ)*sprod
  rw [←eq,norm_mul,Complex.norm_conj,ns] at err
  have paid:=mul_le_mul_of_nonneg_right size mp.le
  apply (le_of_mul_le_mul_right (a:=m^2) _ (sq_pos_of_pos mp))
  dsimp only [b] at err differ ⊢
  nlinarith only [err,differ,paid,sq_nonneg m]

/-- A universal energy-independent dissipation cost for containment in a
strip of unit half-width. Length, turning and multiplicity are arbitrary. -/
theorem unit_strip_fifth_force {z : ℂ} (unit : ‖z‖=1) {h : ℝ}
    (fit : ∀s, |(z*c.curve s).im-h|≤1) : (1:ℝ)/2^160≤c.dissipation := by
  by_contra! small
  obtain ⟨s,right,u,us,peak⟩:=c.strip_support_anchor unit fit
  let S:=c.stress s
  let m:=Real.sqrt ‖S‖
  have ns : ‖S‖=m^2 := (Real.sq_sqrt (norm_nonneg _)).symm
  have nu := c.curvature_sq_le_stress u
  have near := (c.small_force_window small us.1 (show u-s≤131072 by linarith [us.2])).2
  have up := (norm_sub_norm_le (c.stress u) S).trans near
  have pk : (1/8:ℝ)^2≤c.curvature u^2 := by
    have eq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) (show (1/8:ℝ)≤|c.curvature u| by linarith only [peak]) 2
    simpa only [sq_abs] using eq
  have m0 : 0≤m := Real.sqrt_nonneg _
  have size : 1≤20*m := by
    by_contra! fail
    have bd := pow_le_pow_left₀ (mul_nonneg (by norm_num) m0) fail.le 2
    nlinarith only [pk,nu,up,ns,bd]
  have mp : 0<m := by linarith
  have re (t:ℝ) (ht: t∈Icc (s-65536) (s+65536)) : ‖c.stress t-S‖≤(1:ℝ)/2^30 := by
    by_cases hst:s≤t
    · exact (c.small_force_window small hst (by linarith [ht.2])).2
    · rw [norm_sub_rev]
      exact (c.small_force_window small (le_of_not_ge hst) (by linarith [ht.1])).2
  have cost : (1:ℝ)/2^30≤m^2/4096 := by
    have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) size 2
    nlinarith only [sq]
  have chord (a:ℝ) (ha:s-65536≤a) (hb:a+65536≤s+65536) :
      ∃q:ℝ,2048≤q ∧ ‖(c.curve (a+65536)-c.curve a) -(q:ℂ)*(S/(m^2:ℂ))‖≤256 :=
    c.strip_drift_chord mp size ns (fun t ht=>(re t ⟨ha.trans ht.1,ht.2.trans hb⟩).trans cost)
      ((c.small_force_window small (show a≤a+65536 by linarith) (by linarith)).1.trans cost)
  obtain ⟨q,qp,eu⟩:=chord s (by linarith) le_rfl
  obtain ⟨p,pp,ev⟩:=chord (s-65536) le_rfl (by linarith)
  rw [sub_add_cancel] at ev
  let v:=S/(m^2:ℂ)
  have nv : ‖v‖=1 := by
    simp only [v,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp,ns]
    exact div_self (sq_pos_of_pos mp).ne'
  have rotated {x:ℂ} {k:ℝ} (close:‖x-(k:ℂ)*v‖≤256) : ‖z*x-(k:ℂ)*(z*v)‖≤256 := by
    rw [show z*x-(k:ℂ)*(z*v)=z*(x-(k:ℂ)*v) by ring,norm_mul,unit,one_mul]
    exact close
  apply halfstrip_chord_impossible (d:=z*v) (U:=z*(c.curve (s+65536)-c.curve s))
    (V:=z*(c.curve s-c.curve (s-65536))) (q:=q) (p:=p) (by rw [norm_mul,unit,nv,one_mul])
  · rw [mul_sub,Complex.sub_re]
    exact sub_nonpos.mpr (right _)
  · rw [mul_sub,Complex.sub_re]
    exact sub_nonneg.mpr (right _)
  · rw [mul_sub,Complex.sub_im]
    obtain ⟨h1,h2⟩:=abs_le.mp (fit (s+65536))
    obtain ⟨h3,h4⟩:=abs_le.mp (fit s)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact qp
  · exact pp
  · exact rotated eu
  · exact rotated ev

end LengthGrowth.ClosedFrenetCurve
#print axioms LengthGrowth.ClosedFrenetCurve.unit_strip_fifth_force
