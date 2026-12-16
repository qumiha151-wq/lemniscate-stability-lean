import Migration.Focus.Index
import Migration.Focus.Rates

/-! Classification near zero, reality, and exclusion of Jordan chains. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real MigrationGeometry.Wave.Plane
namespace Oval
variable (E : Oval)

theorem lift_half {h : ℝ → ℝ} (p : Function.Antiperiodic h π) :
    Function.Periodic (E.lift h) π := by
  intro x
  have s : E.normal (x+π) = -E.normal x := by
    apply Complex.ext <;> simp only [normal,E.antiX x,E.antiY x,vec_re,vec_im,
      Complex.neg_re,Complex.neg_im]
  rw [lift,lift,p x,s,neg_smul,smul_neg,neg_neg]

/-- Complete real mode classification near the origin for a thin oval.
The final mode is purely normal and the space it spans has dimension one. -/
theorem vector_spectrum (h : E.η ≤ 1/10) :
    1+E.η ≤ E.first ∧ E.first ≤ 1+E.η+47*E.η^2 ∧ E.first<2 ∧
    ∃ w : ℝ → ℂ, w≠0 ∧ Function.Periodic w π ∧
      (∀ x, scal (E.base.G x) (w x)=0) ∧ E.AtRate E.first w ∧
      ∀ (k : ℝ) (u : ℝ → ℂ), |k|<2 → u≠0 →
      (E.AtRate k u ↔
        (k=0 ∧ ∃ t r s : ℝ, u=E.base.neutral t r s) ∨
        (k=1 ∧ ∃ z : ℂ, u=fun _ => z) ∨
        (k=E.first ∧ ∃ c : ℝ, u=fun x => c • w x)) := by
  obtain ⟨a,b,c,v,⟨m,y,j⟩,p,_,unique⟩ := E.thin_spectrum h
  refine ⟨a,b,c,E.lift v,lift_nonzero m E,E.lift_half p,E.lift_dot v,
    j.lift_rate,?_⟩
  intro k u n l
  constructor
  · intro q
    by_cases t : k=0
    · subst k; exact Or.inl ⟨rfl,(E.at_zero u).mp q⟩
    by_cases r : k=1
    · subst k; exact Or.inr (Or.inl ⟨rfl,(E.at_one u).mp q⟩)
    obtain ⟨g,z,i⟩ := E.nonzero_mode q l t r (by linarith [(abs_lt.mp n).2])
    obtain ⟨d,w,s⟩ := unique k g z t n
    refine Or.inr (Or.inr ⟨d,w,?_⟩)
    rw [i,s]
    funext x; rw [lift,lift,mul_smul]
  rintro (⟨rfl,v⟩|⟨rfl,v⟩|⟨rfl,d,rfl⟩)
  · exact (E.at_zero u).mpr v
  · exact (E.at_one u).mpr v
  exact j.lift_scale d
end Oval

end

section

open Real MigrationGeometry.Wave.Plane

theorem wronskian {u p v q a b : ℝ → ℝ}
    (h : ∀ x, HasDerivAt u (p x) x) (k : ∀ x, HasDerivAt v (q x) x)
    (i : ∀ x, HasDerivAt p (a x) x) (j : ∀ x, HasDerivAt q (b x) x)
    (r : Function.Periodic u T) (s : Function.Periodic v T)
    {B C : ℝ} (e : ∀ x, u x*b x-v x*a x=C*u x^2-B*v x^2) :
    C*mass u=B*mass v := by
  have l : Continuous u := continuous_iff_continuousAt.mpr fun _ => (h _).continuousAt
  have n : Continuous v := continuous_iff_continuousAt.mpr fun _ => (k _).continuousAt
  have w : Function.Periodic (fun x => u x*q x-v x*p x) T :=
    fun x => by simp only [r x,s x,per_derivative h r x,per_derivative k s x]
  have d (x : ℝ) : HasDerivAt (fun z => u z*q z-v z*p z) (C*u x^2-B*v x^2) x := by
    apply (((h x).mul (j x)).sub ((k x).mul (i x))).congr_deriv
    linarith [e x]
  have m : Continuous (fun t => C*u t^2) := continuous_const.mul (l.pow 2)
  have o : Continuous (fun t => B*v t^2) := continuous_const.mul (n.pow 2)
  have y := mean_deriv_zero w d (m.sub o)
  rw [mean_sub m o,mean_scale,mean_scale,sub_eq_zero] at y
  exact y

namespace Oval
variable {E : Oval} {f g : Response E.base} {a b c : ℝ}

/-- The same two-by-two relation covers complex eigenvectors and
a length-two real Jordan chain. -/
structure Coupled (f g : Response E.base) (a b c : ℝ) : Prop where
  pf : Function.Periodic f.U T
  pg : Function.Periodic g.U T
  vf : ∀ x, f.V x=a • f.U x+b • g.U x
  vg : ∀ x, g.V x=a • g.U x+c • f.U x

namespace Coupled
variable (r : Coupled f g a b c)
include r

theorem tangent_balance : c*mass f.P=b*mass g.P := by
  apply wronskian f.dP g.dP f.dQ g.dQ (per_P f r.pf) (per_P g r.pg)
  intro x
  rw [r.vf,r.vg]
  simp only [Response.P,scal,Complex.smul_re,Complex.smul_im,
    Complex.add_re,Complex.add_im,smul_eq_mul]
  ring

theorem normal_balance (u : ∀ x, f.Q x=0) (v : ∀ x, g.Q x=0) :
    c*mass (component f)=b*mass (component g) := by
  suffices -c*mass (component f) = -b*mass (component g) by linarith
  apply wronskian (component_d f) (component_d g) (gradient_d f) (gradient_d g)
    (per_component f r.pf) (per_component g r.pg)
  intro x
  simp only [forcing,u,v,velocity,r.vf,r.vg,component_value,Response.F,
    MigrationGeometry.Wave.Plane.area,Complex.smul_re,Complex.smul_im,
    Complex.add_re,Complex.add_im,smul_eq_mul]
  ring

end Coupled
end Oval

end

section

open Real MigrationGeometry.Wave.Plane
namespace Oval
variable {E : Oval} {f g : Response E.base} {a b k : ℝ}

theorem zero_P (p : Function.Periodic f.U T) (m : mass f.P ≤ 0) : ∀ x, f.P x=0 :=
  mass_zero (continuous_iff_continuousAt.mpr fun _ => (f.dP _).continuousAt) (per_P f p) m

theorem zero_Q (z : ∀ x, f.P x=0) : ∀ x, f.Q x=0 := by
  intro x
  have d := f.dP x
  rw [show f.P=(fun _ => 0) from funext z] at d
  exact d.unique (hasDerivAt_const _ _)

theorem zero_U (p : Function.Periodic f.U T) (m : ∀ x, f.P x=0)
    (n : mass (component f) ≤ 0) : f.U=0 := by
  have z := mass_zero (continuous_iff_continuousAt.mpr fun _ => (component_d f _).continuousAt)
    (per_component f p) n
  rw [pure m]
  funext x; simp only [lift,z,zero_smul,Pi.zero_apply]

theorem two_masses {u v : ℝ → ℝ} (j : b≠0) (m : -b*mass u=b*mass v) :
    mass u ≤ 0 ∧ mass v ≤ 0 := by
  have e : b*(mass u+mass v)=0 := by linarith
  have h := (mul_eq_zero.mp e).resolve_left j
  constructor <;> linarith [mass_nn u,mass_nn v]

/-- After complexifying the real plane system, the real and imaginary
parts of a putative nonreal eigenvector both vanish. -/
theorem no_nonreal (r : Coupled f g a b (-b)) (j : b≠0) : f.U=0 ∧ g.U=0 := by
  have i := two_masses j r.tangent_balance
  have x := zero_P r.pf i.1
  have y := zero_P r.pg i.2
  have h := two_masses j (r.normal_balance (zero_Q x) (zero_Q y))
  exact ⟨zero_U r.pf x h.1,zero_U r.pg y h.2⟩

theorem chain_heat (r : Coupled f g (-k) 0 1) (m : ∀ x, f.P x=0) : Heat g.P g.Q k := by
  refine ⟨g.dP,?_,per_P g r.pg⟩
  intro x
  apply (g.dQ x).congr_deriv
  rw [r.vg x]
  have l := m x
  simp only [Response.P,scal,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul] at l ⊢
  linarith

/-- No generalized eigenvector can extend a nonzero eigenvector at
any real decay rate k<4. This includes translations and the kernel. -/
theorem no_chain (r : Coupled f g (-k) 0 1) (h : k<4) : f.U=0 := by
  have m := r.tangent_balance
  rw [one_mul,zero_mul] at m
  have x := zero_P r.pf m.le
  apply zero_U r.pf x
  by_cases j : k=1
  · subst k
    have t : Rate f 1 := ⟨r.pf,fun s => by simpa using r.vf s⟩
    have v := E.no_one (t.normal_equation x)
    rw [show component f=fun _ => 0 from funext v,mass_const]
    norm_num
  have y := chain_heat r x
  have q : ∀ x, g.Q x=0 := by
    by_cases z : k=0
    · have a := y.balance
      rw [z,zero_mul] at a
      exact mass_zero (continuous_iff_continuousAt.mpr fun _ => (y.dq _).continuousAt)
        (per_derivative y.dp y.per) a.le
    apply zero_Q
    by_contra! i
    exact j (y.small i z h)
  have n := r.normal_balance (zero_Q x) q
  rw [one_mul,zero_mul] at n
  exact n.le
end Oval

end

end MigrationGeometry.Focus

#print axioms MigrationGeometry.Focus.Oval.solvable
#print axioms MigrationGeometry.Focus.Oval.sharp_solution
#print axioms MigrationGeometry.Focus.Frame.bound
#print axioms MigrationGeometry.Focus.Frame.rigidity
#print axioms MigrationGeometry.Focus.Oval.normal_index
#print axioms MigrationGeometry.Focus.Oval.simple_edge
#print axioms MigrationGeometry.Focus.Oval.optimal
#print axioms MigrationGeometry.Focus.Oval.thin_spectrum
#print axioms MigrationGeometry.Focus.Oval.thin_limit
#print axioms MigrationGeometry.Focus.Oval.system
#print axioms MigrationGeometry.Focus.Oval.at_zero
#print axioms MigrationGeometry.Focus.Oval.at_one
#print axioms MigrationGeometry.Focus.Oval.vector_gap
#print axioms MigrationGeometry.Focus.Oval.vector_spectrum
#print axioms MigrationGeometry.Focus.Oval.no_nonreal
#print axioms MigrationGeometry.Focus.Oval.no_chain
