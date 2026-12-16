import Migration.Focus.Coordinates
import Migration.Focus.Spectrum
import Migration.WaveKernel

/-! Rigid translations and pure normal modes of the full plane system. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real MigrationGeometry.Wave.Plane
namespace Oval
variable {E : Oval} {f : Response E.base} {k : ℝ}

/-- Real temporal rate for the previously defined linearized phase system.
The eigenvector U has time dependence exp(-k t). -/
structure Rate (f : Response E.base) (k : ℝ) : Prop where
  per : Function.Periodic f.U T
  eqn : ∀ x, f.V x=(-k) • f.U x

def AtRate (E : Oval) (k : ℝ) (u : ℝ → ℂ) : Prop :=
  ∃ f : Response E.base, f.U=u ∧ Rate f k

theorem at_zero (E : Oval) (u : ℝ → ℂ) :
    E.AtRate 0 u ↔ ∃ t r s : ℝ, u=E.base.neutral t r s := by
  rw [← all_neutral]
  constructor
  · rintro ⟨g,rfl,q⟩
    exact ⟨q.per,g,rfl,fun x => by simp [q.eqn]⟩
  rintro ⟨p,g,rfl,q⟩
  exact ⟨g,rfl,p,fun x => by simp [q]⟩

theorem pure (z : ∀ x, f.P x=0) : f.U=E.lift (component f) := by
  funext x
  apply projections (E.base.positive x)
  · rw [E.lift_dot];exact z x
  rw [E.lift_area,component_value,mul_div_cancel₀ _ (E.nz x)]
  rfl

namespace Rate
variable (r : Rate f k)
include r

theorem heat : Heat f.P f.Q k := by
  refine ⟨f.dP,?_,per_P f r.per⟩
  intro x
  apply (f.dQ x).congr_deriv
  rw [r.eqn x]
  simp only [Response.P,scal,Complex.smul_re,Complex.smul_im,smul_eq_mul];ring

theorem velocity_value (x : ℝ) : velocity f x= -k*component f x := by
  rw [velocity,r.eqn x,component_value,Response.F]
  simp only [MigrationGeometry.Wave.Plane.area,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem equation : E.Solution (component f) (gradient f)
    (fun x => 2*E.d*f.Q x/E.D x^3+k*component f x) := by
  have e : forcing f=fun x => 2*E.d*f.Q x/E.D x^3+k*component f x := by
    funext x;rw [forcing,r.velocity_value];ring
  have p : Function.Periodic f.V T := by intro x;rw [r.eqn,r.eqn,r.per x]
  have c : Continuous f.U := continuous_iff_continuousAt.mpr fun _ => (f.dx _).continuousAt
  have a : Continuous f.V := by rw [funext r.eqn];exact (continuous_const (y:=-k)).smul c
  rw [←e];exact system f r.per p a

theorem normal_equation (z : ∀ x, f.P x=0) :
    E.Solution (component f) (gradient f) (fun x => k*component f x) := by
  have a (x : ℝ) : f.Q x=0 := by
    have i := f.dP x
    rw [show f.P=(fun _ => 0) from funext z] at i
    exact i.unique (hasDerivAt_const _ _)
  simpa only [a,mul_zero,zero_div,zero_add] using r.equation

theorem pure_or_translation (a : k≠0) (b : k<4) :
    (∀ x, f.P x=0) ∨ k=1 := by
  by_cases h : ∀ x, f.P x=0
  · exact Or.inl h
  exact Or.inr (r.heat.small (not_forall.mp h) a b)
end Rate
end Oval

end

section

open Real MigrationGeometry.Wave.Plane
namespace Oval
variable {E : Oval}

def recenter (f : Response E.base) (z : ℂ) : Response E.base where
  U x := f.U x-z
  V x := f.V x+z
  W := f.W
  d := f.d
  dx x := (f.dx x).sub_const z
  dw x := by
    apply (f.dw x).congr_deriv
    ring
  proj := f.proj

def constant (E : Oval) (z : ℂ) : Response E.base where
  U _ := z
  V _ := -z
  W _ := 0
  d _ := 0
  dx x := by simpa using hasDerivAt_const x z
  dw x := by simpa using hasDerivAt_const x (0:ℂ)
  proj x := by simp [scal]

theorem no_one (E : Oval) {h y : ℝ → ℝ}
    (s : E.Solution h y (fun x => 1*h x)) (x : ℝ) : h x=0 := by
  apply mass_zero s.ch s.ph _ x
  by_contra! l
  have v := (s.actual_gap one_ne_zero l).resolve_left (by norm_num)
  rw [div_le_iff₀ E.Rpos,one_mul] at v
  have n : E.R<E.a+E.b := max_lt (by linarith [E.hb]) (by linarith [E.ha])
  exact n.not_ge v

namespace Rate
variable {f : Response E.base} (r : Rate f 1)
include r

theorem shifted (z : ℂ) : Rate (recenter f z) 1 := by
  constructor
  · intro t; simp only [recenter,r.per t]
  intro t; simp [recenter,r.eqn];ring

theorem translation : ∃ z : ℂ, f.U=fun _ => z := by
  let z := vec (f.P 0/E.a) (f.Q 0/E.b)
  have v (x : ℝ) : (recenter f z).P x=0 := by
    have s := r.heat.translation rfl x
    have k : scal (E.base.G x) z=f.P x := by
      rw [s,E.base_G]
      have a := E.ha.ne'
      have b := E.hb.ne'
      simp only [z,scal,X,Y,vec_re,vec_im]
      field_simp
    simp only [Response.P,recenter,scal,Complex.sub_re,Complex.sub_im] at k ⊢
    linarith
  have m := E.no_one ((r.shifted z).normal_equation v)
  refine ⟨z,?_⟩
  funext x
  have k := congrFun (pure v) x
  rw [lift,m,zero_smul] at k
  exact sub_eq_zero.mp k

end Rate

theorem at_one (E : Oval) (u : ℝ → ℂ) :
    E.AtRate 1 u ↔ ∃ z : ℂ, u=fun _ => z := by
  constructor
  · rintro ⟨f,rfl,r⟩;exact r.translation
  rintro ⟨z,rfl⟩
  exact ⟨E.constant z,rfl,fun _ => rfl,fun _ => by simp [constant]⟩
end Oval

end

section

open Real MigrationGeometry.Wave.Plane
namespace Oval

variable {E : Oval} {k : ℝ} {h y : ℝ → ℝ}

theorem Solution.lift_rate (s : E.Solution h y (fun x => k*h x)) : E.AtRate k (E.lift h) := by
  refine ⟨s.response,rfl,E.lift_per h s.ph,?_⟩
  intro x
  change -((k*h x) • E.normal x)=(-k) • (h x • E.normal x)
  rw [←mul_smul,neg_mul,neg_smul]

theorem Solution.lift_scale (s : E.Solution h y (fun x => k*h x)) (c : ℝ) :
    E.AtRate k (fun x => c • E.lift h x) := by
  have b : E.Solution (fun x => c*h x) (fun x => c*y x) (fun x => k*(c*h x)) := by
    refine ⟨fun x => (s.dh x).const_mul c,?_,continuous_const.mul
      (continuous_const.mul s.ch),?_,?_,?_⟩
    · intro x; apply ((s.dy x).const_mul c).congr_deriv;ring
    · intro x; simp only [s.ph x]
    · intro x; simp only [s.py x]
    · intro x; simp only [s.ph x]
  rw [show (fun x => c • E.lift h x)=E.lift (fun x => c*h x) by
    funext x; rw [lift,lift,mul_smul]]
  exact b.lift_rate

theorem lift_nonzero (m : 0<mass h) (E : Oval) : E.lift h≠0 := by
  intro a
  have j (x : ℝ) := E.lift_area h x
  rw [a] at j
  have z : h=fun _ => 0 := by
    funext x
    have k := j x
    simp only [Pi.zero_apply,MigrationGeometry.Wave.Plane.area,Complex.zero_im,
      Complex.zero_re,mul_zero,sub_zero] at k
    exact (mul_eq_zero.mp k.symm).resolve_left (E.nz x)
  rw [z,mass_const] at m
  norm_num at m

theorem lift_iff (E : Oval) (u : ℝ → ℂ) (z : k≠0) (j : k≠1) (b : k<4) :
    E.AtRate k u ↔ ∃ h y, E.Solution h y (fun x => k*h x) ∧ u=E.lift h := by
  constructor
  · rintro ⟨f,rfl,r⟩
    have p := (r.pure_or_translation z b).resolve_right j
    exact ⟨_,_,r.normal_equation p,pure p⟩
  rintro ⟨_,_,s,rfl⟩; exact s.lift_rate

theorem nonzero_mode (E : Oval) {u : ℝ → ℂ} (a : E.AtRate k u) (w : u≠0)
    (z : k≠0) (j : k≠1) (b : k<4) :
    ∃ h, E.Mode k h ∧ u=E.lift h := by
  obtain ⟨v,y,s,rfl⟩ := (E.lift_iff u z j b).mp a
  refine ⟨v,⟨?_,y,s⟩,rfl⟩
  by_contra! i
  have l := mass_zero s.ch s.ph i
  exact w (funext fun x => by simp only [lift,l,zero_smul,Pi.zero_apply])

theorem vector_gap (E : Oval) {u : ℝ → ℂ} (a : E.AtRate k u) (w : u≠0) :
    k=0 ∨ k=1 ∨ k ≤ -2 ∨ (E.a+E.b)/E.R ≤ k := by
  by_cases z : k=0
  · exact Or.inl z
  by_cases j : k=1
  · exact Or.inr (Or.inl j)
  refine Or.inr (Or.inr ?_)
  rcases lt_or_ge k 4 with b|b
  · obtain ⟨v,⟨m,y,s⟩,_⟩ := E.nonzero_mode a w z j b
    exact s.actual_gap z m
  right
  rw [div_le_iff₀ E.Rpos]
  have i : E.a+E.b ≤ 2*E.R := by
    unfold R;linarith [le_max_left E.a E.b,le_max_right E.a E.b]
  linarith [mul_le_mul_of_nonneg_right b E.Rpos.le,E.Rpos]
end Oval

end

end MigrationGeometry.Focus
