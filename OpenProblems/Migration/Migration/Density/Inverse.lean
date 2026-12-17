import Migration.Density.Resolvent
import Migration.Density.Reflection

/-! Existence, symmetry and uniqueness for all continuous symmetric data. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real

namespace Phase

structure Periodic (o : Phase) : Prop where
  py : Function.Periodic o.y (2*π)
  pz : Function.Periodic o.z (2*π)
  pb : Function.Periodic o.b (2*π)
  pi : Function.Periodic o.I (2*π)
  cr : Continuous o.r

def freqSize (o : Phase) := √(1+|o.om.im|)

theorem pm (o : Phase) : 0<o.freqSize := by unfold freqSize; positivity

theorem m_eq (o : Phase) : o.freqSize^2=1+|o.om.im| := sq_sqrt (by positivity)

theorem homogeneous (o : Phase) (h : o.Periodic) (re : o.om.re=1/2)
    (small : o.d≤1/200000000) (hg : ∀ x, o.G x=0)
    (hp : ∀ x, o.P x=0) (hj : ∀ x, o.J x=0) (x : ℝ) :
    o.y x=0 ∧ o.z x=0 ∧ o.b x=0 ∧ o.I x=0 ∧ o.r x=0 := by
  let μ := o.freqSize
  have d : o.Data μ 0 := ⟨o.pm,le_rfl,re,o.m_eq,h.py,h.pz,h.pb,h.pi,
    fun x => by rw [hg x,norm_zero,zero_mul],
    fun x => by rw [hp x,norm_zero,zero_mul],
    fun x => by rw [hj x,norm_zero,zero_mul]⟩
  have z := (size_ge o o.pm x).trans (d.resolvent h.cr small x)
  rw [mul_zero] at z
  have p := o.pm
  have r := o.radius_pos x
  have t := Transport.rad_pos o.pm o.pos.le x
  have hy : 0≤o.freqSize*‖o.y x‖ := by positivity
  have hi : 0≤‖o.I x‖/Transport.rad o.freqSize o.d x := by positivity
  have hb : 0≤o.radius x*‖o.b x‖ := by positivity
  have hr : 0≤o.radius x^2*‖o.r x‖/Transport.rad o.freqSize o.d x := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩ <;> by_contra h0 <;> have c := norm_pos_iff.mpr h0
  · linarith [mul_pos p c,norm_nonneg (o.z x)]
  · linarith
  · linarith [mul_pos r c,norm_nonneg (o.z x)]
  · linarith [div_pos c t,norm_nonneg (o.z x)]
  · linarith [div_pos (mul_pos (sq_pos_of_pos r) c) t,norm_nonneg (o.z x)]

end Phase

end

section

namespace Phase
open Real
variable (u v : Phase)

def diff (ed : v.d=u.d) (eo : v.om=u.om) : Phase where
  d:=u.d
  om:=u.om
  a:=u.a-v.a
  A:=u.A-v.A
  G:=fun x => u.G x-v.G x
  P:=fun x => u.P x-v.P x
  J:=fun x => u.J x-v.J x
  y:=fun x => u.y x-v.y x
  z:=fun x => u.z x-v.z x
  b:=fun x => u.b x-v.b x
  I:=fun x => u.I x-v.I x
  r:=fun x => u.r x-v.r x
  pos:=u.pos
  small:=u.small
  freq:=u.freq
  shift:=by rw [mul_sub,u.shift,←eo,v.shift,mul_sub]
  trace:=fun x => by rw [u.trace x,v.trace x];ring
  dy:=fun x => (u.dy x).sub (v.dy x)
  dz:=fun x => by
    convert (u.dz x).sub (v.dz x) using 1 <;> try rfl
    rw [ed,eo]
    ring
  db:=fun x => by
    convert (u.db x).sub (v.db x) using 1 <;> try rfl
    rw [ed]
    ring
  di:=fun x => by
    convert (u.di x).sub (v.di x) using 1 <;> try rfl
    rw [ed,eo]
    ring

theorem diff_per (ed : v.d=u.d) (eo : v.om=u.om)
    (h : u.Periodic) (k : v.Periodic) :
    (u.diff v ed eo).Periodic :=
  ⟨h.py.sub k.py,h.pz.sub k.pz,h.pb.sub k.pb,h.pi.sub k.pi,h.cr.sub k.cr⟩

theorem ext (ed : v.d=u.d) (eo : v.om=u.om) (eG : u.G=v.G)
    (eP : u.P=v.P) (eJ : u.J=v.J) (ey : u.y=v.y) (ez : u.z=v.z)
    (eb : u.b=v.b) (ei : u.I=v.I) (er : u.r=v.r)
    (nz : u.om+4≠0) : u=v := by
  have a : u.a=v.a := by
    have h := congrFun eb 0
    rw [u.trace,v.trace,er] at h
    exact add_right_cancel h
  have A : u.A=v.A := by
    apply mul_left_cancel₀ nz
    rw [u.shift,←eo,v.shift,a]
  cases u
  cases v
  simp only at *
  subst_vars
  rfl
end Phase

end

section

open Real

namespace Piece
variable {w : Chart} {l : ℂ} (f : Piece w l)

theorem whole_per (sw : w.Symmetric) (h : f.edge=0) :
    (f.whole sw h).Periodic :=
  ⟨f.py.per,(f.pz h).per,f.pb.per,(f.pl h).per,Parity.even_cont f.cr⟩

theorem kernel (g : Piece w 0) (sw : w.Symmetric) (sm : w.d≤1/200000000)
    (h : g.edge=0) : g.origin=0 := by
  have e := Phase.homogeneous _ (g.whole_per sw h) w.shift sm
    (fun _ => zero_mul _) (fun _ => zero_mul _) (fun _ => zero_mul _) 0
  have hz : (0:ℝ)∈Parity.middle := ⟨neg_nonpos.mpr pi_div_two_pos.le,pi_div_two_pos.le⟩
  change g.Y 0=0 ∧ g.Z 0=0 ∧ g.B 0=0 ∧ g.L 0=0 ∧ g.R 0=0 at e
  simp only [Y,Z,B,L,R,Parity.inside _ _ hz] at e
  have a := (g.trace 0).symm.trans e.2.2.1
  rw [e.2.2.2.2,mul_zero,add_zero] at a
  simp only [origin,Prod.mk_eq_zero,a,e.1,e.2.1,e.2.2.2.1,and_self]
end Piece

namespace Chart
variable (w : Chart)

def Solves (o : Phase) : Prop :=
  o.d=w.d ∧ o.om=w.om ∧ o.G=w.G ∧ o.P=w.P ∧ o.J=w.J ∧ o.Periodic

/-- Solvability at every shifted frequency for symmetric data. -/
theorem solution (sw : w.Symmetric) (sm : w.d≤1/200000000) :
    ∃ o : Phase, w.Solves o := by
  obtain ⟨f,h⟩ := w.match_edges (fun g => g.kernel sw sm)
  refine ⟨f.whole sw h, rfl,rfl,?_,?_,?_,f.whole_per sw h⟩
  all_goals funext x;exact one_mul _
end Chart

end

section

namespace Chart
open Real Peaks Transport
variable {w : Chart} {u v : Phase}

theorem Solves.unique (a : w.Solves u) (b : w.Solves v)
    (sm : w.d≤1/200000000) : u=v := by
  rcases a with ⟨d,e,g,p,j,h⟩
  rcases b with ⟨d',e',g',p',j',h'⟩
  have ed := d'.trans d.symm
  have eo := e'.trans e.symm
  have ef := g.trans g'.symm
  have ep := p.trans p'.symm
  have ej := j.trans j'.symm
  have z := Phase.homogeneous _ (u.diff_per v ed eo h h')
    (by change u.om.re = _;rw [e,w.shift]) (by change u.d ≤ _;rwa [d])
    (fun x => sub_eq_zero.mpr (congrFun ef x))
    (fun x => sub_eq_zero.mpr (congrFun ep x))
    (fun x => sub_eq_zero.mpr (congrFun ej x))
  exact Phase.ext u v ed eo ef ep ej
    (funext fun x => sub_eq_zero.mp (z x).1)
    (funext fun x => sub_eq_zero.mp (z x).2.1)
    (funext fun x => sub_eq_zero.mp (z x).2.2.1)
    (funext fun x => sub_eq_zero.mp (z x).2.2.2.1)
    (funext fun x => sub_eq_zero.mp (z x).2.2.2.2)
    (by rw [e];exact Piece.shift_nz w)

theorem unique (w : Chart) (sw : w.Symmetric) (sm : w.d≤1/200000000) :
    ∃! o : Phase, w.Solves o := by
  obtain ⟨u,h⟩ := w.solution sw sm
  exact ⟨u,h,fun v a => a.unique h sm⟩

def Size (w : Chart) (μ N : ℝ) : Prop :=
  0<μ ∧ μ^2=1+|w.om.im| ∧ 0≤N ∧
  (∀ x, ‖w.G x‖≤N*(μ+1/(|sin x|+w.d))) ∧
  (∀ x, ‖w.J x‖≤N*(1+μ*(|sin x|+w.d))) ∧
  (∀ x, ‖w.P x‖≤N*(|sin x|+w.d))

theorem Solves.estimate (a : w.Solves u) (sm : w.d≤1/200000000)
    {μ N : ℝ} (d : w.Size μ N) (x : ℝ) :
    u.size μ x ≤ (213820*Phase.heightC)*cost w.d*N := by
  rcases a with ⟨dd,e,g,p,j,h⟩
  rcases d with ⟨pm,m,pn,G,J,P⟩
  have b : u.Data μ N := by
    refine ⟨pm,pn,by rw [e,w.shift],by rw [e,m],h.py,h.pz,h.pb,h.pi,?_,?_,?_⟩
    · rwa [dd,g]
    · rwa [dd,p]
    · rw [dd,j]
      exact J
  rw [←dd] at sm ⊢
  exact b.resolvent h.cr sm x

/-- Existence, uniqueness and a uniform bound with one logarithmic loss. -/
theorem resolvent :
    ∃ C d₀ : ℝ, 0<C ∧ 0<d₀ ∧ ∀ w : Chart, w.Symmetric → w.d≤d₀ →
      ∃ u : Phase, w.Solves u ∧ (∀ v : Phase, w.Solves v → v=u) ∧
      ∀ (μ N : ℝ), w.Size μ N → ∀ x, u.size μ x ≤ C*cost w.d*N := by
  refine ⟨213820*Phase.heightC,1/200000000,by linarith [Phase.height_large],
    by positivity,?_⟩
  intro w sw sm
  obtain ⟨u,h,unique⟩ := w.unique sw sm
  exact ⟨u,h,unique,fun _ _ d => h.estimate sm d⟩

end Chart

end

section

namespace Chart
open Real Peaks

theorem data_bound {k : ℂ} {f : ℝ → ℂ} (p : Parity k f) (c : Continuous f) :
    ∃ A : ℝ, 0≤A ∧ ∀ x, ‖f x‖≤A := by
  obtain ⟨_,⟨t,rfl⟩,e⟩ := (p.per.compact_of_continuous (by positivity) c).exists_isMaxOn
    (range_nonempty f) continuous_norm.continuousOn
  exact ⟨‖f t‖,norm_nonneg _,fun x => e (mem_range_self x)⟩

theorem has_size (w : Chart) (sw : w.Symmetric) : ∃ μ N : ℝ, w.Size μ N := by
  obtain ⟨a,p,h⟩ := data_bound sw.pg w.cg
  obtain ⟨b,q,j⟩ := data_bound sw.pj w.cj
  obtain ⟨c,r,l⟩ := data_bound sw.pp w.cp
  let μ := √(1+|w.om.im|)
  have pd := w.positive
  have pm : 0<μ := by unfold μ;positivity
  have e : μ^2=1+|w.om.im| := sq_sqrt (by positivity)
  have m : 1≤μ := by nlinarith [abs_nonneg w.om.im]
  let N := a+b+c/w.d
  have v : 0≤c/w.d := by positivity
  have n : 0≤N := by unfold N;positivity
  refine ⟨μ,N,pm,e,n,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · refine (h x).trans (le_trans (show a≤N by unfold N;linarith) ?_)
    exact le_mul_of_one_le_right n (m.trans (le_add_of_nonneg_right (by positivity)))
  · refine (j x).trans (le_trans (show b≤N by unfold N;linarith) ?_)
    exact le_mul_of_one_le_right n (le_add_of_nonneg_right (by positivity))
  · refine (l x).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg (sin x))) n))
    exact (div_le_iff₀ pd).mp (le_add_of_nonneg_left (add_nonneg p q))

def Parities (o : Phase) : Prop :=
  Parity 1 o.y ∧ Parity (-1) o.z ∧ Parity 1 o.b ∧ Parity (-1) o.I ∧ Parity 1 o.r

theorem Solves.symmetry {w : Chart} {o : Phase} (a : w.Solves o)
    (sw : w.Symmetric) (sm : w.d≤1/200000000) : Parities o := by
  obtain ⟨f,h⟩ := w.match_edges (fun g => g.kernel sw sm)
  have b : w.Solves (f.whole sw h) := by
    refine ⟨rfl,rfl,?_,?_,?_,f.whole_per sw h⟩
    all_goals funext x;exact one_mul _
  rw [a.unique b sm]
  exact ⟨f.py,f.pz h,f.pb,f.pl h,f.pr⟩

/-- The explicit small-thickness version, specifying the solution's
reflection symmetries and the existence of an admissible input bound. -/
theorem bounded_inverse (w : Chart) (sw : w.Symmetric) (sm : w.d≤1/200000000) :
    (∃ μ N : ℝ, w.Size μ N) ∧
    ∃ u : Phase, w.Solves u ∧ Parities u ∧ (∀ v, w.Solves v → v=u) ∧
      ∀ {μ N : ℝ}, w.Size μ N → ∀ x, u.size μ x ≤ (213820*Phase.heightC)*cost w.d*N := by
  obtain ⟨u,h,b⟩ := w.unique sw sm
  exact ⟨w.has_size sw,u,h,h.symmetry sw sm,b,h.estimate sm⟩

end Chart

end

end MigrationGeometry.Density
