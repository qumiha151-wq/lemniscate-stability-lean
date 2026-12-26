import SolitonClassification.NearMinimum.PhaseTransport

/-! # From separate wave bounds to uniform divided differences by first contact -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

variable {k σ H C K d t a b u v ε R : ℝ} {f g : Arc}

/-- A scalar upper bound for both signs of a small forcing. -/
theorem small_pair {M N P : ℝ → ℝ} (r : Law k a b K d P M N)
    (j : 0<ε) (z : |d|≤ε) (m : |M a|<ε) (n : |N a|<ε)
    (e : k*b≤H) (i : a≤b) (h : budget K H a ε<1/2) :
    |M b|<1 ∧ |N b|<1 := by
  have t := right_mem_Icc.mpr i
  have x := r.lower j (abs_le.mp z).1 (abs_lt.mp m).1 (abs_lt.mp n).1 e t
  have y := r.neg.lower j (neg_le_neg (abs_le.mp z).2)
    (neg_lt_neg (abs_lt.mp m).2) (neg_lt_neg (abs_lt.mp n).2) e t
  simp only [Pi.neg_apply] at y
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith only [x,y,h]

def error (d : ℝ) (f g : Arc) (t : ℝ) :=
  max (max |diff d f.m g.m t| |diff d f.W g.W t|)
    (max |diff d f.J g.J t| |diff d f.Y g.Y t|)

theorem error_le :
    error d f g t≤u ↔
    (|diff d f.m g.m t|≤u ∧ |diff d f.W g.W t|≤u) ∧
    (|diff d f.J g.J t|≤u ∧ |diff d f.Y g.Y t|≤u) := by
  simp only [error,max_le_iff]

theorem error_lt :
    error d f g t<u ↔
    (|diff d f.m g.m t|<u ∧ |diff d f.W g.W t|<u) ∧
    (|diff d f.J g.J t|<u ∧ |diff d f.Y g.Y t|<u) := by
  simp only [error,max_lt_iff]

structure Quiet (K H ε k d a : ℝ) (f g : Arc) : Prop where
  start : 0<a
  late : K<a
  scale : 0<k
  pos : 0<ε
  budget : PhaseOrder.budget K H a ε<1/2
  inputs : |(f.P-g.P)/d|≤ε ∧ |(g.P*g.B-f.P*f.B)/d|≤ε
  early : error d f g a<ε

theorem improve (v : Estimate C H K) (q : Quiet K H ε k d a f g)
    (u : a≤b) (r : ∀ t∈Icc a b, Window C H k σ d t f g) :
    error d f g b<1 := by
  have i := r b (right_mem_Icc.mpr u)
  have s := error_lt.mp q.early
  have m : Law k a b K ((f.P-g.P)/d) (g.source k σ) (diff d f.m g.m) (diff d f.W g.W) :=
    ⟨q.start,q.scale.le,v.pos,fun t h => (r t h).gain v⟩
  have l : Law k a b K ((g.P*g.B-f.P*f.B)/d) (charge k σ) (fun _ => 0) (diff d f.J g.J) := by
    refine ⟨q.start,q.scale.le,v.pos,?_⟩
    intro t h
    obtain ⟨_,p,x,y,z⟩ := (r t h).spin v
    exact ⟨_,_,0,0,hasDerivAt_const t 0,p,le_rfl,by norm_num,le_rfl,
      mul_nonneg v.pos.le q.scale.le,x,y,by simpa using
        (div_nonneg v.pos.le (q.start.le.trans h.1) : 0≤K/t),by simpa using z⟩
  refine error_lt.mpr ⟨small_pair m q.pos q.inputs.1 s.1.1 s.1.2 i.length u q.budget,
    (small_pair l q.pos q.inputs.2 (by simpa using q.pos) s.2.1 i.length u q.budget).2,?_⟩
  have e : ∀ f : Arc, f.Motion k σ b → f.Y b=b⁻¹*(f.point k σ b).offset :=
    fun _ w => w.valid.impact
  rw [diff,e _ i.joint.left,e _ i.joint.right,←mul_sub,mul_div_assoc]
  have j := scaled i.pos (i.errors v).offset.gap 1
  rw [pow_one,pow_one] at j
  exact j.trans_lt ((div_lt_one i.pos).mpr (q.late.trans_le u))

end Cubic

end

/-! ## Recover the full state bound up to first contact -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k σ H C K d t a b u v ε R : ℝ} {f g : Arc}

/-- Only bounds for each wave separately. No difference bounds occur. -/
structure Region (C k σ t : ℝ) (f : Arc) : Prop where
  law : f.Motion k σ t
  cont : ContinuousAt f.Y t
  amp : |f.A t|≤C
  inv : (f.A t)⁻¹≤C
  longitudinal : |f.W t|≤C
  across : |f.Y t|≤C
  impact : |f.J t|≤C
  phase : (f.point k σ t).G≤C

structure Basic (C H k σ d t : ℝ) (f g : Arc) : Prop where
  large : 2≤C
  high : H≤C
  late : 1≤t
  length : k*t≤H
  scale : 0<k
  crest : σ^2=1
  left : Region C k σ t f
  right : Region C k σ t g
  power : 0<f.P
  P : Size C d f.P g.P
  B : Size C d f.B g.B
  real : Size C d f.a g.a
  inv : f.a⁻¹≤C ∧ g.a⁻¹≤C

theorem root_bound (p : 0<u) (q : 0<v) (h : u⁻¹≤C)
    (l : |(v^3-u^3)/d|≤1) : |(v-u)/d|≤C^2 := by
  have c := (inv_pos.mpr p).trans_le h
  have a : 0<v^2+u*v+u^2 := by positivity
  have i : (v^2+u*v+u^2)⁻¹≤C^2 := by
    refine (inv_anti₀ (by positivity : 0<u^2) (by linarith only [sq_nonneg v,mul_pos p q])).trans ?_
    rw [←inv_pow]
    gcongr
  have j : (v-u)/d=(v^3-u^3)/d*(v^2+u*v+u^2)⁻¹ := by
    rw [show v^3-u^3=(v-u)*(v^2+u*v+u^2) by ring, mul_div_right_comm,mul_assoc,
      mul_inv_cancel₀ a.ne',mul_one]
  rw [j,abs_mul,abs_of_pos (inv_pos.mpr a)]
  exact (mul_le_of_le_one_left (by positivity) l).trans i

namespace Basic
variable (r : Basic C H k σ d t f g)
include r

theorem c : 1≤C := one_le_two.trans r.large
theorem joint : Arc.Joint f g k σ t := ⟨r.left.law,r.right.law⟩

theorem close (m : error d f g t≤1) : Window (max C (C^2)) H k σ d t f g := by
  have i := r.left.law.pos
  have s := r.scale
  obtain ⟨_,_,a,b⟩ := bounds r.crest t
  have l := error_le.mp m
  have v := le_max_left C (C^2)
  have j := r.c.trans v
  refine ⟨r.joint,r.scale,r.length,r.crest,r.power,?_,?_,?_,?_,r.P.mono v,r.B.mono v,
    r.real.mono v,?_,?_,?_,?_,r.left.law.valid,r.right.law.valid,
    ⟨r.inv.1.trans v,r.inv.2.trans v⟩,⟨r.left.inv.trans v,r.right.inv.trans v⟩,
    ⟨r.left.phase.trans v,r.right.phase.trans v⟩⟩
  · exact .same _ (a.trans (r.large.trans v))
  · exact .same _ (b.trans j)
  · exact .same _ ((abs_of_pos (inv_pos.mpr i)).le.trans
      ((inv_le_one_of_one_le₀ r.late).trans j))
  · exact .same _ ((abs_of_pos (mul_pos s i)).le.trans ((r.length.trans r.high).trans v))
  · exact ⟨r.left.amp.trans v,r.right.amp.trans v,
      (root_bound r.left.law.amp r.right.law.amp r.left.inv l.1.1).trans (le_max_right ..)⟩
  · exact ⟨r.left.longitudinal.trans v,r.right.longitudinal.trans v,l.1.2.trans j⟩
  · exact ⟨r.left.across.trans v,r.right.across.trans v,l.2.2.trans j⟩
  · exact ⟨r.left.impact.trans v,r.right.impact.trans v,l.2.1.trans j⟩

theorem cont : ContinuousAt (error d f g) t := by
  have h {x y : ℝ → ℝ} (p : ContinuousAt x t) (q : ContinuousAt y t) :
      ContinuousAt (fun t => |diff d x y t|) t := ((q.sub p).div_const d).abs
  exact ((h r.left.law.dm.continuousAt r.right.law.dm.continuousAt).max
    (h r.left.law.dw.continuousAt r.right.law.dw.continuousAt)).max
    ((h r.left.law.dj.continuousAt r.right.law.dj.continuousAt).max
      (h r.left.cont r.right.cont))

end Basic
end Cubic

end

/-! ## First-contact propagation with a fixed enlargement of the distance -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k σ H C K d t a b u v ε R : ℝ} {f g : Arc}

theorem Size.rescale (l : Size C d u v) (p : 1≤R) : Size C (R*d) u v := by
  refine ⟨l.left,l.right,?_⟩
  have r := zero_lt_one.trans_le p
  rw [mul_comm R,←div_div]
  rw [abs_div,abs_of_pos r]
  exact (div_le_self (abs_nonneg _) p).trans l.gap

theorem Size.restore (l : Size C (R*d) u v) (p : 1≤R) : Size (R*C) d u v := by
  have c := le_mul_of_one_le_left l.nonneg p
  refine ⟨l.left.trans c,l.right.trans c,?_⟩
  have r := zero_lt_one.trans_le p
  rw [show (v-u)/d=R*((v-u)/(R*d)) by
    rw [mul_comm R d,←div_div, mul_div_cancel₀ _ r.ne'],abs_mul,abs_of_pos r]
  exact mul_le_mul_of_nonneg_left l.gap r.le

theorem Basic.rescale (l : Basic C H k σ d t f g) (p : 1≤R) :
    Basic C H k σ (R*d) t f g :=
  ⟨l.large,l.high,l.late,l.length,l.scale,l.crest,l.left,l.right,l.power,
    l.P.rescale p,l.B.rescale p,l.real.rescale p,l.inv⟩

theorem Window.restore (l : Window C H k σ (R*d) t f g) (p : 1≤R) :
    Window (R*C) H k σ d t f g := by
  have h := l.close
  have x := le_mul_of_one_le_left l.c.le p
  exact ⟨l.joint,l.scale,l.length,l.crest,l.power,h.h.restore p,h.v.restore p,h.i.restore p,
    h.z.restore p,h.P.restore p,h.B.restore p,h.a.restore p,h.A.restore p,h.W.restore p,
    h.Y.restore p,h.J.restore p,h.left,h.right,⟨h.ai.1.trans x,h.ai.2.trans x⟩,
    ⟨h.Ai.1.trans x,h.Ai.2.trans x⟩,⟨h.G.1.trans x,h.G.2.trans x⟩⟩

/-- A fixed enlargement of the normalizing distance makes the data small.
First contact then gives a uniform bound in the original normalization. -/
theorem propagate (v : Estimate (max C (C^2)) H K) (p : 1≤R) (e : ε≤1)
    (q : Quiet K H ε k (R*d) a f g) (r : ∀ t∈Icc a b, Basic C H k σ d t f g)
    (t : ℝ) (i : t∈Icc a b) : Window (R*max C (C^2)) H k σ d t f g := by
  have u := fun t i => (r t i).rescale p
  have l : ContinuousOn (error (R*d) f g) (Icc a b) :=
    fun t j => (u t j).cont.continuousWithinAt
  apply Window.restore _ p
  apply (u t i).close
  refine (Ray.fence l (q.early.trans_le e) ?_ t i).le
  intro s j c
  exact improve v q j.1 (σ:=σ) fun x k =>
    (u x ⟨k.1,k.2.trans j.2⟩).close (c x k)

end Cubic

end

/-! ## Small initial data in a fixed normalization -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}

structure Entry (d : ℕ → ℝ) (F G : ℕ → Arc) : Prop where
  mass : Init d F G Arc.m
  along : Init d F G Arc.W
  transverse : Init d F G Arc.Y
  impact : Init d F G Arc.J
  angle : Init d F G Arc.L

theorem Entry.small (p : Entry d F G) (R : ℝ) (j : 0<ε) :
    ∀ᶠ a in atTop, ∀ᶠ n in atTop, error (R*d n) (F n) (G n) a<ε := by
  have u {h : Arc → ℝ → ℝ} (z : Init d F G h) :
      ∀ᶠ a in atTop, ∀ᶠ n in atTop, |diff (R*d n) (h (F n)) (h (G n)) a|<ε := by
    filter_upwards [z] with t e
    have i := e.div_const R
    rw [zero_div] at i
    filter_upwards [i.abs.eventually_lt_const (by simpa using j : |(0:ℝ)|<ε)] with n m
    simpa only [diff,delta,div_div,mul_comm R] using m
  filter_upwards [u p.mass,u p.along,u p.impact,u p.transverse] with t l m x y
  filter_upwards [l,m,x,y] with n a b c e
  exact error_lt.mpr ⟨⟨a,b⟩,c,e⟩

theorem choose_budget (K H : ℝ) :
    ∃ ε>0, ε≤1 ∧ ∀ᶠ a in atTop, budget K H a ε<1/2 := by
  obtain ⟨r,l,m⟩ := cheap K H (by norm_num : (0:ℝ)<1/2)
  refine ⟨min r 1,lt_min l zero_lt_one,min_le_right ..,?_⟩
  filter_upwards [m] with a v
  refine lt_of_le_of_lt ?_ v
  unfold budget
  gcongr
  exact min_le_left ..

theorem choose_scale (C : ℝ) (p : 0<ε) :
    ∃ R : ℝ, 1≤R ∧ C/R≤ε ∧ (C*C+C*C)/R≤ε := by
  have m := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  obtain ⟨R,a,b,c⟩ := ((eventually_ge_atTop 1).and (((m.const_div_atTop C).eventually_lt_const p).and
    ((m.const_div_atTop (C*C+C*C)).eventually_lt_const p))).exists
  exact ⟨R,a,b.le,c.le⟩

end Cubic

end

/-! ## A bound on every normalized difference from individual wave bounds -/

section
open Spiral PhaseOrder
namespace Cubic

variable {k b d r : ℕ → ℝ} {F G : ℕ → Arc} {σ H D U K a C t ε : ℝ} {φ : ℕ → ℕ}

theorem sweep (i : 0<C) (j : Tendsto b atTop atTop) (x : Entry d F G)
    (l : ∀ᶠ a in atTop, ∀ᶠ n in atTop, ∀ t∈Icc a (b n),
      Basic C H (k n) σ (d n) t (F n) (G n)) :
    ∃ M>0, Sweep M H σ k b d F G := by
  obtain ⟨K,v⟩ := estimate (max C (C^2)) H
  obtain ⟨ε,p,e,m⟩ := choose_budget K H
  obtain ⟨R,q,r,s⟩ := choose_scale C p
  have y := zero_lt_one.trans_le q
  refine ⟨R*max C (C^2),by positivity,?_⟩
  filter_upwards [l,m,x.small R p,eventually_gt_atTop K] with a h u w z
  filter_upwards [j.eventually (eventually_ge_atTop a),h,w] with n g b' f
  have t := b' a (left_mem_Icc.mpr g)
  apply propagate v q e _ b'
  refine ⟨v.pos.trans z,z,t.scale,p,u,⟨?_,?_⟩,f⟩
  · rw [mul_comm R,←div_div,abs_div,abs_of_pos y,←neg_sub (G n).P,
      neg_div,abs_neg]
    exact (div_le_div_of_nonneg_right t.P.gap y.le).trans r
  rw [mul_comm R,←div_div,abs_div,abs_of_pos y]
  exact (div_le_div_of_nonneg_right (t.P.mul t.B).gap y.le).trans s

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.improve
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Basic.close
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Basic.cont
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.propagate
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Entry.small
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.sweep
