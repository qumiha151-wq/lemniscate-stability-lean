import SolitonClassification.NearMinimum.RadialDynamics

/-! # Reduction to the two coupled nonlinear radial boundary problems -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral Excess
namespace Passage

variable {p : Profile} {a b c d e x y s t u v R L H A K σ τ q : ℝ}

variable {z : ℝ → Vector4}

variable {f g : Leg}

def Small (f : Leg) (L H : ℝ) :=
  ∀ t∈Icc 0 L, |f.k t|≤H ∧ |f.v t|≤H ∧ |f.F t|≤H ∧ |f.G t-axial t|≤H

structure Section (f : Leg) (a b L σ q : ℝ) : Prop extends Flow f a b where
  positive : 0<L
  zero : f.G 0=0
  end_sum : f.total L=σ*q
  prior : ∀ t∈Ico 0 L, |f.total t|<q
  small : Small f L (2*q)

structure Reverse (f g : Leg) (c : ℝ) : Prop where
  first : f.k 0=c
  last : g.k 0= -c
  slope : f.v 0=g.v 0
  load : f.F 0= -g.F 0

theorem reverse (p : Profile) (x : ℝ) :
    Reverse (leg p x 1) (leg p x (-1)) (p.c.k x) := by
  obtain ⟨k,v,F,_⟩ := origin p x (e:=1) (by norm_num)
  obtain ⟨a,b,c,_⟩ := origin p x (e:= -1) (by norm_num)
  constructor <;> simp [k,v,F,a,b,c]

theorem time_pos (h : 0<s) : 0<time s := by
  refine (time_nn h.le).lt_of_ne ?_
  intro k
  have l := length_time h.le
  rw [←k,length_zero] at l
  exact h.ne l

theorem length_lt (g : 0≤t) (h : t<time s) (p : 0≤s) : length t<s := by
  apply lt_of_le_of_ne ((length_le g h.le).trans_eq (length_time p))
  intro k
  have a := time_length g
  rw [k] at a
  exact h.ne' a

theorem small_of_jet (h : ∀ t∈Icc 0 L, ‖f.jet t-line (axial t)‖<H) : Small f L H := by
  intro t j
  have k (i : Fin 4) := (norm_le_pi_norm (f.jet t-line (axial t)) i).trans (h _ j).le
  exact ⟨by simpa [Leg.jet,line] using k 0,by simpa [Leg.jet,line] using k 1,
    by simpa [Leg.jet,line] using k 2,by simpa [Leg.jet,line] using k 3⟩

theorem from_cut (i : e^2=1) (m : Mark p x) (c : Radial.Cut p x e q R)
    (w : Radial.coord (Radial.scaled p x e R)=σ*q)
    (j : ∀ s∈Icc 0 R, ‖Radial.scaled p x e s-Radial.reference s‖<2*q) :
    Section (leg p x e) p.a p.b (time R) σ q := by
  refine ⟨leg_flow p x i,time_pos c.pos,?_,?_,?_,small_of_jet ?_⟩
  · rw [(origin p x i).2.2.2,m.2,mul_zero]
  · rw [Leg.total_eq,at_time _ _ _ c.pos.le,w]
  · intro t g
    rw [Leg.total_eq,at_length _ _ _ g.1]
    exact c.prior _ ⟨length_nn g.1,length_lt g.1 g.2 c.pos.le⟩
  intro t g
  rw [at_length _ _ _ g.1,←axial_eq g.1]
  exact j _ ⟨length_nn g.1,(length_le g.1 g.2).trans_eq (length_time c.pos.le)⟩

end Passage

end

/-! ## A sequence of small radial boundary problems -/

section
open Spiral Excess
namespace Passage

variable {p : Profile} {a b c d e x y s t u v R L H A K σ τ q : ℝ}

structure Family where
  f : ℕ → Leg
  R : ℕ → ℝ
  a : ℕ → ℝ
  b : ℕ → ℝ

namespace Family
variable (w : Family)

def duration (n : ℕ) := time (w.R n)
def spin (n : ℕ) := w.b n*scale (w.duration n)^2
def initial (n : ℕ) := (w.f n).jet 0
def terminal (n : ℕ) := (w.f n).jet (w.duration n)

def sub (φ : ℕ → ℕ) : Family :=
  ⟨w.f ∘ φ,w.R ∘ φ,w.a ∘ φ,w.b ∘ φ⟩

end Family

structure Depart (w : Family) (σ q B : ℝ) : Prop where
  sign : σ^2=1
  small : 0<q ∧ q<ρ
  section_data : ∀ᶠ n in atTop, Section (w.f n) (w.a n) (w.b n) (w.duration n) σ q
  far : Tendsto w.R atTop atTop
  at_center : Tendsto w.initial atTop (𝓝 0)
  at_exit : ∃ v, Inlet q (Excess.flip σ v) ∧ Tendsto w.terminal atTop (𝓝 v)
  dilation : Tendsto w.a atTop (𝓝 1)
  speed : Tendsto w.spin atTop (𝓝 B)

namespace Depart
variable {w : Family} {σ q B : ℝ} (g : Depart w σ q B)
include g

theorem sub {φ : ℕ → ℕ} (i : Tendsto φ atTop atTop) :
    Depart (w.sub φ) σ q B := by
  obtain ⟨p,h,v⟩ := g.at_exit
  exact ⟨g.sign,g.small,i.eventually g.section_data,g.far.comp i,g.at_center.comp i,
    ⟨p,h,v.comp i⟩,g.dilation.comp i,g.speed.comp i⟩

theorem long : Tendsto w.duration atTop atTop := time_top.comp g.far

theorem rotation : Tendsto w.b atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop (by decide : 2≠0)).comp (scale_top.comp g.long)
  apply (g.speed.div_atTop h).congr'
  filter_upwards [g.section_data] with n i
  exact mul_div_cancel_right₀ _ (sq_pos_of_pos (scale_pos i.positive.le)).ne'

end Depart
end Passage

end

/-! ## The signed first sections and the actual pair of radial problems -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage

def family (P : ℕ → Profile) (y : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) : Family :=
  ⟨fun n => leg (P n) (y n) e,fun n => run (P n) (y n) e (u n),
    fun n => (P n).a,fun n => (P n).b⟩

theorem scale_spin (p : Profile) (n : ℕ) (h : 0≤R) (j : 0<star n) :
    p.b*scale (time R)^2=rotation p n*((1+R)/star n)^((2:ℝ)/3) := by
  have r : 0<1+R := by positivity
  rw [rotation,delta,Real.rpow_neg j.le,div_inv_eq_mul,Real.div_rpow r.le j.le,
    scale_time h,←Real.rpow_mul_natCast r.le]
  norm_num
  field_simp

namespace Selected
variable (d : Selected P Y W y i f v σ q u)
include d

theorem start_limit : Tendsto (family P y e u).initial atTop (𝓝 0) := by
  have j := (rescale_c e).tendsto 0 |>.comp d.center.jet_zero
  rw [show rescale e 0=0 by funext i;fin_cases i <;> simp [rescale]] at j
  apply j.congr
  intro n
  change rescale e (jet (P n) (y n))=(leg (P n) (y n) e).jet 0
  rw [at_length _ _ _ le_rfl,length_zero,scaled,base,shrink]
  simp

theorem end_limit : ∃ w, Inlet q (Excess.flip σ w) ∧
    Tendsto (family P y e u).terminal atTop (𝓝 w) := by
  obtain ⟨w,k,m⟩ := d.result.limit
  refine ⟨w,k,m.congr' ?_⟩
  filter_upwards [d.cut] with n h
  exact (Passage.at_time (P n) (y n) e h.pos.le).symm

theorem rotation_limit {N : ℕ → ℕ} {B : ℝ}
    (l : Tendsto (fun n => star (N n)) atTop atTop)
    (k : Tendsto (fun n => star (N n)/(D*(P n).A)) atTop (𝓝 1))
    (b : Tendsto (fun n => rotation (P n) (N n)) atTop (𝓝 B)) :
    Tendsto (family P y e u).spin atTop (𝓝 B) := by
  have a := normalized (fun n => mul_pos D_pos (P n).Ap) d.factor k
  have s := (l.const_div_atTop 1).add a
  simp only [zero_add,←add_div] at s
  have c := b.mul (s.rpow_const (p:=(2:ℝ)/3) (Or.inl one_ne_zero))
  rw [Real.one_rpow,mul_one] at c
  apply c.congr'
  filter_upwards [d.cut,l.eventually (eventually_gt_atTop 0)] with n h m
  exact (scale_spin (P n) _ h.pos.le m).symm

end Selected
end Radial

end

/-! ## A common radial clock and reversal at the unique mark -/

section
open Excess Excess.Local Excess.Winding Spiral

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t e R M ε : ℝ} {v : Vector4}
variable {u r : ℕ → ℝ} {z : ℝ} {i : e^2=1}

namespace Radial
open Spiral.Frame

variable {f : ℕ → ℝ} {σ τ l q : ℝ} {w : Vector4}
variable {Z : ℕ → Layer} {S T : ℝ}


variable {C H : ℝ}
open Ray (endTime density waveHeight)

variable {j : ℕ → ℝ}

open Passage

theorem Selected.depart (d : Selected P Y W y i f v σ q u) (k : q<ρ) {B : ℝ}
    (b : Tendsto (family P y e u).spin atTop (𝓝 B)) :
    Depart (family P y e u) σ q B := by
  refine ⟨d.last.sign.sq,⟨d.level,k⟩,?_,d.far,d.start_limit,d.end_limit,d.center.short.dil,b⟩
  filter_upwards [d.cut,d.signed,d.bound] with n c g h
  exact from_cut i (d.center.mark n) c g h

def limitB (σ τ : ℝ) := -((σ+τ)/2)*Cf/centreMass

namespace CutPair
variable (c : CutPair P Y W y f r v w σ τ q u j)
include c

theorem radial_problems (h : q<ρ) :
    Depart (family P y 1 u) σ q (limitB σ τ) ∧
    Depart (family P y (-1) j) τ q (limitB σ τ) ∧
    ∀ n, Reverse ((family P y 1 u).f n) ((family P y (-1) j).f n) ((P n).c.k (y n)) := by
  exact ⟨c.left.depart h (c.left.rotation_limit c.higher c.reference_limit c.pitch_limit),
    c.right.depart h (c.right.rotation_limit c.higher c.reference_limit c.pitch_limit),
    fun _ => Passage.reverse _ _⟩

end CutPair
end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.reverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.from_cut
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Depart.long
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Depart.rotation
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.Selected.rotation_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.CutPair.radial_problems
